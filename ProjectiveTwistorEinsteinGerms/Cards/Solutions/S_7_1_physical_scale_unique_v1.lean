module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_scale_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_p1_line_mobius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup
public import Mathlib.Analysis.Complex.Basic

/-!
# Solution for `T_7_1_physical_scale_unique`

Compares any physical scale `g` (`IsOrdinaryPhysicalScale`) pointwise on a neighborhood of `0`
against the canonical holomorphic scale frame `(g_can, E_can, u_can, k_can)` produced by
`T_7_1_holomorphic_scale_frame`:
1. `T_7_1_p1_line_mobius.1` produces `B ∈ SL(2, ℂ)` relating `m₂ 0` and `ℓ x`.
2. `T_7_1_p1_line_mobius.2` + `IsOrdinaryMarking` show that `P = (E_can x)⁻¹ * M₂` factors as
   `P (C, C') (A, A') = M C A * (Bᵀ)⁻¹ C' A'` by vanishing of a quadratic polynomial at 3 points.
3. `IsLineCentralCalibration` + `IsOrdinaryRootCalibration` at a single non-pole point force
   `M.det = 1`, hence `P ∈ FullSpinGroup.vectorMatrix (SL₂ × SL₂)`, so `g x = g_can x` by
   `FullSpinGroup.metric_columns_preserved`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-! ### Part A: Small Algebraic & Germ Congruence Helpers -/

private lemma su_quad_zero_of_three {a₀ a₁ a₂ z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (e1 : a₀ + a₁ * z₁ + a₂ * z₁ ^ 2 = 0)
    (e2 : a₀ + a₁ * z₂ + a₂ * z₂ ^ 2 = 0)
    (e3 : a₀ + a₁ * z₃ + a₂ * z₃ ^ 2 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have d12 : (z₁ - z₂) * (a₁ + a₂ * (z₁ + z₂)) = 0 := by linear_combination e1 - e2
  have d13 : (z₁ - z₃) * (a₁ + a₂ * (z₁ + z₃)) = 0 := by linear_combination e1 - e3
  have l12 : a₁ + a₂ * (z₁ + z₂) = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
  have l13 : a₁ + a₂ * (z₁ + z₃) = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
  have d23 : (z₂ - z₃) * a₂ = 0 := by linear_combination l12 - l13
  have ha2 : a₂ = 0 := (mul_eq_zero.mp d23).resolve_left (sub_ne_zero.mpr h23)
  have ha1 : a₁ = 0 := by linear_combination l12 - (z₁ + z₂) * ha2
  have ha0 : a₀ = 0 := by linear_combination e1 - z₁ * ha1 - z₁ ^ 2 * ha2
  exact ⟨ha0, ha1, ha2⟩

private lemma su_three_nonzeros {b0 b1 : ℂ} (hne : b0 ≠ 0 ∨ b1 ≠ 0) :
    ∃ z₁ z₂ z₃ : ℂ, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      b0 + b1 * z₁ ≠ 0 ∧ b0 + b1 * z₂ ≠ 0 ∧ b0 + b1 * z₃ ≠ 0 := by
  by_cases hb1 : b1 = 0
  · have hb0 : b0 ≠ 0 := hne.resolve_right (not_not.mpr hb1)
    refine ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> simp [hb1, hb0]
  · let r : ℂ := -b0 / b1
    refine ⟨r + 1, r + 2, r + 3,
      fun h => by norm_num at h,
      fun h => by norm_num at h,
      fun h => by norm_num at h, ?_, ?_, ?_⟩
    · have h : b0 + b1 * (r + 1) = b1 := by dsimp only [r]; field_simp [hb1]; ring
      rw [h]; exact hb1
    · have h : b0 + b1 * (r + 2) = 2 * b1 := by dsimp only [r]; field_simp [hb1]; ring
      rw [h]; exact mul_ne_zero (by norm_num) hb1
    · have h : b0 + b1 * (r + 3) = 3 * b1 := by dsimp only [r]; field_simp [hb1]; ring
      rw [h]; exact mul_ne_zero (by norm_num) hb1

private lemma su_det_lincomb_rows (c0 c1 t0 t1 : ℂ)
    (M : Matrix SpinIndex SpinIndex ℂ) (v u0 u1 : Fin 3 → ℂ) :
    (Matrix.of ![c0 • v,
      c1 • (M 0 0 • u0 + M 1 0 • u1) + t0 • v,
      c1 • (M 0 1 • u0 + M 1 1 • u1) + t1 • v]).det =
      c0 * c1 ^ 2 * M.det * (Matrix.of ![v, u0, u1]).det := by
  simp only [Matrix.det_fin_three, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma su_coordPartial_congr {f₁ f₂ : Point → ℂ} {x : Point} {i : Index}
    (h : f₁ =ᶠ[𝓝 x] f₂) : coordPartial i f₁ x = coordPartial i f₂ x := by
  have ht : Tendsto (shift x i) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have hc : ContinuousAt (shift x i) (0 : ℂ) := (continuous_shift x i).continuousAt
    simpa only [shift_zero] using hc.tendsto
  exact Filter.EventuallyEq.deriv_eq (ht.eventually h)

private lemma su_markScalarCurvature_congr {g₁ g₂ : MetricField}
    (h : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    markScalarCurvature g₁ = markScalarCurvature g₂ := by
  have hinv : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁ =ᶠ[𝓝 (0 : Point)]
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂ :=
    h.mono fun x hx => by
      change (g₁ x)⁻¹ = (g₂ x)⁻¹
      rw [hx]
  have hfirst : ∀ i b c, (fun x => metricFirst g₁ x i b c) =ᶠ[𝓝 (0 : Point)]
      (fun x => metricFirst g₂ x i b c) := by
    intro i b c
    filter_upwards [h.eventually_nhds] with x hx
    exact su_coordPartial_congr (hx.mono fun y hy => congrFun (congrFun hy b) c)
  have hconn : ∀ b c m,
      (fun x => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x b c m) =ᶠ[𝓝 (0 : Point)]
      (fun x => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x b c m) := by
    intro b c m
    have hlow : ∀ n, (fun x => CoordinateCurvature.lowerConnection (metricFirst g₁ x) b c n) =ᶠ[𝓝 (0 : Point)]
        (fun x => CoordinateCurvature.lowerConnection (metricFirst g₂ x) b c n) := fun n => by
      filter_upwards [hfirst b c n, hfirst c b n, hfirst n b c] with x h1 h2 h3
      simp only [CoordinateCurvature.lowerConnection, h1, h2, h3]
    filter_upwards [hinv, eventually_all.mpr hlow] with x hxinv hxlow
    simp only [connection, Matrix.mulVec, dotProduct, hxinv, hxlow]
  have hrc : ∀ a b c m,
      raisedCurvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) 0 a b c m =
      raisedCurvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) 0 a b c m := by
    intro a b c m
    have h1 := su_coordPartial_congr (i := a) (hconn b c m)
    have h2 := su_coordPartial_congr (i := b) (hconn a c m)
    have h3 : ∀ a' b' m',
        connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) 0 a' b' m' =
        connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) 0 a' b' m' :=
      fun a' b' m' => (hconn a' b' m').self_of_nhds
    simp only [raisedCurvature, h1, h2, h3]
  have hcurv : ∀ a b c d,
      curvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) 0 a b c d =
      curvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) 0 a b c d := by
    intro a b c d
    simp only [curvature, h.self_of_nhds, hrc]
  have hric : ∀ b c,
      WaveMetricGeometry.ricci g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) 0 b c =
      WaveMetricGeometry.ricci g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) 0 b c := by
    intro b c
    simp only [WaveMetricGeometry.ricci, hinv.self_of_nhds, hcurv]
  simp only [markScalarCurvature, hinv.self_of_nhds, hric]

private lemma su_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private lemma su_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {k : ι}
    (hpq : AtlasSame O φ p q) (hpk : AtlasInChart O p k) :
    AtlasInChart O q k ∧ atlasCoord φ q k = atlasCoord φ p k := by
  have hqp := su_atlasSame_symm hA hpq
  have htr := hA.2.2.2.2.2.2.1 q.1 p.1 k q.2 hqp.1 (hqp.2.symm ▸ hpk)
  exact ⟨htr.1, by unfold atlasCoord; rw [← htr.2, hqp.2]⟩

private lemma su_atlasCoord_mem_O {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 := hA.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 (h2.symm ▸ hj)
  exact ⟨h3.1, by unfold atlasCoord; rw [← h3.2, h2]⟩

private lemma su_isOpen_and_diffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {D : Set E} {f : E → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hD_open : IsOpen D) (hf : IsAtlasHolOn O φ D f) (i : ι) :
    IsOpen {p : E | p ∈ D ∧ AtlasInChart O (f p) i} ∧
    DifferentiableOn ℂ (fun p : E => atlasCoord φ (f p) i)
      {p : E | p ∈ D ∧ AtlasInChart O (f p) i} := by
  have hloc : ∀ p ∈ {p : E | p ∈ D ∧ AtlasInChart O (f p) i},
      ∃ V ∈ 𝓝 p, V ⊆ {q : E | q ∈ D ∧ AtlasInChart O (f q) i} ∧
        DifferentiableAt ℂ (fun q : E => atlasCoord φ (f q) i) p := by
    intro p ⟨hpD, hpi⟩
    obtain ⟨j, hj_ev, hj_diff⟩ := hf p hpD
    have hpj : AtlasInChart O (f p) j := hj_ev.self_of_nhds
    have hOji : atlasCoord φ (f p) j ∈ O j i := (su_atlasCoord_mem_O hA hpj hpi).1
    have hV_mem : {q : E | q ∈ D ∧ AtlasInChart O (f q) j ∧ atlasCoord φ (f q) j ∈ O j i} ∈ 𝓝 p :=
      Filter.inter_mem (hD_open.mem_nhds hpD) (Filter.inter_mem hj_ev
        (hj_diff.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds hOji)))
    refine ⟨_, hV_mem, fun q ⟨hqD, hqj, hqO⟩ => ?_, ?_⟩
    · exact ⟨hqD, (hA.2.2.2.2.2.2.1 (f q).1 j i (f q).2 hqj hqO).1⟩
    · have hcomp : DifferentiableAt ℂ (fun q : E => φ j i (atlasCoord φ (f q) j)) p :=
        ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hOji)).comp p hj_diff
      refine hcomp.congr_of_eventuallyEq (Filter.mem_of_superset hV_mem fun q ⟨_, hqj, hqO⟩ => ?_)
      exact (hA.2.2.2.2.2.2.1 (f q).1 j i (f q).2 hqj hqO).2.symm
  refine ⟨isOpen_iff_mem_nhds.mpr fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨V, hV, hsub, _⟩ := hloc p hp
    exact Filter.mem_of_superset hV hsub
  · obtain ⟨_, _, _, hdiff⟩ := hloc p hp
    exact hdiff.differentiableWithinAt

private lemma su_own_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {D : Set E} {f : E → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hf : IsAtlasHolOn O φ D f) {x : E} (hx : x ∈ D) :
    AtlasInChart O (f x) (f x).1 := by
  obtain ⟨j, hj, _⟩ := hf x hx
  have hU : (f x).2 ∈ U (f x).1 := (hA.2.1 _ j).2 hj.self_of_nhds
  show (f x).2 ∈ O (f x).1 (f x).1
  rwa [(hA.2.2.1 _).1]

/-! ### Part B: Pointwise Metric Uniqueness via `FullSpinGroup` -/

private theorem su_pointwise_eq
    (hOsg : T_holo_osgood) (hMob : T_7_1_p1_line_mobius)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {r : ℝ} {g g_can : MetricField} {E_can : MPt → Matrix Index Index ℂ}
    {u_can : MPt → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    {k_can : MPt → Bool → ℂ → ι → ℂ}
    (hA : IsHoloAtlas 3 U O φ)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (hℓ_emb : ∀ y ∈ Metric.ball (0 : MPt) r, IsLineEmbedding O φ (ℓ y))
    {x : MPt} (hx : x ∈ Metric.ball (0 : MPt) r)
    (hE1_unit : IsUnit (E_can x).det)
    (hE1_gram : (E_can x).transpose * g_can x * E_can x = FixedTangent.metric)
    (hu1_mark : IsOrdinaryMarking O φ (fun y => ℓ (x + (E_can x).mulVec y)) (u_can x))
    (hk1_cal : IsLineCentralCalibration O φ lam τ (ℓ x) (k_can x))
    (hroot1 : IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E_can x).mulVec y)) aK (k_can x) (u_can x))
    {E₂ : MPt →L[ℂ] MPt} {m₂ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {k₂ : Bool → ℂ → ι → ℂ} {u₂ : SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    (hE2_gram : ∀ v v' : MPt, ∑ c, ∑ d, E₂ v c * g x c d * E₂ v' d =
      ∑ c, ∑ d, v c * FixedTangent.metric c d * v' d)
    (hm2_hol_nhds : ∃ W ∈ 𝓝 (0 : MPt), ∀ a,
      IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × ℂ => m₂ y.1 a y.2))
    (hm2_img : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ, ∃ a' ζ', AtlasSame O φ (m₂ y a ζ) (ℓ (x + E₂ y) a' ζ'))
    (hm2_emb0 : IsLineEmbedding O φ (m₂ 0))
    (hu2_mark : IsOrdinaryMarking O φ m₂ u₂)
    (hk2_cal : IsLineCentralCalibration O φ lam τ (m₂ 0) k₂)
    (hroot2 : IsOrdinaryRootCalibration O φ m₂ aK k₂ u₂) :
    g x = g_can x := by
  let E₁ : Matrix Index Index ℂ := E_can x
  let M₂ : Matrix Index Index ℂ := LinearMap.toMatrix' E₂.toLinearMap
  have hM2_apply : ∀ v : MPt, M₂.mulVec v = E₂ v := fun v => by
    change (Matrix.toLin' (LinearMap.toMatrix' E₂.toLinearMap)) v = E₂ v
    rw [Matrix.toLin'_toMatrix']; rfl
  have hM2_gram : M₂.transpose * g x * M₂ = FixedTangent.metric := by
    ext a b
    have h := hE2_gram (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))
    have hEa : E₂ (Pi.single a (1 : ℂ)) = fun c => M₂ c a := funext fun c => by
      rw [← hM2_apply]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hEb : E₂ (Pi.single b (1 : ℂ)) = fun d => M₂ d b := funext fun d => by
      rw [← hM2_apply]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hEa, hEb] at h
    have hrhs : ∑ c, ∑ d, (Pi.single a (1 : ℂ) : MPt) c * FixedTangent.metric c d *
        (Pi.single b (1 : ℂ) : MPt) d = FixedTangent.metric a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb; rw [Pi.single_eq_of_ne hdb, mul_zero]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      · intro c _ hca
        exact Finset.sum_eq_zero fun d _ => by rw [Pi.single_eq_of_ne hca, zero_mul, zero_mul]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
    rw [hrhs] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring).trans h
  have hη_unit : IsUnit FixedTangent.metric.det :=
    Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self
  have hM2_det_ne : M₂.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hM2_gram
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
    exact (isUnit_iff_ne_zero.mp hη_unit) hd.symm
  obtain ⟨W₂_nhd, hW₂_mem, hm2_hol_raw⟩ := hm2_hol_nhds
  obtain ⟨W₂, hW₂_sub, hW₂_open, h0W₂⟩ := mem_nhds_iff.mp hW₂_mem
  have hm2_hol : ∀ a, IsAtlasHolOn O φ (W₂ ×ˢ Set.univ) (fun p : MPt × ℂ => m₂ p.1 a p.2) :=
    fun a p hp => hm2_hol_raw a p ⟨hW₂_sub hp.1, hp.2⟩
  let m₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ) := fun y => ℓ (x + E₁.mulVec y)
  have hm1_0 : m₁ 0 = ℓ x := by simp [m₁]
  have hℓx0 : (fun y => ℓ (x + (E_can x).mulVec y)) 0 = ℓ x := by simp only [Matrix.mulVec_zero, add_zero]
  let W₁ : Set MPt := {y : MPt | x + E₁.mulVec y ∈ Metric.ball (0 : MPt) r}
  have hW₁_cont : Continuous (fun y : MPt => x + E₁.mulVec y) :=
    continuous_const.add (Matrix.toLin' E₁).continuous_of_finiteDimensional
  have hW₁_open : IsOpen W₁ := Metric.isOpen_ball.preimage hW₁_cont
  have h0W₁ : (0 : MPt) ∈ W₁ := by
    show x + E₁.mulVec 0 ∈ Metric.ball (0 : MPt) r
    rwa [Matrix.mulVec_zero, add_zero]
  have hm1_hol : ∀ a, IsAtlasHolOn O φ (W₁ ×ˢ Set.univ) (fun p : MPt × ℂ => m₁ p.1 a p.2) := by
    intro a ⟨y, ζ⟩ ⟨hy, _⟩
    obtain ⟨j, hj_ev, hj_diff⟩ := hℓ_hol a (x + E₁.mulVec y, ζ) ⟨hy, Set.mem_univ _⟩
    let Ψ : MPt × ℂ → MPt × ℂ := fun p => (x + E₁.mulVec p.1, p.2)
    have hΨ_diff : DifferentiableAt ℂ Ψ (y, ζ) :=
      ((differentiableAt_const x).add
        ((Matrix.toLin' E₁).toContinuousLinearMap.differentiableAt.comp (y, ζ) differentiableAt_fst)).prodMk
        differentiableAt_snd
    have hcomp : DifferentiableAt ℂ ((fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) j) ∘ Ψ) (y, ζ) :=
      hj_diff.comp (y, ζ) hΨ_diff
    exact ⟨j, hΨ_diff.continuousAt.preimage_mem_nhds hj_ev, hcomp⟩
  have hσ1_hol : ∀ a, IsAtlasHolOn O φ Set.univ (ℓ x a) := fun a ζ _ => by
    obtain ⟨j, hj, hjd⟩ := hℓ_hol a (x, ζ) ⟨hx, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun w : ℂ => (x, w)) ζ :=
      (differentiableAt_const x).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp ζ hc⟩
  have hσ2_hol : ∀ a, IsAtlasHolOn O φ Set.univ (m₂ 0 a) := fun a ζ _ => by
    obtain ⟨j, hj, hjd⟩ := hm2_hol a (0, ζ) ⟨h0W₂, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun w : ℂ => ((0 : MPt), w)) ζ :=
      (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp ζ hc⟩
  have himg0 : ∀ a ζ, ∃ a' ζ', AtlasSame O φ (m₂ 0 a ζ) (ℓ x a' ζ') := by
    have h0 := hm2_img.self_of_nhds
    simpa only [map_zero, add_zero] using h0
  obtain ⟨B, hB_det, _, _, hB_vel⟩ :=
    hMob.1 hA hσ1_hol hσ2_hol (hℓ_emb x hx) hm2_emb0 himg0
  let P : Matrix Index Index ℂ := E₁⁻¹ * M₂
  have hE1P : E₁ * P = M₂ := by
    dsimp only [P]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv E₁ hE1_unit, Matrix.one_mul]
  let Q : SpinIndex → SpinIndex → SpinIndex → SpinIndex → ℂ := fun C D' A A' =>
    ∑ C' : SpinIndex, B C' D' * P (C, C') (A, A')
  have hkey_rel : ∀ (ζ : ℂ), B 0 0 + B 0 1 * ζ ≠ 0 →
      let lamB := B 0 0 + B 0 1 * ζ
      let w := (B 1 0 + B 1 1 * ζ) / lamB
      let i := (ℓ x false w).1
      ∀ (A A' : SpinIndex), ∃ t : ℂ,
        (lamB * p1LinearCoeff false ζ A') • u₂ A false ζ i =
          (∑ C : SpinIndex, (Q C 0 A A' + Q C 1 A A' * ζ) • u_can x C false w i) +
            t • curveVel φ (ℓ x) false w i := by
    intro ζ hlamB
    dsimp only
    let lamB := B 0 0 + B 0 1 * ζ
    let w := (B 1 0 + B 1 1 * ζ) / lamB
    let i := (ℓ x false w).1
    have hi1 : AtlasInChart O (ℓ x false w) i := su_own_chart hA (hσ1_hol false) (Set.mem_univ w)
    have ⟨hsame, hvel_rel⟩ := hB_vel ζ i hlamB hi1
    have hi2 : AtlasInChart O (m₂ 0 false ζ) i :=
      (su_atlasSame_inChart hA (su_atlasSame_symm hA hsame) hi1).1
    intro A A'
    let v : MPt := Pi.single (A, A') (1 : ℂ)
    let v₁ : MPt := P.mulVec v
    have hE2v : ∀ s : ℂ, E₂ (s • v) = E₁.mulVec (s • v₁) := fun s => by
      rw [← hM2_apply, ← hE1P, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have ⟨hS2_open, hS2_diff⟩ := su_isOpen_and_diffOn hA (hW₂_open.prod isOpen_univ) (hm2_hol false) i
    let γ : ℂ → ι × (Fin 3 → ℂ) := fun s => m₂ (s • v) false ζ
    have hline_cont : ContinuousAt (fun s : ℂ => (s • v, ζ)) 0 :=
      (continuousAt_id.smul continuousAt_const).prodMk continuousAt_const
    have hγ_in : ∀ᶠ s in 𝓝 (0 : ℂ), AtlasInChart O (γ s) i := by
      have h0mem : ((0 : ℂ) • v, ζ) ∈ {p : MPt × ℂ | p ∈ W₂ ×ˢ Set.univ ∧ AtlasInChart O (m₂ p.1 false p.2) i} := by
        rw [zero_smul]; exact ⟨⟨h0W₂, Set.mem_univ _⟩, hi2⟩
      exact Filter.mem_of_superset (hline_cont.preimage_mem_nhds (hS2_open.mem_nhds h0mem)) fun _ h => h.2
    have hγ_an : AnalyticAt ℂ (fun s : ℂ => atlasCoord φ (γ s) i) 0 := by
      have h0mem : ((0 : ℂ) • v, ζ) ∈ {p : MPt × ℂ | p ∈ W₂ ×ˢ Set.univ ∧ AtlasInChart O (m₂ p.1 false p.2) i} := by
        rw [zero_smul]; exact ⟨⟨h0W₂, Set.mem_univ _⟩, hi2⟩
      have hU_open : IsOpen ((fun s : ℂ => (s • v, ζ)) ⁻¹'
          {p : MPt × ℂ | p ∈ W₂ ×ˢ Set.univ ∧ AtlasInChart O (m₂ p.1 false p.2) i}) :=
        hS2_open.preimage ((continuous_id.smul continuous_const).prodMk continuous_const)
      have hdiff_on : DifferentiableOn ℂ (fun s : ℂ => atlasCoord φ (γ s) i)
          ((fun s : ℂ => (s • v, ζ)) ⁻¹'
            {p : MPt × ℂ | p ∈ W₂ ×ˢ Set.univ ∧ AtlasInChart O (m₂ p.1 false p.2) i}) := fun s hs => by
        have hcomp : DifferentiableAt ℂ
            ((fun p : MPt × ℂ => atlasCoord φ (m₂ p.1 false p.2) i) ∘ (fun s : ℂ => (s • v, ζ))) s :=
          ((hS2_diff _ hs).differentiableAt (hS2_open.mem_nhds hs)).comp s
            ((differentiableAt_id.smul_const v).prodMk (differentiableAt_const ζ))
        exact hcomp.differentiableWithinAt
      exact AnalyticAt.pi fun c => hOsg ℂ _ (fun s => atlasCoord φ (γ s) i c) hU_open
        (fun s hs => ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt s
          (hdiff_on s hs))) 0 h0mem
    have hγ_ev : ∀ᶠ s in 𝓝 (0 : ℂ), ∃ a' ζ', AtlasSame O φ (γ s) (m₁ (s • v₁) a' ζ') := by
      have hc : ContinuousAt (fun s : ℂ => s • v) 0 := continuousAt_id.smul continuousAt_const
      have ht : Tendsto (fun s : ℂ => s • v) (𝓝 (0 : ℂ)) (𝓝 (0 : MPt)) := by
        simpa only [zero_smul] using hc.tendsto
      filter_upwards [ht.eventually hm2_img] with s hs
      obtain ⟨a', ζ', h'⟩ := hs false ζ
      refine ⟨a', ζ', ?_⟩
      simpa only [γ, m₁, hE2v s] using h'
    have hm1_p1 : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a z a' z', P1Same a z a' z' →
        AtlasSame O φ (m₁ y a z) (m₁ y a' z') :=
      Filter.mem_of_superset (hW₁_open.mem_nhds h0W₁) fun y hy => (hℓ_emb _ hy).1
    have hg_an : AnalyticAt ℂ (fun s : ℂ => s • v₁) 0 :=
      (analyticAt_id (z := (0 : ℂ))).fun_smul analyticAt_const
    have hg_d : HasDerivAt (fun s : ℂ => s • v₁) v₁ 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v₁
    obtain ⟨t_imp, ht_imp⟩ := hMob.2 hA hW₁_open h0W₁ hm1_hol (by simpa only [hm1_0] using hℓ_emb x hx)
      hm1_p1 hg_an (zero_smul _ _) hg_d
      hγ_in hγ_an (by simpa only [γ, zero_smul, hm1_0] using hsame) hγ_ev
      (by simpa only [hm1_0] using hi1)
    rw [hm1_0] at ht_imp
    obtain ⟨t₂, ht₂⟩ := hu2_mark.2.2 v false ζ i hi2
    obtain ⟨t₁, ht₁⟩ := hu1_mark.2.2 v₁ false w i (by simpa only [hℓx0] using hi1)
    rw [hℓx0] at ht₁
    have hsum2 : ∑ C : SpinIndex, (∑ C' : SpinIndex, v (C, C') * p1LinearCoeff false ζ C') • u₂ C false ζ i =
        p1LinearCoeff false ζ A' • u₂ A false ζ i := by
      rw [Finset.sum_eq_single A]
      · rw [Finset.sum_eq_single A']
        · simp [v]
        · intro C' _ hC'
          change (Pi.single (A, A') (1 : ℂ) : MPt) (A, C') * p1LinearCoeff false ζ C' = 0
          rw [Pi.single_eq_of_ne (fun h => hC' (congrArg Prod.snd h)), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro C _ hC
        have hz : ∑ C', v (C, C') * p1LinearCoeff false ζ C' = 0 :=
          Finset.sum_eq_zero fun C' _ => by
            change (Pi.single (A, A') (1 : ℂ) : MPt) (C, C') * p1LinearCoeff false ζ C' = 0
            rw [Pi.single_eq_of_ne (fun h => hC (congrArg Prod.fst h)), zero_mul]
        rw [hz, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum2] at ht₂
    have hv1_eq : ∀ C C', v₁ (C, C') = P (C, C') (A, A') := fun C C' => by
      simp [v₁, v, Matrix.mulVec_single]
    have hlam_pi : ∀ C' : SpinIndex,
        lamB * p1LinearCoeff false w C' = B C' 0 + B C' 1 * ζ := fun C' => by
      by_cases hC' : C' = 0
      · subst hC'; simp [p1LinearCoeff, lamB]
      · have hC'1 : C' = 1 := Fin.ext (by have := C'.isLt; have : C'.1 ≠ 0 := fun h => hC' (Fin.ext h); omega)
        subst hC'1
        simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, one_ne_zero]
        exact mul_div_cancel₀ _ hlamB
    have hsum1 : lamB • ∑ C : SpinIndex, (∑ C' : SpinIndex, v₁ (C, C') * p1LinearCoeff false w C') •
        u_can x C false w i =
        ∑ C : SpinIndex, (Q C 0 A A' + Q C 1 A A' * ζ) • u_can x C false w i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [smul_smul]; congr 1
      rw [Finset.mul_sum]
      have hsc : ∀ C' : SpinIndex,
          lamB * (v₁ (C, C') * p1LinearCoeff false w C') =
            B C' 0 * P (C, C') (A, A') + B C' 1 * P (C, C') (A, A') * ζ := fun C' => by
        rw [hv1_eq C C', mul_left_comm, hlam_pi C']; ring
      simp_rw [hsc, Finset.sum_add_distrib, ← Finset.sum_mul, Q]
    refine ⟨lamB * (t₁ + t_imp - t₂ * (lamB ^ 2)⁻¹), ?_⟩
    have hd2 : deriv (fun s : ℂ => atlasCoord φ (m₂ (s • v) false ζ) i) 0 =
        p1LinearCoeff false ζ A' • u₂ A false ζ i +
          (t₂ * (lamB ^ 2)⁻¹) • curveVel φ (ℓ x) false w i := by
      have h1 := eq_add_of_sub_eq' ht₂
      rw [hvel_rel, smul_smul] at h1
      exact h1
    have hd1 : deriv (fun s : ℂ => atlasCoord φ (m₁ (s • v₁) false w) i) 0 =
        (∑ C : SpinIndex, (∑ C' : SpinIndex, v₁ (C, C') * p1LinearCoeff false w C') •
          u_can x C false w i) + t₁ • curveVel φ (ℓ x) false w i :=
      eq_add_of_sub_eq' ht₁
    have hcomb : p1LinearCoeff false ζ A' • u₂ A false ζ i =
        (∑ C : SpinIndex, (∑ C' : SpinIndex, v₁ (C, C') * p1LinearCoeff false w C') •
          u_can x C false w i) + (t₁ + t_imp - t₂ * (lamB ^ 2)⁻¹) • curveVel φ (ℓ x) false w i := by
      have h0 : deriv (fun s : ℂ => atlasCoord φ (γ s) i) 0 =
          deriv (fun s : ℂ => atlasCoord φ (m₂ (s • v) false ζ) i) 0 := rfl
      rw [h0, hd2, hd1] at ht_imp
      ext c
      have hc := congrFun ht_imp c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    have hsc := congrArg (fun z : Fin 3 → ℂ => lamB • z) hcomb
    rw [smul_smul, smul_add, hsum1, smul_smul] at hsc
    exact hsc
  have hB0_ne : B 0 0 ≠ 0 ∨ B 0 1 ≠ 0 := by
    by_contra h; push Not at h
    have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa only [Matrix.det_fin_two] using hB_det
    rw [h.1, h.2] at hd; norm_num at hd
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hz1, hz2, hz3⟩ := su_three_nonzeros hB0_ne
  have hQ_poly : ∀ (ζ : ℂ), B 0 0 + B 0 1 * ζ ≠ 0 → ∀ (C A : SpinIndex),
      (-Q C 0 A 1) + (Q C 0 A 0 - Q C 1 A 1) * ζ + Q C 1 A 0 * ζ ^ 2 = 0 := by
    intro ζ hlamB C A
    let lamB := B 0 0 + B 0 1 * ζ
    let w := (B 1 0 + B 1 1 * ζ) / lamB
    let i := (ℓ x false w).1
    have hi1 : AtlasInChart O (ℓ x false w) i := su_own_chart hA (hσ1_hol false) (Set.mem_univ w)
    obtain ⟨t0, ht0⟩ := hkey_rel ζ hlamB A 0
    obtain ⟨t1, ht1⟩ := hkey_rel ζ hlamB A 1
    simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, ite_true, one_ne_zero, mul_one] at ht0 ht1
    have hdiff : (t1 - ζ * t0) • curveVel φ (ℓ x) false w i +
        ((Q 0 0 A 1 + Q 0 1 A 1 * ζ) - ζ * (Q 0 0 A 0 + Q 0 1 A 0 * ζ)) • u_can x 0 false w i +
        ((Q 1 0 A 1 + Q 1 1 A 1 * ζ) - ζ * (Q 1 0 A 0 + Q 1 1 A 0 * ζ)) • u_can x 1 false w i = 0 := by
      ext c
      have h0c := congrFun ht0 c; have h1c := congrFun ht1 c
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0c h1c ⊢
      linear_combination -h1c + ζ * h0c
    have hli := hu1_mark.2.1 false w i (by simpa only [hℓx0] using hi1)
    rw [hℓx0] at hli
    let coeff : Fin 3 → ℂ := ![t1 - ζ * t0,
      (Q 0 0 A 1 + Q 0 1 A 1 * ζ) - ζ * (Q 0 0 A 0 + Q 0 1 A 0 * ζ),
      (Q 1 0 A 1 + Q 1 1 A 1 * ζ) - ζ * (Q 1 0 A 0 + Q 1 1 A 0 * ζ)]
    have hlc : ∑ k : Fin 3, coeff k • ![curveVel φ (ℓ x) false w i,
        u_can x 0 false w i, u_can x 1 false w i] k = 0 := by
      simpa only [Fin.sum_univ_three, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hdiff
    have hcz := Fintype.linearIndependent_iff.mp hli coeff hlc
    by_cases hC0 : C = 0
    · subst hC0
      have h1 : (Q 0 0 A 1 + Q 0 1 A 1 * ζ) - ζ * (Q 0 0 A 0 + Q 0 1 A 0 * ζ) = 0 := hcz 1
      linear_combination -h1
    · have hC1 : C = 1 := Fin.ext (by have := C.isLt; have : C.1 ≠ 0 := fun h => hC0 (Fin.ext h); omega)
      subst hC1
      have h2 : (Q 1 0 A 1 + Q 1 1 A 1 * ζ) - ζ * (Q 1 0 A 0 + Q 1 1 A 0 * ζ) = 0 := hcz 2
      linear_combination -h2
  let M : Matrix SpinIndex SpinIndex ℂ := Matrix.of fun C A => Q C 0 A 0
  have hQ_struct : ∀ C A, Q C 0 A 1 = 0 ∧ Q C 1 A 0 = 0 ∧ Q C 1 A 1 = M C A := fun C A => by
    have ⟨h0, h1, h2⟩ := su_quad_zero_of_three h12 h13 h23
      (hQ_poly z₁ hz1 C A) (hQ_poly z₂ hz2 C A) (hQ_poly z₃ hz3 C A)
    exact ⟨by linear_combination -h0, h2, by change Q C 1 A 1 = Q C 0 A 0; linear_combination -h1⟩
  let Bti : Matrix SpinIndex SpinIndex ℂ := !![B 1 1, -B 1 0; -B 0 1, B 0 0]
  have hBti00 : Bti 0 0 = B 1 1 := rfl
  have hBti01 : Bti 0 1 = -B 1 0 := rfl
  have hBti10 : Bti 1 0 = -B 0 1 := rfl
  have hBti11 : Bti 1 1 = B 0 0 := rfl
  have hBti_det : Bti.det = 1 := by
    have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa only [Matrix.det_fin_two] using hB_det
    rw [Matrix.det_fin_two, hBti00, hBti01, hBti10, hBti11]
    linear_combination hd
  have hBti_mul_Bt : Bti * B.transpose = 1 := by
    have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa only [Matrix.det_fin_two] using hB_det
    ext a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hBti00, hBti01]
      linear_combination hd
    · subst ha
      have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); omega)
      subst hb1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (by decide : (0 : SpinIndex) ≠ 1),
        Fin.sum_univ_two, hBti00, hBti01]
      ring
    · subst hb
      have ha1 : a = 1 := Fin.ext (by have := a.isLt; have : a.1 ≠ 0 := fun h => ha (Fin.ext h); omega)
      subst ha1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (by decide : (1 : SpinIndex) ≠ 0),
        Fin.sum_univ_two, hBti10, hBti11]
      ring
    · have ha1 : a = 1 := Fin.ext (by have := a.isLt; have : a.1 ≠ 0 := fun h => ha (Fin.ext h); omega)
      have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); omega)
      subst ha1; subst hb1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hBti10, hBti11]
      linear_combination hd
  have hP_factor : ∀ (a b : Index), P a b = M a.1 b.1 * Bti a.2 b.2 := by
    rintro ⟨C, C'⟩ ⟨A, A'⟩
    have hcalc : ∑ D' : SpinIndex, Bti C' D' * Q C D' A A' = P (C, C') (A, A') := by
      simp only [Q, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ E' : SpinIndex,
          ∑ D' : SpinIndex, Bti C' D' * (B E' D' * P (C, E') (A, A')) =
            (Bti * B.transpose) C' E' * P (C, E') (A, A') := fun E' => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun D' _ => by ring
      simp_rw [hterm, hBti_mul_Bt]
      rw [Finset.sum_eq_single C']
      · simp
      · intro E' _ hE'; rw [Matrix.one_apply_ne (Ne.symm hE'), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hcalc, Fin.sum_univ_two]
    by_cases hA' : A' = 0
    · subst hA'; rw [(hQ_struct C A).2.1, mul_zero, add_zero]
      change Bti C' 0 * M C A = M C A * Bti C' 0; ring
    · have hA'1 : A' = 1 := Fin.ext (by have := A'.isLt; have : A'.1 ≠ 0 := fun h => hA' (Fin.ext h); omega)
      subst hA'1; rw [(hQ_struct C A).1, (hQ_struct C A).2.2, mul_zero, zero_add]; ring
  have hM_det : M.det = 1 := by
    let lam0 := B 0 0 + B 0 1 * z₁
    have hlam0_ne : lam0 ≠ 0 := hz1
    let w0 := (B 1 0 + B 1 1 * z₁) / lam0
    let i := (ℓ x false w0).1
    have hi1 : AtlasInChart O (ℓ x false w0) i := su_own_chart hA (hσ1_hol false) (Set.mem_univ w0)
    have ⟨hsame0, hvel0⟩ := hB_vel z₁ i hz1 hi1
    have hi2 : AtlasInChart O (m₂ 0 false z₁) i :=
      (su_atlasSame_inChart hA (su_atlasSame_symm hA hsame0) hi1).1
    have hcoord0 : atlasCoord φ (m₂ 0 false z₁) i = atlasCoord φ (ℓ x false w0) i :=
      (su_atlasSame_inChart hA (su_atlasSame_symm hA hsame0) hi1).2
    have hk2_eq := hk2_cal.2.2.2.2 false z₁ i hi2
    have hk1_eq := hk1_cal.2.2.2.2 false w0 i hi1
    simp only [Bool.false_eq_true, ite_false] at hk2_eq hk1_eq
    rw [hcoord0, hvel0, map_smul, smul_eq_mul] at hk2_eq
    have hτ_ne : τ i (atlasCoord φ (ℓ x false w0) i) (curveVel φ (ℓ x) false w0 i) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk1_eq; exact neg_ne_zero.mpr one_ne_zero hk1_eq.symm
    have hk_sq : k₂ false z₁ i ^ 2 = lam0 ^ 2 * k_can x false w0 i ^ 2 := by
      have h1 : k₂ false z₁ i ^ 2 * (lam0 ^ 2)⁻¹ = k_can x false w0 i ^ 2 := by
        apply mul_right_cancel₀ hτ_ne
        calc k₂ false z₁ i ^ 2 * (lam0 ^ 2)⁻¹ * τ i (atlasCoord φ (ℓ x false w0) i) (curveVel φ (ℓ x) false w0 i)
            = -1 := by linear_combination hk2_eq
          _ = k_can x false w0 i ^ 2 * τ i (atlasCoord φ (ℓ x false w0) i) (curveVel φ (ℓ x) false w0 i) :=
              hk1_eq.symm
      have hlam2 : lam0 ^ 2 ≠ 0 := pow_ne_zero 2 hlam0_ne
      calc k₂ false z₁ i ^ 2 = k₂ false z₁ i ^ 2 * (lam0 ^ 2)⁻¹ * lam0 ^ 2 := by
            rw [mul_assoc, inv_mul_cancel₀ hlam2, mul_one]
        _ = lam0 ^ 2 * k_can x false w0 i ^ 2 := by rw [h1]; ring
    have hk_pow4 : k₂ false z₁ i ^ 4 = lam0 ^ 4 * k_can x false w0 i ^ 4 := by
      calc k₂ false z₁ i ^ 4 = (k₂ false z₁ i ^ 2) ^ 2 := by ring
        _ = (lam0 ^ 2 * k_can x false w0 i ^ 2) ^ 2 := by rw [hk_sq]
        _ = lam0 ^ 4 * k_can x false w0 i ^ 4 := by ring
    obtain ⟨t0, ht0⟩ := hkey_rel z₁ hz1 0 0
    obtain ⟨t1, ht1⟩ := hkey_rel z₁ hz1 1 0
    simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, ite_true, mul_one,
      Fin.sum_univ_two, (hQ_struct 0 0).2.1, (hQ_struct 1 0).2.1,
      (hQ_struct 0 1).2.1, (hQ_struct 1 1).2.1, zero_mul, add_zero] at ht0 ht1
    have hu2_0 : u₂ 0 false z₁ i =
        lam0⁻¹ • (M 0 0 • u_can x 0 false w0 i + M 1 0 • u_can x 1 false w0 i) +
          (lam0⁻¹ * t0) • curveVel φ (ℓ x) false w0 i := by
      have hsc : lam0⁻¹ • (lam0 • u₂ 0 false z₁ i) =
          lam0⁻¹ • ((M 0 0 • u_can x 0 false w0 i + M 1 0 • u_can x 1 false w0 i) +
            t0 • curveVel φ (ℓ x) false w0 i) :=
        congrArg (fun z : Fin 3 → ℂ => lam0⁻¹ • z) ht0
      rw [smul_smul, inv_mul_cancel₀ hlam0_ne, one_smul, smul_add, smul_smul] at hsc
      exact hsc
    have hu2_1 : u₂ 1 false z₁ i =
        lam0⁻¹ • (M 0 1 • u_can x 0 false w0 i + M 1 1 • u_can x 1 false w0 i) +
          (lam0⁻¹ * t1) • curveVel φ (ℓ x) false w0 i := by
      have hsc : lam0⁻¹ • (lam0 • u₂ 1 false z₁ i) =
          lam0⁻¹ • ((M 0 1 • u_can x 0 false w0 i + M 1 1 • u_can x 1 false w0 i) +
            t1 • curveVel φ (ℓ x) false w0 i) :=
        congrArg (fun z : Fin 3 → ℂ => lam0⁻¹ • z) ht1
      rw [smul_smul, inv_mul_cancel₀ hlam0_ne, one_smul, smul_add, smul_smul] at hsc
      exact hsc
    have hr2 := hroot2 false z₁ i hi2
    have hr1 := hroot1 false w0 i (by simpa only [hℓx0] using hi1)
    simp only [Bool.false_eq_true, ite_false, hℓx0] at hr2 hr1
    rw [hcoord0, hk_pow4, hvel0, hu2_0, hu2_1] at hr2
    have hrow0 : (-1 : ℂ) • (lam0 ^ 2)⁻¹ • curveVel φ (ℓ x) false w0 i =
        (lam0 ^ 2)⁻¹ • ((-1 : ℂ) • curveVel φ (ℓ x) false w0 i) := by
      rw [smul_smul, smul_smul, mul_comm]
    have hrow1 : (lam0⁻¹ * t0) • curveVel φ (ℓ x) false w0 i =
        (-(lam0⁻¹ * t0)) • ((-1 : ℂ) • curveVel φ (ℓ x) false w0 i) := by
      rw [smul_smul]; congr 1; ring
    have hrow2 : (lam0⁻¹ * t1) • curveVel φ (ℓ x) false w0 i =
        (-(lam0⁻¹ * t1)) • ((-1 : ℂ) • curveVel φ (ℓ x) false w0 i) := by
      rw [smul_smul]; congr 1; ring
    rw [hrow0, hrow1, hrow2, su_det_lincomb_rows] at hr2
    have hcancel : lam0 ^ 4 * ((lam0 ^ 2)⁻¹ * lam0⁻¹ ^ 2) = 1 := by field_simp [hlam0_ne]
    calc M.det = M.det * (aK i (atlasCoord φ (ℓ x false w0) i) * k_can x false w0 i ^ 4 *
          (Matrix.of ![(-1 : ℂ) • curveVel φ (ℓ x) false w0 i,
            u_can x 0 false w0 i, u_can x 1 false w0 i]).det) := by rw [hr1, mul_one]
      _ = aK i (atlasCoord φ (ℓ x false w0) i) * (lam0 ^ 4 * k_can x false w0 i ^ 4) *
          ((lam0 ^ 2)⁻¹ * lam0⁻¹ ^ 2 * M.det *
            (Matrix.of ![(-1 : ℂ) • curveVel φ (ℓ x) false w0 i,
              u_can x 0 false w0 i, u_can x 1 false w0 i]).det) := by
            linear_combination -(aK i (atlasCoord φ (ℓ x false w0) i) * k_can x false w0 i ^ 4 * M.det *
              (Matrix.of ![(-1 : ℂ) • curveVel φ (ℓ x) false w0 i,
                u_can x 0 false w0 i, u_can x 1 false w0 i]).det) * hcancel
      _ = 1 := hr2
  let gSpin : FullSpinGroup.Spin := (⟨M, hM_det⟩, ⟨Bti, hBti_det⟩)
  have hP_spin : P = FullSpinGroup.vectorMatrix gSpin := by
    ext a b; exact hP_factor a b
  have hP_gram : P.transpose * FixedTangent.metric * P = FixedTangent.metric := by
    ext a b
    have h := FullSpinGroup.metric_columns_preserved gSpin a b
    rw [← hP_spin] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring).trans h
  have hgram_eq : M₂.transpose * g x * M₂ = M₂.transpose * g_can x * M₂ := by
    calc M₂.transpose * g x * M₂ = FixedTangent.metric := hM2_gram
      _ = P.transpose * FixedTangent.metric * P := hP_gram.symm
      _ = P.transpose * (E₁.transpose * g_can x * E₁) * P := by rw [hE1_gram]
      _ = (E₁ * P).transpose * g_can x * (E₁ * P) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M₂.transpose * g_can x * M₂ := by rw [hE1P]
  have hM2t_unit : IsUnit M₂.transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM2_det_ne
  have hM2_unit : IsUnit M₂.det := isUnit_iff_ne_zero.mpr hM2_det_ne
  calc g x = (M₂.transpose⁻¹ * M₂.transpose) * g x * (M₂ * M₂⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hM2t_unit, Matrix.mul_nonsing_inv _ hM2_unit,
          Matrix.one_mul, Matrix.mul_one]
    _ = M₂.transpose⁻¹ * (M₂.transpose * g x * M₂) * M₂⁻¹ := by simp only [Matrix.mul_assoc]
    _ = M₂.transpose⁻¹ * (M₂.transpose * g_can x * M₂) * M₂⁻¹ := by rw [hgram_eq]
    _ = (M₂.transpose⁻¹ * M₂.transpose) * g_can x * (M₂ * M₂⁻¹) := by simp only [Matrix.mul_assoc]
    _ = g_can x := by
        rw [Matrix.nonsing_inv_mul _ hM2t_unit, Matrix.mul_nonsing_inv _ hM2_unit,
          Matrix.one_mul, Matrix.mul_one]

/-! ### Part C: Main Theorem -/

/-- Proof of `T_7_1_physical_scale_unique`. -/
theorem S_7_1_physical_scale_unique_v1
    (hOsg : T_holo_osgood) (hScaleFrame : T_7_1_holomorphic_scale_frame)
    (hMob : T_7_1_p1_line_mobius) :
    T_7_1_physical_scale_unique := by
  have hcanon : ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
      {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
      {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
      {κ : Bool → ℂ → ι → ℂ},
      IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
      ∃ g_can : MetricField,
        g_can 0 = FixedTangent.metric ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ i j, g_can x i j = g_can x j i) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), (g_can x).det ≠ 0) ∧
        (∀ g : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g →
          g =ᶠ[𝓝 (0 : MPt)] g_can) := by
    intro ι U O φ ℓ lam aK τ β κ hUnl
    have hA : IsHoloAtlas 3 U O φ := hUnl.1.1
    obtain ⟨r, g_can, E_can, u_can, k_can, hr_pos, hℓ_hol, _, hg_symm, hg0, _, _, hE_gram,
      hcal, _, _, _⟩ := hScaleFrame hUnl
    have hη_ne : FixedTangent.metric.det ≠ 0 :=
      isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
    refine ⟨g_can, hg0,
      Filter.mem_of_superset (Metric.ball_mem_nhds (0 : MPt) hr_pos) hg_symm,
      Filter.mem_of_superset (Metric.ball_mem_nhds (0 : MPt) hr_pos) (fun x hx => by
        intro h0
        have hd := congrArg Matrix.det (hE_gram x hx).2
        rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul] at hd
        exact hη_ne hd.symm),
      fun g hg => ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hr_pos, hg.2] with x hx hgx
    obtain ⟨E₂, m₂, k₂, u₂, hE2_gram, hm2_hol, hm2_img, hm2_emb0, hu2_mark, hk2_cal, hroot2⟩ := hgx
    exact su_pointwise_eq hOsg hMob hA hℓ_hol (fun y hy => (hcal y hy).1) hx
      (hE_gram x hx).1 (hE_gram x hx).2 (hcal x hx).2.1 (hcal x hx).2.2.1 (hcal x hx).2.2.2
      hE2_gram hm2_hol hm2_img hm2_emb0 hu2_mark hk2_cal hroot2
  refine ⟨?_, ?_⟩
  · intro ι U O φ ℓ lam aK τ β κ g₁ g₂ hUnl hg₁ hg₂
    obtain ⟨g_can, hg0, hsym, hdet, huniq⟩ := hcanon hUnl
    have h1 := huniq g₁ hg₁
    have h2 := huniq g₂ hg₂
    have h12 : g₁ =ᶠ[𝓝 (0 : MPt)] g₂ := h1.trans h2.symm
    refine ⟨h12, h1.self_of_nhds.trans hg0, ?_, ?_, su_markScalarCurvature_congr h12⟩
    · filter_upwards [h1, hsym] with x hx hs; rw [hx]; exact hs
    · filter_upwards [h1, hdet] with x hx hd; rw [hx]; exact hd
  · intro ι U O φ ℓ lam aK τ β κ Λ₁ Λ₂ hUnl ⟨g₁, hg₁, hΛ₁⟩ ⟨g₂, hg₂, hΛ₂⟩
    obtain ⟨_, _, _, _, huniq⟩ := hcanon hUnl
    have h12 : g₁ =ᶠ[𝓝 (0 : MPt)] g₂ := (huniq g₁ hg₁).trans (huniq g₂ hg₂).symm
    rw [hΛ₁, hΛ₂, su_markScalarCurvature_congr h12]

end ProjectiveTwistorEinsteinGerms.Cards
