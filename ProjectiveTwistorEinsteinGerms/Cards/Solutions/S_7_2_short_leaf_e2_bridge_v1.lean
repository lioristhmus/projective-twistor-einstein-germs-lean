module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_short_leaf_e2_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proof of `T_7_2_short_leaf_e2_bridge` (W1 `IsShortLeafQuotient` → W3a `IsE2ShortLeafData`)

Modular proof structured into clean private lemmas:
1. `slb_dtheta_alphaFieldNorm`: exterior derivative identity
   `dϑ(E_A, W) = 2 α_a(E_A) ϑ(W)` on a self-dual background;
2. `slb_build_e2_data`: shrinking `(U_q, O_q)` to `U' a = {z ∈ U_q a | ‖toLp 2 (alphaSection a z).1‖ < r / 2}`
   and selecting `0 < ε < r / 2` via compactness + MVT to obtain `IsE2ShortLeafData`;
3. `slb_tFactor_ode` & `slb_tFactor_eq_parallel1`: differentiating `tFactor^2 * ϑ(Γ_q)(∂_{z_2} Γ_q) = ±1`
   along `lam₀` and integrating against `e1ParallelFactor6` to obtain `tFactor = e1ParallelFactor1`;
4. `slb_cocycle_and_class_transfer`: `lam_q = e1TwoChartBundleTrans`, holomorphy/cocycle/representation
   of `e1TwoChartCocycle`, and `OrdinaryClassEquiv` transfer;
5. `slb_phys_scale_transfer` & `slb_restrict_ordinary_object`: restriction of `IsOrdinaryObject Λ`
   and `IsOrdinaryPhysicalScale` to `(U', O', e1QuotientSkyLine H_q)` and `OrdinaryComparable` from
   `OrdinaryClassEquiv`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Basic norm, atlas, and `sl(2, ℂ)` differential form helpers -/

private theorem slb_bool_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem slb_norm_le_l2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem slb_l2_le_two_norm (x : Point) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : Index, ‖x i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Index, ‖x‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)
    _ = Real.sqrt ((2 * ‖x‖) ^ 2) := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : Fintype.card Index = 4 := by decide
          rw [hc]; push_cast; ring
    _ = 2 * ‖x‖ := Real.sqrt_sq (by positivity)

private theorem slb_alphaFree_norm_le (a : Bool) (x : Point) :
    ‖alphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  cases a <;> dsimp only [alphaFree, alphaU, alphaV] <;> exact norm_le_pi_norm x _

private theorem slb_alphaSection_cont (a : Bool) : Continuous (alphaSection a) := by
  have hproj : ∀ k : Fin 3, Continuous (fun w : Fin 3 → ℂ => w k) := fun k => continuous_apply k
  cases a
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1
    · exact continuous_const
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact continuous_const
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1

private theorem slb_alphaSection_zero_fst (a : Bool) (ζ : ℂ) :
    (alphaSection a ![0, 0, ζ]).1 = 0 := by
  cases a <;> ext ⟨i₁, i₂⟩ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [alphaSection, alphaMkPoint]

private theorem slb_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem slb_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem slb_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨h2.1, by rw [← h2.2, hpq.2, hqr.2]⟩

private theorem slb_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := slb_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem slb_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hsame : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  exact slb_atlasSame_inChart hA hsame hj

private theorem slb_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {f : E → ι × (Fin n → ℂ)} {x : E} {i j : ι}
    (hA : IsHoloAtlas n U O φ) (hf : IsAtlasHolAt O φ f x j) (hi : AtlasInChart O (f x) i) :
    IsAtlasHolAt O φ f x i := by
  have hxj : AtlasInChart O (f x) j := hf.1.self_of_nhds
  have hji : atlasCoord φ (f x) j ∈ O j i := (slb_atlasInChart_transition hA hxj hi).1
  have hmem : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) j ∈ O j i :=
    hf.2.continuousAt.eventually ((hA.2.1 j i).1.mem_nhds hji)
  have hni : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) i ∧
      atlasCoord φ (f y) i = φ j i (atlasCoord φ (f y) j) := by
    filter_upwards [hf.1, hmem] with y hyj hyji
    have htr := hA.2.2.2.2.2.2.1 (f y).1 j i (f y).2 hyj hyji
    exact ⟨htr.1, by dsimp only [atlasCoord]; exact htr.2.symm⟩
  refine ⟨hni.mono fun _ h => h.1, ?_⟩
  have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f x) j) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hji)
  exact (hφ_diff.comp x hf.2).congr_of_eventuallyEq (hni.mono fun _ h => h.2)

private theorem slb_diffAt_pow6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => f y ^ 6) x := by
  have h2 := hf.mul hf
  have h4 := h2.mul h2
  have h6 := h4.mul h2
  refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  change f y ^ 6 = (f y * f y * (f y * f y)) * (f y * f y)
  ring

private theorem slb_hasFDerivAt_pow6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun y => f y ^ 6) ((6 * f x ^ 5) • fderiv ℂ f x) x := by
  have h1 := ((hasDerivAt_pow 6 (f x)).hasFDerivAt).comp x hf.hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℂ ((6 : ℕ) * f x ^ (6 - 1)) ∘SL fderiv ℂ f x =
      (6 * f x ^ 5) • fderiv ℂ f x :=
    ContinuousLinearMap.ext fun v => by
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  exact heq ▸ h1

private theorem slb_hasFDerivAt_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (hne : f x ≠ 0) :
    HasFDerivAt (fun y => (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℂ f x) x := by
  have h1 := (hasDerivAt_inv hne).hasFDerivAt.comp x hf.hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℂ (-(f x ^ 2)⁻¹) ∘SL fderiv ℂ f x =
      (-(f x ^ 2)⁻¹) • fderiv ℂ f x :=
    ContinuousLinearMap.ext fun v => by
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  exact heq ▸ h1

private theorem slb_diff_fst_slice {F : (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ} {mu : Fin 2 → ℂ} {z : Fin 3 → ℂ}
    (hF : AnalyticAt ℂ F (mu, z)) :
    DifferentiableAt ℂ (fun x => F (x, z)) mu :=
  hF.differentiableAt.comp mu (differentiableAt_id.prodMk (differentiableAt_const z))

private theorem slb_ode_ratio_eq_one {r : ℝ} (hr : 0 < r)
    {F G G6 : (Fin 2 → ℂ) → ℂ} {α : SpinIndex → (Fin 2 → ℂ) → ℂ}
    (hF_diff : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, DifferentiableAt ℂ F mu)
    (hG_diff : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, DifferentiableAt ℂ G mu)
    (hG6_diff : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, DifferentiableAt ℂ G6 mu)
    (hG6_eq : ∀ mu, G6 mu = G mu ^ 6)
    (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hG_ne : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, G mu ≠ 0)
    (hG6_ne : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, G6 mu ≠ 0)
    (hF_ode : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, ∀ A : SpinIndex,
      fderiv ℂ F mu (Pi.single A 1) + α A mu * F mu = 0)
    (hG6_ode : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, ∀ A : SpinIndex,
      fderiv ℂ G6 mu (Pi.single A 1) + 6 * α A mu * G6 mu = 0) :
    ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, F mu = G mu := by
  let q : (Fin 2 → ℂ) → ℂ := fun mu => F mu ^ 6 * (G6 mu)⁻¹
  have hq_fd0 : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, DifferentiableAt ℂ q mu ∧ fderiv ℂ q mu = 0 := by
    intro mu hmu
    have hF6_fd := slb_hasFDerivAt_pow6 (hF_diff mu hmu)
    have hG6_inv_fd := slb_hasFDerivAt_inv (hG6_diff mu hmu) (hG6_ne mu hmu)
    have hq_fd : HasFDerivAt q
        (F mu ^ 6 • ((-(G6 mu ^ 2)⁻¹) • fderiv ℂ G6 mu) +
          (G6 mu)⁻¹ • ((6 * F mu ^ 5) • fderiv ℂ F mu)) mu := hF6_fd.mul hG6_inv_fd
    refine ⟨hq_fd.differentiableAt, ?_⟩
    ext v
    have hv_split : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext A; fin_cases A <;> simp
    rw [hv_split, map_add, map_smul, map_smul]
    have hdir : ∀ A : SpinIndex, fderiv ℂ q mu (Pi.single A 1) = 0 := by
      intro A
      rw [hq_fd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hdF : fderiv ℂ F mu (Pi.single A 1) = -(α A mu * F mu) :=
        eq_neg_of_add_eq_zero_left (hF_ode mu hmu A)
      have hdG : fderiv ℂ G6 mu (Pi.single A 1) = -(6 * α A mu * G6 mu) :=
        eq_neg_of_add_eq_zero_left (hG6_ode mu hmu A)
      rw [hdF, hdG]
      have hne := hG6_ne mu hmu
      field_simp [hne]
      ring
    rw [hdir 0, hdir 1, smul_zero, smul_zero, add_zero, zero_apply]
  have hq_const : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, q mu = 1 := by
    intro mu hmu
    have hq_eq : q mu = q 0 :=
      (convex_ball (0 : Fin 2 → ℂ) r).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hq_fd0 x hx).1.differentiableWithinAt)
        (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx, (hq_fd0 x hx).2])
        hmu (mem_ball_self hr)
    rw [hq_eq]
    dsimp only [q]
    rw [hG6_eq, hF0, hG0]; norm_num
  let w : (Fin 2 → ℂ) → ℂ := fun mu => F mu * (G mu)⁻¹
  have hw_pow6 : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, w mu ^ 6 = 1 := by
    intro mu hmu
    have h1 := hq_const mu hmu
    dsimp only [w, q] at h1 ⊢
    rw [hG6_eq] at h1
    rw [mul_pow, inv_pow]; exact h1
  have hw_fd0 : ∀ mu ∈ ball (0 : Fin 2 → ℂ) r, DifferentiableAt ℂ w mu ∧ fderiv ℂ w mu = 0 := by
    intro mu hmu
    have hw_diff : DifferentiableAt ℂ w mu := (hF_diff mu hmu).mul ((hG_diff mu hmu).inv (hG_ne mu hmu))
    refine ⟨hw_diff, ?_⟩
    have hw6_fd := slb_hasFDerivAt_pow6 hw_diff
    have hw6_ev : (fun x => w x ^ 6) =ᶠ[𝓝 mu] fun _ => (1 : ℂ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmu) hw_pow6
    have hfd0 : (6 * w mu ^ 5) • fderiv ℂ w mu = 0 := by
      rw [← hw6_fd.fderiv, hw6_ev.fderiv_eq, fderiv_const_apply]
    have hw_ne : w mu ≠ 0 := by
      intro h0; have h1 := hw_pow6 mu hmu; rw [h0] at h1; norm_num at h1
    exact (smul_eq_zero.mp hfd0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5 hw_ne))
  intro mu hmu
  have hw_eq : w mu = w 0 :=
    (convex_ball (0 : Fin 2 → ℂ) r).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hw_fd0 x hx).1.differentiableWithinAt)
      (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx, (hw_fd0 x hx).2])
      hmu (mem_ball_self hr)
  have hw0 : w 0 = 1 := by dsimp only [w]; rw [hF0, hG0]; norm_num
  rw [hw0] at hw_eq
  exact eq_of_mul_inv_eq_one hw_eq

private theorem slb_e1AlphaRelConn_eq (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    e1AlphaRelConn h E a A p = alphaRelConn h E a A p := by
  have h1 : ∀ m, e1FrameConnMatrix h E p.1 m = frameConnMatrix h E p.1 m := fun _ => rfl
  have h2 : ∀ m, e1PrimedSpinConn h E p.1 m = primedSpinConn h E p.1 m := fun m => by
    unfold e1PrimedSpinConn primedSpinConn; rw [h1 m]
  have h3 : ∀ v, e1PrimedSpinConnDir h E p.1 v = primedSpinConnDir h E p.1 v := fun v => by
    unfold e1PrimedSpinConnDir primedSpinConnDir; simp_rw [h2]
  have h4 : ∀ C, e1AlphaSpaceVec E a C p = alphaSpaceVec E a C p := fun _ => rfl
  have h5 : e1AlphaFreeMinor E a p = alphaFreeMinor E a p := by
    ext B C; dsimp only [e1AlphaFreeMinor, alphaFreeMinor]; rw [h4 C]; rfl
  have h6 : ∀ C, e1AlphaField h E a C p = alphaField h E a C p := fun C => by
    unfold e1AlphaField alphaField e1AlphaHorizLift alphaHorizLift
    rw [h4 C, h3]; rfl
  have h7 : e1AlphaFieldNorm h E a A p = alphaFieldNorm h E a A p := by
    unfold e1AlphaFieldNorm alphaFieldNorm
    rw [h5]; simp_rw [h6]
  unfold e1AlphaRelConn alphaRelConn
  rw [h7, h3]; rfl

private def slb_spinQuadDeriv (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  if a then (B 1 1 - B 0 0) + 2 * B 0 1 * ζ
  else (B 1 1 - B 0 0) - 2 * B 1 0 * ζ

private theorem slb_alphaSpinQuad_formula (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  have h01 : (0 : SpinIndex) ≠ 1 := by decide
  have h10 : (1 : SpinIndex) ≠ 0 := by decide
  cases a <;>
    simp only [alphaSpinQuad, alphaPiLow, alphaPiUp, Fin.sum_univ_two, epsilonUpper, epsilonLower,
      Bool.false_eq_true, ↓reduceIte, Fin.isValue, h01, h10] <;>
    ring

private theorem slb_alphaSpinQuad_hasDerivAt (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    HasDerivAt (fun ζ' => alphaSpinQuad B a ζ') (slb_spinQuadDeriv B a ζ) ζ := by
  have heq : (fun ζ' => alphaSpinQuad B a ζ') =
      fun ζ' => if a then -B 1 0 + (B 1 1 - B 0 0) * ζ' + B 0 1 * ζ' ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ' - B 1 0 * ζ' ^ 2 :=
    funext fun ζ' => slb_alphaSpinQuad_formula B a ζ'
  rw [heq]
  cases a <;> dsimp only [slb_spinQuadDeriv]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := ((hasDerivAt_const ζ (B 0 1)).add
      ((hasDerivAt_id ζ).const_mul (B 1 1 - B 0 0))).sub
      ((hasDerivAt_pow 2 ζ).const_mul (B 1 0))
    convert h1 using 1
    · funext ζ'; simp
    · norm_num; ring
  · simp only [↓reduceIte]
    have h1 := ((hasDerivAt_const ζ (-B 1 0)).add
      ((hasDerivAt_id ζ).const_mul (B 1 1 - B 0 0))).add
      ((hasDerivAt_pow 2 ζ).const_mul (B 0 1))
    convert h1 using 1
    · funext ζ'; simp
    · norm_num; ring

private theorem slb_sl2_dtheta_alg (M N : Matrix SpinIndex SpinIndex ℂ)
    (hM : SpinConnectionAlgebra.TraceFree M) (hN : SpinConnectionAlgebra.TraceFree N)
    (a : Bool) (ζ w_ζ : ℂ) :
    -alphaSpinQuad (M * N - N * M) a ζ +
      ((if a then (-1 : ℂ) else 1) * alphaSpinQuad M a ζ) * slb_spinQuadDeriv N a ζ -
      w_ζ * slb_spinQuadDeriv M a ζ =
    2 * alphaLineAlpha M a ζ * ((if a then w_ζ else -w_ζ) + alphaSpinQuad N a ζ) := by
  have hMt : M 0 0 + M 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hM
  have hNt : N 0 0 + N 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hN
  have hM00 : M 0 0 = -M 1 1 := eq_neg_of_add_eq_zero_left hMt
  have hN00 : N 0 0 = -N 1 1 := eq_neg_of_add_eq_zero_left hNt
  rw [slb_alphaSpinQuad_formula (M * N - N * M) a ζ, slb_alphaSpinQuad_formula M a ζ,
    slb_alphaSpinQuad_formula N a ζ]
  cases a <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, slb_spinQuadDeriv,
      alphaLineAlpha, Bool.false_eq_true, ↓reduceIte, hM00, hN00] <;>
    ring

private theorem slb_spinQuad_add (B₁ B₂ : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ + B₂) a ζ = alphaSpinQuad B₁ a ζ + alphaSpinQuad B₂ a ζ := by
  simp only [alphaSpinQuad, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem slb_spinQuad_smul (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • B) a ζ = c * alphaSpinQuad B a ζ := by
  simp only [alphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem slb_spinQuad_sum {ι : Type} (s : Finset ι)
    (B : ι → Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (∑ i ∈ s, B i) a ζ = ∑ i ∈ s, alphaSpinQuad (B i) a ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alphaSpinQuad]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, slb_spinQuad_add, ih]

private theorem slb_spinQuadDeriv_add (B₁ B₂ : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    slb_spinQuadDeriv (B₁ + B₂) a ζ = slb_spinQuadDeriv B₁ a ζ + slb_spinQuadDeriv B₂ a ζ := by
  cases a <;> simp only [slb_spinQuadDeriv, Matrix.add_apply, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem slb_spinQuadDeriv_smul (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    slb_spinQuadDeriv (c • B) a ζ = c * slb_spinQuadDeriv B a ζ := by
  cases a <;> simp only [slb_spinQuadDeriv, Matrix.smul_apply, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem slb_spinQuadDeriv_sum {ι : Type} (s : Finset ι)
    (B : ι → Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    slb_spinQuadDeriv (∑ i ∈ s, B i) a ζ = ∑ i ∈ s, slb_spinQuadDeriv (B i) a ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => cases a <;> simp [slb_spinQuadDeriv]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, slb_spinQuadDeriv_add, ih]

private theorem slb_primedSpinConnDir_traceFree {h : MetricField}
    {E : Point → Matrix Index Index ℂ} {x : Point}
    (hSkew : ∀ m : Index, SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m)) (v : Point) :
    SpinConnectionAlgebra.TraceFree (primedSpinConnDir h E x v) := by
  unfold SpinConnectionAlgebra.TraceFree primedSpinConnDir
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.mul_sum]
  have ht := SpinConnectionAlgebra.trace_beta (frameConnMatrix h E x m) (hSkew m)
  dsimp only [SpinConnectionAlgebra.TraceFree] at ht
  change v m * (∑ a, primedSpinConn h E x m a a) = 0
  rw [primedSpinConn, ht, mul_zero]

private theorem slb_alphaThetaForm_eq_sum (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p W : Point × ℂ) :
    alphaThetaForm h E a p W =
      (if a then W.2 else -W.2) +
        ∑ m : Index, W.1 m * alphaSpinQuad (primedSpinConn h E p.1 m) a p.2 := by
  unfold alphaThetaForm primedSpinConnDir
  rw [slb_spinQuad_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => slb_spinQuad_smul _ _ _ _

private theorem slb_alphaSpinQuad_primed_diffAt {h : MetricField} {E : Point → Matrix Index Index ℂ}
    (a : Bool) (m : Index) (p : Point × ℂ)
    (hConn_an : ∀ m' i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m' i j) p.1) :
    DifferentiableAt ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p := by
  unfold alphaSpinQuad
  refine DifferentiableAt.fun_sum fun A' _ => DifferentiableAt.fun_sum fun B' _ => ?_
  have h1 : DifferentiableAt ℂ (fun q : Point × ℂ => alphaPiLow a q.2 A') p := by
    cases a <;> fin_cases A' <;> simp only [alphaPiLow, Bool.false_eq_true, ↓reduceIte, Fin.isValue]
    all_goals first | exact differentiableAt_const _ | exact differentiableAt_snd
  have h2 : DifferentiableAt ℂ (fun q : Point × ℂ => primedSpinConn h E q.1 m A' B') p := by
    have hB : DifferentiableAt ℂ (fun y => primedSpinConn h E y m A' B') p.1 := by
      change DifferentiableAt ℂ
        (fun y => (1 / 2 : ℂ) * ∑ k : SpinIndex, frameConnMatrix h E y m (k, A') (k, B')) p.1
      exact (differentiableAt_const _).mul
        (DifferentiableAt.fun_sum fun k _ => (hConn_an m (k, A') (k, B')).differentiableAt)
    exact hB.comp p differentiableAt_fst
  have h3 : DifferentiableAt ℂ (fun q : Point × ℂ => alphaPiUp a q.2 B') p := by
    unfold alphaPiUp
    refine DifferentiableAt.fun_sum fun C' _ => (differentiableAt_const _).mul ?_
    cases a <;> fin_cases C' <;> simp only [alphaPiLow, Bool.false_eq_true, ↓reduceIte, Fin.isValue]
    all_goals first | exact differentiableAt_const _ | exact differentiableAt_snd
  exact (h1.mul h2).mul h3

private theorem slb_dtheta_eval {h : MetricField} {E : Point → Matrix Index Index ℂ}
    (a : Bool) (p W U : Point × ℂ)
    (hConn_an : ∀ m i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) p.1) :
    fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q W) p U =
      (∑ m : Index, W.1 m * ∑ n : Index, U.1 n *
        alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2) +
      U.2 * slb_spinQuadDeriv (primedSpinConnDir h E p.1 W.1) a p.2 := by
  have hB_diff : ∀ m r c, DifferentiableAt ℂ (fun y => primedSpinConn h E y m r c) p.1 := by
    intro m r c
    change DifferentiableAt ℂ
      (fun y => (1 / 2 : ℂ) * ∑ k : SpinIndex, frameConnMatrix h E y m (k, r) (k, c)) p.1
    exact (differentiableAt_const _).mul
      (DifferentiableAt.fun_sum fun k _ => (hConn_an m (k, r) (k, c)).differentiableAt)
  have hfderiv_coord : ∀ m r c,
      fderiv ℂ (fun y => primedSpinConn h E y m r c) p.1 U.1 =
        ∑ n : Index, U.1 n * coordPartial n (fun y => primedSpinConn h E y m r c) p.1 := by
    intro m r c
    have hU : U.1 = ∑ n : Index, U.1 n • Pi.single n (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hU]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_eq_mul, ActualSpinTaylor.coordPartial_eq_fderiv _ p.1 (hB_diff m r c) n]
  have hterm_diff : ∀ m : Index,
      HasFDerivAt (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2)
        (fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p) p ∧
      fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p U =
        (∑ n : Index, U.1 n *
          alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2) +
        U.2 * slb_spinQuadDeriv (primedSpinConn h E p.1 m) a p.2 := by
    intro m
    have hdiff_q := slb_alphaSpinQuad_primed_diffAt a m p hConn_an
    refine ⟨hdiff_q.hasFDerivAt, ?_⟩
    have hU_split : U = (U.1, 0) + (0, U.2) := by ext <;> simp
    conv_lhs => rw [hU_split, map_add]
    have hsp : fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p (U.1, 0) =
        ∑ n : Index, U.1 n *
          alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2 := by
      have hcomp := hdiff_q.hasFDerivAt.comp p.1
        ((hasFDerivAt_id (𝕜 := ℂ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
      have h1 := congrArg (fun L : Point →L[ℂ] ℂ => L U.1) hcomp.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h1
      rw [← h1]
      have hsum_fd : HasFDerivAt (fun y : Point => alphaSpinQuad (primedSpinConn h E y m) a p.2)
          (∑ A' : SpinIndex, ∑ B' : SpinIndex,
            (alphaPiLow a p.2 A' * alphaPiUp a p.2 B') •
              fderiv ℂ (fun y => primedSpinConn h E y m A' B') p.1) p.1 := by
        have hfun : (fun y : Point => alphaSpinQuad (primedSpinConn h E y m) a p.2) =
            fun y => ∑ A' : SpinIndex, ∑ B' : SpinIndex,
              (alphaPiLow a p.2 A' * alphaPiUp a p.2 B') * primedSpinConn h E y m A' B' := by
          funext y; unfold alphaSpinQuad
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hfun]
        exact HasFDerivAt.fun_sum fun A' _ => HasFDerivAt.fun_sum fun B' _ =>
          (hB_diff m A' B').hasFDerivAt.const_mul _
      change fderiv ℂ (fun y : Point => alphaSpinQuad (primedSpinConn h E y m) a p.2) p.1 U.1 = _
      rw [hsum_fd.fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul, hfderiv_coord]
      calc
        ∑ A' : SpinIndex, ∑ B' : SpinIndex,
            alphaPiLow a p.2 A' * alphaPiUp a p.2 B' *
              ∑ n : Index, U.1 n * coordPartial n (fun y => primedSpinConn h E y m A' B') p.1
            = ∑ A' : SpinIndex, ∑ B' : SpinIndex, ∑ n : Index,
                U.1 n * (alphaPiLow a p.2 A' *
                  coordPartial n (fun y => primedSpinConn h E y m A' B') p.1 * alphaPiUp a p.2 B') := by
              refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun B' _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ n : Index, U.1 n *
              alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2 := by
              unfold alphaSpinQuad
              simp_rw [Finset.mul_sum, Matrix.of_apply]
              conv_lhs =>
                arg 2; ext A'
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
    have hfib : fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p (0, U.2) =
        U.2 * slb_spinQuadDeriv (primedSpinConn h E p.1 m) a p.2 := by
      have hcomp := hdiff_q.hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p.2))
      have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ => L U.2) hcomp.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h1
      rw [← h1]
      change fderiv ℂ (fun ζ' : ℂ => alphaSpinQuad (primedSpinConn h E p.1 m) a ζ') p.2 U.2 = _
      rw [(slb_alphaSpinQuad_hasDerivAt (primedSpinConn h E p.1 m) a p.2).hasFDerivAt.fderiv]
      simp [smul_eq_mul]
    rw [hsp, hfib]
  have hfun_eq : (fun q : Point × ℂ => alphaThetaForm h E a q W) =
      fun q => (if a then W.2 else -W.2) +
        ∑ m : Index, W.1 m * alphaSpinQuad (primedSpinConn h E q.1 m) a q.2 :=
    funext fun q => slb_alphaThetaForm_eq_sum h E a q W
  rw [hfun_eq]
  have htot : HasFDerivAt
      (fun q : Point × ℂ => (if a then W.2 else -W.2) +
        ∑ m : Index, W.1 m * alphaSpinQuad (primedSpinConn h E q.1 m) a q.2)
      (∑ m : Index, W.1 m •
        fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p) p := by
    have hsum : HasFDerivAt
        (fun q : Point × ℂ => ∑ m : Index, W.1 m * alphaSpinQuad (primedSpinConn h E q.1 m) a q.2)
        (∑ m : Index, W.1 m •
          fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2) p) p :=
      HasFDerivAt.fun_sum fun m _ => (hterm_diff m).1.const_mul (W.1 m)
    exact hsum.const_add (if a then W.2 else -W.2)
  rw [htot.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, (hterm_diff _).2, mul_add, Finset.sum_add_distrib]
  congr 1
  unfold primedSpinConnDir
  rw [slb_spinQuadDeriv_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [slb_spinQuadDeriv_smul]; ring

private theorem slb_dtheta_alphaField {h : MetricField} {E : Point → Matrix Index Index ℂ}
    (a : Bool) (C : SpinIndex) (p W : Point × ℂ)
    (hConn_an : ∀ m i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) p.1)
    (hSkew : ∀ m : Index, SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E p.1 m))
    (hCurv : alphaSpinQuad (primedCurvature h E p.1 (alphaSpaceVec E a C p) W.1) a p.2 = 0) :
    fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q W) p (alphaField h E a C p) -
      fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q (alphaField h E a C p)) p W =
    2 * alphaLineAlpha (primedSpinConnDir h E p.1 (alphaSpaceVec E a C p)) a p.2 *
      alphaThetaForm h E a p W := by
  let U := alphaField h E a C p
  have hU1 : U.1 = alphaSpaceVec E a C p := rfl
  have hU2 : U.2 = (if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 U.1) a p.2 := rfl
  rw [slb_dtheta_eval a p W U hConn_an, slb_dtheta_eval a p U W hConn_an]
  let M := primedSpinConnDir h E p.1 U.1
  let N := primedSpinConnDir h E p.1 W.1
  have hCurv_exp :
      (∑ m : Index, W.1 m * ∑ n : Index, U.1 n *
        alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2) -
      (∑ m : Index, U.1 m * ∑ n : Index, W.1 n *
        alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2) =
      alphaSpinQuad (primedCurvature h E p.1 U.1 W.1) a p.2 - alphaSpinQuad (M * N - N * M) a p.2 := by
    have hcurv_eq : alphaSpinQuad (primedCurvature h E p.1 U.1 W.1) a p.2 =
        (∑ m : Index, ∑ n : Index, U.1 m * W.1 n *
          alphaSpinQuad (Matrix.of fun r c =>
            coordPartial m (fun y => primedSpinConn h E y n r c) p.1 -
            coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2) +
        alphaSpinQuad (M * N - N * M) a p.2 := by
      have hMN : M * N - N * M =
          ∑ m : Index, ∑ n : Index, (U.1 m * W.1 n) •
            (primedSpinConn h E p.1 m * primedSpinConn h E p.1 n -
             primedSpinConn h E p.1 n * primedSpinConn h E p.1 m) := by
        ext r c
        have h1 : (M * N) r c =
            ∑ m : Index, ∑ n : Index, U.1 m * W.1 n *
              (primedSpinConn h E p.1 m * primedSpinConn h E p.1 n) r c := by
          simp only [M, N, primedSpinConnDir, Matrix.mul_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          simp_rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
        have h2 : (N * M) r c =
            ∑ m : Index, ∑ n : Index, U.1 m * W.1 n *
              (primedSpinConn h E p.1 n * primedSpinConn h E p.1 m) r c := by
          simp only [M, N, primedSpinConnDir, Matrix.mul_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          simp_rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext n
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
            Finset.sum_congr rfl fun k _ => by ring
        simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          h1, h2, mul_sub, Finset.sum_sub_distrib]
      have hdecomp : primedCurvature h E p.1 U.1 W.1 =
          (∑ m : Index, ∑ n : Index, (U.1 m * W.1 n) •
            Matrix.of fun r c =>
              coordPartial m (fun y => primedSpinConn h E y n r c) p.1 -
              coordPartial n (fun y => primedSpinConn h E y m r c) p.1) +
          (M * N - N * M) := by
        rw [hMN]
        unfold primedCurvature primedCurvCoord
        simp_rw [smul_add, Finset.sum_add_distrib]
      rw [hdecomp, slb_spinQuad_add]
      congr 1
      rw [slb_spinQuad_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [slb_spinQuad_sum]
      exact Finset.sum_congr rfl fun n _ => slb_spinQuad_smul _ _ _ _
    rw [hcurv_eq, add_sub_cancel_right]
    have hsplit : ∀ m n : Index,
        alphaSpinQuad (Matrix.of fun r c =>
          coordPartial m (fun y => primedSpinConn h E y n r c) p.1 -
          coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2 =
        alphaSpinQuad (Matrix.of fun r c => coordPartial m (fun y => primedSpinConn h E y n r c) p.1) a p.2 -
        alphaSpinQuad (Matrix.of fun r c => coordPartial n (fun y => primedSpinConn h E y m r c) p.1) a p.2 := by
      intro m n
      unfold alphaSpinQuad
      simp only [Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
  have halg := slb_sl2_dtheta_alg M N (slb_primedSpinConnDir_traceFree hSkew U.1)
    (slb_primedSpinConnDir_traceFree hSkew W.1) a p.2 W.2
  rw [← hU1] at hCurv
  rw [hCurv, zero_sub] at hCurv_exp
  change _ = 2 * alphaLineAlpha M a p.2 * ((if a then W.2 else -W.2) + alphaSpinQuad N a p.2)
  rw [← halg, ← hU2]
  linear_combination hCurv_exp

private theorem slb_dtheta_alphaFieldNorm {h : MetricField} {E : Point → Matrix Index Index ℂ}
    (a : Bool) (A : SpinIndex) (p W : Point × ℂ)
    (hConn_an : ∀ m i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) p.1)
    (hSkew : ∀ m : Index, SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E p.1 m))
    (hCurv : ∀ C : SpinIndex,
      alphaSpinQuad (primedCurvature h E p.1 (alphaSpaceVec E a C p) W.1) a p.2 = 0) :
    fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q W) p (alphaFieldNorm h E a A p) -
      fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q (alphaFieldNorm h E a A p)) p W =
    2 * alphaRelConn h E a A p * alphaThetaForm h E a p W := by
  let c : SpinIndex → ℂ := fun C => (alphaFreeMinor E a p)⁻¹ C A
  have hE_eq : alphaFieldNorm h E a A p = ∑ C : SpinIndex, c C • alphaField h E a C p := rfl
  have h1 : fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q W) p (alphaFieldNorm h E a A p) =
      ∑ C : SpinIndex, c C *
        fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q W) p (alphaField h E a C p) := by
    rw [hE_eq, map_sum]
    exact Finset.sum_congr rfl fun C _ => by rw [map_smul, smul_eq_mul]
  have h2 : fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q (alphaFieldNorm h E a A p)) p W =
      ∑ C : SpinIndex, c C *
        fderiv ℂ (fun q : Point × ℂ => alphaThetaForm h E a q (alphaField h E a C p)) p W := by
    rw [slb_dtheta_eval a p (alphaFieldNorm h E a A p) W hConn_an]
    simp_rw [slb_dtheta_eval a p (alphaField h E a _ p) W hConn_an, mul_add, Finset.sum_add_distrib]
    congr 1
    · have hE1 : (alphaFieldNorm h E a A p).1 = ∑ C : SpinIndex, c C • (alphaField h E a C p).1 := by
        rw [hE_eq, Prod.fst_sum]; rfl
      rw [hE1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · have hE1 : (alphaFieldNorm h E a A p).1 = ∑ C : SpinIndex, c C • (alphaField h E a C p).1 := by
        rw [hE_eq, Prod.fst_sum]; rfl
      have hdir : primedSpinConnDir h E p.1 (alphaFieldNorm h E a A p).1 =
          ∑ C : SpinIndex, c C • primedSpinConnDir h E p.1 (alphaField h E a C p).1 := by
        rw [hE1]; ext r s
        simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hdir, slb_spinQuadDeriv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [slb_spinQuadDeriv_smul]; ring
  have hrel : alphaRelConn h E a A p =
      ∑ C : SpinIndex, c C * alphaLineAlpha (primedSpinConnDir h E p.1 (alphaSpaceVec E a C p)) a p.2 := by
    have hE1 : (alphaFieldNorm h E a A p).1 = ∑ C : SpinIndex, c C • alphaSpaceVec E a C p := by
      rw [hE_eq, Prod.fst_sum]; rfl
    have hdir : primedSpinConnDir h E p.1 (alphaFieldNorm h E a A p).1 =
        ∑ C : SpinIndex, c C • primedSpinConnDir h E p.1 (alphaSpaceVec E a C p) := by
      rw [hE1]; ext r s
      simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    unfold alphaRelConn
    rw [hdir]
    cases a <;>
      simp only [alphaLineAlpha, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Bool.false_eq_true, ↓reduceIte, Finset.sum_mul] <;>
      rw [← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun C _ => by ring
  rw [h1, h2, hrel, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← mul_sub, slb_dtheta_alphaField a C p W hConn_an hSkew (hCurv C)]
  ring

private theorem slb_alphaThetaForm_comp_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {h : MetricField} {E : Point → Matrix Index Index ℂ} (a : Bool)
    {p_fn W_fn : F → Point × ℂ} {x₀ : F}
    (hp_diff : DifferentiableAt ℂ p_fn x₀) (hW_diff : DifferentiableAt ℂ W_fn x₀)
    (hConn_an : ∀ m i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) (p_fn x₀).1) :
    DifferentiableAt ℂ (fun x => alphaThetaForm h E a (p_fn x) (W_fn x)) x₀ ∧
    ∀ v : F, fderiv ℂ (fun x => alphaThetaForm h E a (p_fn x) (W_fn x)) x₀ v =
      fderiv ℂ (fun q => alphaThetaForm h E a q (W_fn x₀)) (p_fn x₀) (fderiv ℂ p_fn x₀ v) +
        alphaThetaForm h E a (p_fn x₀) (fderiv ℂ W_fn x₀ v) := by
  let f_m : Index → Point × ℂ → ℂ := fun m q => alphaSpinQuad (primedSpinConn h E q.1 m) a q.2
  have hf_diff : ∀ m, DifferentiableAt ℂ (f_m m) (p_fn x₀) :=
    fun m => slb_alphaSpinQuad_primed_diffAt a m (p_fn x₀) hConn_an
  have hW1_fd : ∀ m, HasFDerivAt (fun x => (W_fn x).1 m)
      (((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp
        (fderiv ℂ W_fn x₀)) x₀ := fun m =>
    ((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp
      x₀ hW_diff.hasFDerivAt
  have hW2_fd : HasFDerivAt (fun x => (W_fn x).2)
      ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W_fn x₀)) x₀ :=
    (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp x₀ hW_diff.hasFDerivAt
  have hsign_fd : HasFDerivAt (fun x => if a then (W_fn x).2 else -(W_fn x).2)
      ((if a then (1 : ℂ) else -1) •
        ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W_fn x₀))) x₀ := by
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hneg : -((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W_fn x₀)) =
          (-1 : ℂ) • ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W_fn x₀)) :=
        ContinuousLinearMap.ext fun v => by simp
      exact hneg ▸ hW2_fd.neg
    · simpa using hW2_fd
  have hterm_fd : ∀ m, HasFDerivAt (fun x => (W_fn x).1 m * f_m m (p_fn x))
      ((W_fn x₀).1 m • ((fderiv ℂ (f_m m) (p_fn x₀)).comp (fderiv ℂ p_fn x₀)) +
        f_m m (p_fn x₀) •
          (((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp
            (fderiv ℂ W_fn x₀))) x₀ := fun m =>
    (hW1_fd m).mul ((hf_diff m).hasFDerivAt.comp x₀ hp_diff.hasFDerivAt)
  have htot : HasFDerivAt (fun x => alphaThetaForm h E a (p_fn x) (W_fn x))
      (((if a then (1 : ℂ) else -1) •
          ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W_fn x₀))) +
        ∑ m : Index, ((W_fn x₀).1 m • ((fderiv ℂ (f_m m) (p_fn x₀)).comp (fderiv ℂ p_fn x₀)) +
          f_m m (p_fn x₀) •
            (((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp
              (fderiv ℂ W_fn x₀)))) x₀ := by
    have heq : (fun x => alphaThetaForm h E a (p_fn x) (W_fn x)) =
        fun x => (if a then (W_fn x).2 else -(W_fn x).2) +
          ∑ m : Index, (W_fn x).1 m * f_m m (p_fn x) :=
      funext fun x => slb_alphaThetaForm_eq_sum h E a (p_fn x) (W_fn x)
    rw [heq]
    exact hsign_fd.add (HasFDerivAt.fun_sum fun m _ => hterm_fd m)
  refine ⟨htot.differentiableAt, fun v => ?_⟩
  rw [htot.fderiv]
  have hfixed : HasFDerivAt (fun q => alphaThetaForm h E a q (W_fn x₀))
      (∑ m : Index, (W_fn x₀).1 m • fderiv ℂ (f_m m) (p_fn x₀)) (p_fn x₀) := by
    have heq : (fun q => alphaThetaForm h E a q (W_fn x₀)) =
        fun q => (if a then (W_fn x₀).2 else -(W_fn x₀).2) +
          ∑ m : Index, (W_fn x₀).1 m * f_m m q :=
      funext fun q => slb_alphaThetaForm_eq_sum h E a q (W_fn x₀)
    rw [heq]
    have hsum : HasFDerivAt (fun q => ∑ m : Index, (W_fn x₀).1 m * f_m m q)
        (∑ m : Index, (W_fn x₀).1 m • fderiv ℂ (f_m m) (p_fn x₀)) (p_fn x₀) :=
      HasFDerivAt.fun_sum fun m _ => (hf_diff m).hasFDerivAt.const_mul ((W_fn x₀).1 m)
    exact hsum.const_add (if a then (W_fn x₀).2 else -(W_fn x₀).2)
  rw [hfixed.fderiv, slb_alphaThetaForm_eq_sum]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  have hsgn : (if a then (1 : ℂ) else -1) * (fderiv ℂ W_fn x₀ v).2 =
      if a then (fderiv ℂ W_fn x₀ v).2 else -(fderiv ℂ W_fn x₀ v).2 := by
    cases a <;> simp
  rw [hsgn]
  have hcomm : ∑ m : Index, f_m m (p_fn x₀) * (fderiv ℂ W_fn x₀ v).1 m =
      ∑ m : Index, (fderiv ℂ W_fn x₀ v).1 m * f_m m (p_fn x₀) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  ring

private theorem slb_alphaThetaForm_alphaFieldNorm_zero (h : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0 := by
  have hlin : ∀ W₁ W₂, alphaThetaForm h E a p (W₁ + W₂) =
      alphaThetaForm h E a p W₁ + alphaThetaForm h E a p W₂ := by
    intro W₁ W₂
    simp only [slb_alphaThetaForm_eq_sum, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    cases a <;> simp <;> ring
  have hsmul : ∀ (c : ℂ) W, alphaThetaForm h E a p (c • W) = c * alphaThetaForm h E a p W := by
    intro c W
    simp only [slb_alphaThetaForm_eq_sum, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mul_assoc, mul_add, Finset.mul_sum]
    cases a <;> simp
  have hfield : ∀ C : SpinIndex, alphaThetaForm h E a p (alphaField h E a C p) = 0 := by
    intro C
    dsimp only [alphaField, alphaHorizLift, alphaThetaForm]
    cases a <;> simp
  unfold alphaFieldNorm
  rw [Fin.sum_univ_two, hlin, hsmul, hsmul, hfield 0, hfield 1]
  ring

/-! ### Section 2: Shrunk sub-atlas and `IsE2ShortLeafData` construction -/

private theorem slb_build_e2_data
    (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hFlat : HasFlatCommutingAlpha h E_q R₀)
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q) :
    let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
      {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
    let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
      {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
    ∃ ε : ℝ,
      (∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a) ∧
      IsHoloAtlas 3 U' O' φ_q ∧
      (∀ a ζ, AtlasSame O' φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) ∧
        AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ)) ∧
      IsAtlasNbhd U_q O_q φ_q U' {q | ∃ a ζ, q = ℓ_q 0 a ζ} ∧
      IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q := by
  have hr_pos : 0 < r := hSLQ.1
  have h2r_lt : 2 * r < R₀ := hSLQ.2.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨rH, hr_lt_rH, _, hHSpec⟩ := hSLQ.2.2.2.2.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  have hOvlSpec := hSLQ.2.2.2.2.2.2.2.2.1
  have hℓHit := hSLQ.2.2.2.2.2.2.2.2.2.2.1
  have hℓEmb := hSLQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hCentralH := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO_crit := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let r_e2 : ℝ := r / 2
  have hr_e2_eq : r_e2 = r / 2 := rfl
  have hr_e2_pos : 0 < r_e2 := half_pos hr_pos
  have h2r_e2_lt : 2 * r_e2 < R₀ := by linarith
  let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r_e2}
  let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
  have hU'_open_sub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a := by
    intro a
    have hcont : Continuous (fun z : Fin 3 → ℂ =>
        ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖) :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).comp
        (continuous_fst.comp (slb_alphaSection_cont a))).norm
    exact ⟨(hAtlasQ.1 a).inter (isOpen_Iio.preimage hcont), fun _ hz => hz.1⟩
  have hO'_sub : ∀ a b, O' a b ⊆ O_q a b := fun _ _ _ hz => hz.1
  have hAtlas' : IsHoloAtlas 3 U' O' φ_q := by
    refine ⟨fun a => (hU'_open_sub a).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      refine ⟨?_, fun _ hz => hz.2.1⟩
      have hopen_pre : IsOpen {z ∈ O_q a b | φ_q a b z ∈ U' b} :=
        (hAtlasQ.2.2.2.1 a b).continuousOn.isOpen_inter_preimage (hAtlasQ.2.1 a b).1 (hU'_open_sub b).1
      have heq : O' a b = {z ∈ O_q a b | φ_q a b z ∈ U' b} ∩ U' a := by
        ext z; simp only [O', Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]; exact hopen_pre.inter (hU'_open_sub a).1
    · intro a
      refine ⟨?_, fun x hx => (hAtlasQ.2.2.1 a).2 x ((hU'_open_sub a).2 hx)⟩
      ext z; simp only [O', Set.mem_ofPred_eq]
      constructor
      · intro hz; exact hz.2.1
      · intro hz
        have hzU : z ∈ U_q a := (hU'_open_sub a).2 hz
        exact ⟨by rw [(hAtlasQ.2.2.1 a).1]; exact hzU, hz, by rw [(hAtlasQ.2.2.1 a).2 z hzU]; exact hz⟩
    · intro a b; exact (hAtlasQ.2.2.2.1 a b).mono (hO'_sub a b)
    · intro a b z hz
      exact ⟨hAtlasQ.2.2.2.2.1 a b hz.1, hz.2.2, by rw [hAtlasQ.2.2.2.2.2.1 a b z hz.1]; exact hz.2.1⟩
    · intro a b z hz; exact hAtlasQ.2.2.2.2.2.1 a b z hz.1
    · intro a b c z hab hbc
      have htr := hAtlasQ.2.2.2.2.2.2.1 a b c z hab.1 hbc.1
      exact ⟨⟨htr.1, hab.2.1, by rw [← htr.2]; exact hbc.2.2⟩, htr.2⟩
    · intro a b x hx y hy ⟨s, hs, hsx, hsy⟩
      have hH := hAtlasQ.2.2.2.2.2.2.2 a b x ((hU'_open_sub a).2 hx) y ((hU'_open_sub b).2 hy)
        ⟨s, fun m => (hs m).1, hsx, hsy⟩
      exact ⟨⟨hH.1, hx, by rw [hH.2]; exact hy⟩, hH.2⟩
  have hCentral_mem_U' : ∀ (a : Bool) (ζ : ℂ), ‖ζ‖ < 4 / 3 → ![0, 0, ζ] ∈ U' a := by
    intro a ζ hζ
    have hH0 := hℓHit 0 a ζ (by simpa using hr_pos) hζ
    rw [(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1] at hH0
    refine ⟨hH0.1, ?_⟩
    rw [slb_alphaSection_zero_fst]; simpa using hr_e2_pos
  have hCentral_same_sky : ∀ a ζ,
      AtlasSame O' φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) ∧
      AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) := by
    intro a ζ
    have hsameQ : AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) := by
      dsimp only [e1QuotientSkyLine]
      split_ifs with hle
      · have hHit := hℓHit 0 a ζ (by simpa using hr_pos) (by linarith)
        exact ⟨hHit.2.1, hHit.2.2⟩
      · have hgt : 1 < ‖ζ‖ := not_le.mp hle
        have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
          rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
        have hHit := hℓHit 0 (!a) ζ⁻¹ (by simpa using hr_pos) hinv_lt
        have hp1 : P1Same a ζ (!a) ζ⁻¹ := Or.inr ⟨by cases a <;> decide, hζ0, rfl⟩
        have h1 := ((hℓEmb 0 (by simpa using hr_pos)).1 a ζ (!a) ζ⁻¹).1 hp1
        exact slb_atlasSame_trans hAtlasQ h1 ⟨hHit.2.1, hHit.2.2⟩
    have hsky_U' : (e1QuotientSkyLine H_q 0 a ζ).2 ∈ U' (e1QuotientSkyLine H_q 0 a ζ).1 := by
      dsimp only [e1QuotientSkyLine]
      split_ifs with hle
      · rw [(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1]
        exact hCentral_mem_U' a ζ (by linarith)
      · have hgt : 1 < ‖ζ‖ := not_le.mp hle
        have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
          rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
        rw [(hCentralH (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1]
        exact hCentral_mem_U' (!a) ζ⁻¹ hinv_lt
    have hℓ_U' : (ℓ_q 0 a ζ).2 ∈ U' (ℓ_q 0 a ζ).1 := by
      have hsymm := slb_atlasSame_symm hAtlasQ hsameQ
      set q := e1QuotientSkyLine H_q 0 a ζ
      have hqU : q.2 ∈ U_q q.1 := (hU'_open_sub q.1).2 hsky_U'
      have hsec_q0 : (alphaSection q.1 q.2).1 = 0 := by
        dsimp only [q, e1QuotientSkyLine]
        split_ifs with hle
        · rw [(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1]
          exact slb_alphaSection_zero_fst a ζ
        · have hgt : 1 < ‖ζ‖ := not_le.mp hle
          have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
            rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
          rw [(hCentralH (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1]
          exact slb_alphaSection_zero_fst (!a) ζ⁻¹
      by_cases hch : (ℓ_q 0 a ζ).1 = q.1
      · have heq : (ℓ_q 0 a ζ).2 = q.2 := by
          have h2 := hsameQ.2
          have hmem : (ℓ_q 0 a ζ).2 ∈ U_q q.1 := hch ▸ (hAtlasQ.2.1 (ℓ_q 0 a ζ).1 q.1).2 hsameQ.1
          rw [hch, (hAtlasQ.2.2.1 q.1).2 _ hmem] at h2
          exact h2
        rw [hch, heq]; exact hsky_U'
      · have hne : (ℓ_q 0 a ζ).1 = !q.1 := slb_bool_ne (Ne.symm hch)
        have hqO : q.2 ∈ O_q q.1 (!q.1) := by rw [← hne]; exact hsymm.1
        have hOvl := (hOvlSpec q.1 q.2 hqO).1 0 (mem_ball_self (by linarith))
          (by rw [((hΓSpec q.1).2.1 q.2 hqU).1, hsec_q0]; simpa using hr_pos)
        rw [((hΓSpec q.1).2.1 q.2 hqU).1] at hOvl
        have hcoord : (ℓ_q 0 a ζ).2 = H_q (!q.1) (0, (alphaSection q.1 q.2).2⁻¹) := by
          have h2 : (ℓ_q 0 a ζ).2 = φ_q q.1 (!q.1) q.2 := by rw [← hne]; exact hsymm.2.symm
          rw [h2, ← hOvl.2.2]; dsimp only [alphaChartSwap]; rw [hsec_q0]
        rw [hne]
        refine ⟨(hAtlasQ.2.1 (!q.1) q.1).2 (by rw [← hne]; exact hsameQ.1), ?_⟩
        rw [hcoord, (hCentralH (!q.1) _ hOvl.2.1).1, slb_alphaSection_zero_fst]
        simpa using hr_e2_pos
    exact ⟨⟨⟨hsameQ.1, hℓ_U', by rw [hsameQ.2]; exact hsky_U'⟩, hsameQ.2⟩, hsameQ⟩
  have hU'_nbhd : IsAtlasNbhd U_q O_q φ_q U' {q | ∃ a ζ, q = ℓ_q 0 a ζ} := by
    refine ⟨hU'_open_sub, ?_⟩
    rintro q ⟨a, ζ, rfl⟩
    refine ⟨e1QuotientSkyLine H_q 0 a ζ, (hCentral_same_sky a ζ).2, ?_⟩
    have hmem := (hCentral_same_sky a ζ).1.1.2.2
    rwa [(hCentral_same_sky a ζ).1.2] at hmem
  have hε₁_exists : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < r_e2 / 2 ∧
      ∀ (a : Bool) (x : Point) (ζ : ℂ), x ∈ ball (0 : Point) ε₁ → ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ) →
        ‖(WithLp.toLp 2 (alphaSection a (H_q a (x, ζ))).1 : EuclideanSpace ℂ Index)‖ < r_e2 / 2 := by
    have hfor_a : ∀ a : Bool, ∃ ε_a : ℝ, 0 < ε_a ∧ ε_a < r_e2 / 2 ∧
        ∀ (x : Point) (ζ : ℂ), x ∈ ball (0 : Point) ε_a → ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ) →
          ‖(WithLp.toLp 2 (alphaSection a (H_q a (x, ζ))).1 : EuclideanSpace ℂ Index)‖ < r_e2 / 2 := by
      intro a
      let f_a : Point × ℂ → ℝ := fun q =>
        ‖(WithLp.toLp 2 (alphaSection a (H_q a q)).1 : EuclideanSpace ℂ Index)‖
      let S_a : Set (Point × ℂ) :=
        (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2) ∩ f_a ⁻¹' Set.Iio (r_e2 / 2)
      have hf_cont : ContinuousOn f_a (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2) :=
        (((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).comp
          (continuous_fst.comp (slb_alphaSection_cont a))).norm).comp_continuousOn (hHSpec a).1.continuousOn
      have hS_open : IsOpen S_a :=
        hf_cont.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) isOpen_Iio
      have hsub : ({(0 : Point)} ×ˢ closedBall (0 : ℂ) (4 / 3 : ℝ)) ⊆ S_a := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hζ2 : ζ ∈ ball (0 : ℂ) 2 := by
          rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hζ; linarith
        refine ⟨⟨mem_ball_self (by linarith), hζ2⟩, ?_⟩
        change ‖(WithLp.toLp 2 (alphaSection a (H_q a (0, ζ))).1 : EuclideanSpace ℂ Index)‖ < r_e2 / 2
        rw [(hCentralH a ζ hζ2).1, slb_alphaSection_zero_fst]
        simpa using half_pos hr_e2_pos
      obtain ⟨U₀, V₀, hU₀_open, _, h0U₀, hKV₀, hUV₀⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) _) hS_open hsub
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU₀_open 0 (h0U₀ (Set.mem_singleton 0))
      refine ⟨min δ (r_e2 / 4), lt_min hδ_pos (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun x ζ hx hζ => ?_⟩
      exact (hUV₀ (a := (x, ζ)) ⟨hball (ball_subset_ball (min_le_left _ _) hx), hKV₀ hζ⟩).2
    obtain ⟨εF, hεF_pos, hεF_lt, hεF⟩ := hfor_a false
    obtain ⟨εT, hεT_pos, _, hεT⟩ := hfor_a true
    refine ⟨min εF εT, lt_min hεF_pos hεT_pos,
      lt_of_le_of_lt (min_le_left _ _) hεF_lt, fun a x ζ hx hζ => ?_⟩
    cases a
    · exact hεF x ζ (ball_subset_ball (min_le_left _ _) hx) hζ
    · exact hεT x ζ (ball_subset_ball (min_le_right _ _) hx) hζ
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁_bound⟩ := hε₁_exists
  have hMα_exists : ∃ Mα : ℝ, 0 ≤ Mα ∧
      ∀ (a : Bool) (A : SpinIndex) (p : Point × ℂ),
        p ∈ closedBall (0 : Point) r ×ˢ closedBall (0 : ℂ) 2 →
          ‖(alphaFieldNorm h E_q a A p).1‖ ≤ Mα := by
    let Kp : Set (Point × ℂ) := closedBall (0 : Point) r ×ˢ closedBall (0 : ℂ) 2
    have hKp_comp : IsCompact Kp := (isCompact_closedBall 0 r).prod (isCompact_closedBall 0 2)
    have hKp_sub : Kp ⊆ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 := by
      rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
      rw [mem_closedBall_zero_iff] at hx hζ
      exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
    have hfor : ∀ (a : Bool) (A : SpinIndex), ∃ C : ℝ, ∀ p ∈ Kp, ‖(alphaFieldNorm h E_q a A p).1‖ ≤ C := by
      intro a A
      have hcont : ContinuousOn (fun p : Point × ℂ => (alphaFieldNorm h E_q a A p).1) Kp :=
        fun p hp => (continuous_fst.continuousAt.comp
          ((hFlat.2 a p (hKp_sub hp).1 (hKp_sub hp).2).2.1 A).1.continuousAt).continuousWithinAt
      exact hKp_comp.exists_bound_of_continuousOn hcont
    obtain ⟨C00, hC00⟩ := hfor false 0
    obtain ⟨C01, hC01⟩ := hfor false 1
    obtain ⟨C10, hC10⟩ := hfor true 0
    obtain ⟨C11, hC11⟩ := hfor true 1
    let Mα := max 0 (max (max C00 C01) (max C10 C11))
    refine ⟨Mα, le_max_left _ _, fun a A p hp => ?_⟩
    cases a <;> fin_cases A
    · exact (hC00 p hp).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC01 p hp).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC10 p hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC11 p hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Mα, hMα_nonneg, hMα_bound⟩ := hMα_exists
  let ε : ℝ := min ε₁ (r_e2 / (2 * (2 * Mα + 1)))
  have hε_pos : 0 < ε := lt_min hε₁_pos (div_pos hr_e2_pos (by linarith))
  have hε_le_ε₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_lt_re2 : ε < r_e2 := lt_of_le_of_lt hε_le_ε₁ (by linarith)
  have hε_mvt : 2 * Mα * ε < r_e2 / 2 := by
    have hle : ε ≤ r_e2 / (2 * (2 * Mα + 1)) := min_le_right _ _
    have h1 : (2 * Mα + 1) * ε ≤ r_e2 / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * Mα + 1 by linarith)
      have h3 : (2 * Mα + 1) * (r_e2 / (2 * (2 * Mα + 1))) = r_e2 / 2 := by
        have hpos : (2 * Mα + 1) ≠ 0 := by linarith
        field_simp [hpos]
      linarith
    linarith
  have hrad_seg : ∀ (a : Bool) (x : Point) (ζ : ℂ),
      x ∈ ball (0 : Point) ε → ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) →
      H_q a (x, ζ) ∈ U' a ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(WithLp.toLp 2 (Γ_q a ((s : ℂ) • alphaFree a x) (H_q a (x, ζ))).1 :
          EuclideanSpace ℂ Index)‖ < r ∧
        (Γ_q a ((s : ℂ) • alphaFree a x) (H_q a (x, ζ))).1 ∈ ball (0 : Point) r_e2 ∧
        (Γ_q a ((s : ℂ) • alphaFree a x) (H_q a (x, ζ))).2 ∈ ball (0 : ℂ) 2 := by
    intro a x ζ hx hζ
    have hx_norm : ‖x‖ < ε := mem_ball_zero_iff.mp hx
    have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x; linarith
    have hζ_norm : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
    have hzU : H_q a (x, ζ) ∈ U_q a := (hℓHit x a ζ hx_l2 hζ_norm).1
    have hz_sec_l2 := hε₁_bound a x ζ (ball_subset_ball hε_le_ε₁ hx) (ball_subset_closedBall hζ)
    refine ⟨⟨hzU, by linarith⟩, ?_⟩
    set z := H_q a (x, ζ)
    set v := alphaFree a x
    have hv_norm : ‖v‖ < ε := lt_of_le_of_lt (slb_alphaFree_norm_le a x) hx_norm
    have hv_ball : v ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]; linarith
    have hΓv : Γ_q a v z = (x, ζ) :=
      (hHSpec a).2.2.2.1 (x, ζ) hx_l2 (by rw [mem_ball_zero_iff]; linarith)
    have hslice_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (t : ℂ) • v ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
        ‖(WithLp.toLp 2 (Γ_q a ((t : ℂ) • v) z).1 : EuclideanSpace ℂ Index)‖ < r := by
      intro t ht
      have hconv := ((hΓSpec a).2.2.2 z hzU).1
      have h0_mem : (0 : Fin 2 → ℂ) ∈ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
          ‖(WithLp.toLp 2 (Γ_q a lam z).1 : EuclideanSpace ℂ Index)‖ < r} := by
        refine ⟨mem_ball_self (by linarith), ?_⟩
        rw [((hΓSpec a).2.1 z hzU).1]; linarith
      have hv_mem : v ∈ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
          ‖(WithLp.toLp 2 (Γ_q a lam z).1 : EuclideanSpace ℂ Index)‖ < r} :=
        ⟨hv_ball, by rw [hΓv]; exact hx_l2⟩
      have hcomb : (1 - t) • (0 : Fin 2 → ℂ) + t • v = (t : ℂ) • v := by
        ext A; simp [Complex.real_smul]
      have hmem := hconv h0_mem hv_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rwa [hcomb] at hmem
    intro s hs
    have hsmem := hslice_mem s hs
    refine ⟨hsmem.2, ?_, ((hΓSpec a).2.2.1 z hzU ((s : ℂ) • v) hsmem.1).2.1⟩
    let γ : ℝ → Point := fun t => (Γ_q a ((t : ℂ) • v) z).1
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) s,
        DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * Mα * ‖v‖ := by
      intro t ht
      have htmem := hslice_mem t ⟨ht.1, ht.2.trans hs.2⟩
      set pt := Γ_q a ((t : ℂ) • v) z
      have hpt_Kp : pt ∈ closedBall (0 : Point) r ×ˢ closedBall (0 : ℂ) 2 :=
        ⟨mem_closedBall_zero_iff.mpr ((slb_norm_le_l2 pt.1).trans (le_of_lt htmem.2)),
         ball_subset_closedBall ((hΓSpec a).2.2.1 z hzU ((t : ℂ) • v) htmem.1).2.1⟩
      have hΓ_fd := ((hΓSpec a).2.2.1 z hzU ((t : ℂ) • v) htmem.1).2.2.2
      have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • v) v t := by
        have hfun : (fun τ : ℝ => (τ : ℂ) • v) = fun τ : ℝ => τ • v := by
          funext τ; ext A; simp [Complex.real_smul]
        rw [hfun]; simpa using (hasDerivAt_id t).smul_const v
      have hcomp := (((ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.comp
        ((t : ℂ) • v) hΓ_fd).restrictScalars ℝ).comp_hasDerivAt t hline
      have hγ_eq : γ = (⇑(ContinuousLinearMap.fst ℂ Point ℂ) ∘ fun mu => Γ_q a mu z) ∘
          fun τ : ℝ => (τ : ℂ) • v := rfl
      refine ⟨by rw [hγ_eq]; exact hcomp.differentiableAt, ?_⟩
      rw [hγ_eq, hcomp.deriv]
      change ‖v 0 • (alphaFieldNorm h E_q a 0 pt).1 + v 1 • (alphaFieldNorm h E_q a 1 pt).1‖ ≤
        2 * Mα * ‖v‖
      calc
        ‖v 0 • (alphaFieldNorm h E_q a 0 pt).1 + v 1 • (alphaFieldNorm h E_q a 1 pt).1‖
            ≤ ‖v 0 • (alphaFieldNorm h E_q a 0 pt).1‖ + ‖v 1 • (alphaFieldNorm h E_q a 1 pt).1‖ :=
              norm_add_le _ _
        _ = ‖v 0‖ * ‖(alphaFieldNorm h E_q a 0 pt).1‖ + ‖v 1‖ * ‖(alphaFieldNorm h E_q a 1 pt).1‖ := by
              rw [norm_smul, norm_smul]
        _ ≤ ‖v‖ * Mα + ‖v‖ * Mα := by
              have h0 := mul_le_mul (norm_le_pi_norm v 0) (hMα_bound a 0 pt hpt_Kp)
                (norm_nonneg _) (norm_nonneg v)
              have h1 := mul_le_mul (norm_le_pi_norm v 1) (hMα_bound a 1 pt hpt_Kp)
                (norm_nonneg _) (norm_nonneg v)
              linarith
        _ = 2 * Mα * ‖v‖ := by ring
    have hmvt : ‖γ s - γ 0‖ ≤ (2 * Mα * ‖v‖) * ‖s - 0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hγ_deriv t ht).1)
        (fun t ht => (hγ_deriv t ht).2) (convex_Icc 0 s) ⟨le_refl 0, hs.1⟩ ⟨hs.1, le_refl s⟩
    have hγ0_norm : ‖γ 0‖ < r_e2 / 2 := by
      have hγ0 : γ 0 = (alphaSection a z).1 := by
        change (Γ_q a ((0 : ℂ) • v) z).1 = (alphaSection a z).1
        rw [zero_smul, ((hΓSpec a).2.1 z hzU).1]
      rw [hγ0]; exact lt_of_le_of_lt (slb_norm_le_l2 _) hz_sec_l2
    have hstep_bound : ‖γ s - γ 0‖ ≤ 2 * Mα * ε := by
      have hs_norm : ‖s - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg hs.1]; exact hs.2
      have h1 : (2 * Mα * ‖v‖) * ‖s - 0‖ ≤ (2 * Mα * ‖v‖) * 1 :=
        mul_le_mul_of_nonneg_left hs_norm (by positivity)
      have h2 : 2 * Mα * ‖v‖ ≤ 2 * Mα * ε :=
        mul_le_mul_of_nonneg_left (le_of_lt hv_norm) (by linarith)
      linarith
    rw [mem_ball_zero_iff]
    have htri : ‖γ s‖ ≤ ‖γ 0‖ + ‖γ s - γ 0‖ := by
      calc ‖γ s‖ = ‖γ 0 + (γ s - γ 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖γ 0‖ + ‖γ s - γ 0‖ := norm_add_le _ _
    linarith
  refine ⟨ε, hU'_open_sub, hAtlas', hCentral_same_sky, hU'_nbhd, ?_⟩
  refine ⟨hFlat, hε_pos, hε_lt_re2, h2r_e2_lt, hAtlas', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hΓSpec a).1.mono (Set.prod_mono (ball_subset_ball (by linarith)) (hU'_open_sub a).2)
    · exact (hHSpec a).1.mono (Set.prod_mono (ball_subset_ball (by linarith)) Subset.rfl)
    · intro z hz
      exact ⟨((hΓSpec a).2.1 z hz.1).1, mem_ball_zero_iff.mpr (lt_of_le_of_lt (slb_norm_le_l2 _) hz.2),
        ((hHSpec a).2.1 z hz.1).2, ((hΓSpec a).2.1 z hz.1).2⟩
    · intro z hz lam hlam
      exact (hΓSpec a).2.2.1 z hz.1 lam (ball_subset_ball (by linarith) hlam)
    · intro p hp A
      exact (hHSpec a).2.2.1 p ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩ A
    · intro p hp _
      have hp1_norm : ‖p.1‖ < r / 2 := mem_ball_zero_iff.mp hp.1
      have hp1_l2 : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r := by
        have := slb_l2_le_two_norm p.1; linarith
      exact ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (slb_alphaFree_norm_le a p.1) (by linarith)),
        (hHSpec a).2.2.2.1 p hp1_l2 hp.2⟩
  · intro a z hz
    have hlam0 := (hOvlSpec a z hz.1).1 0 (mem_ball_self (by linarith))
      (by rw [((hΓSpec a).2.1 z hz.2.1.1).1]; linarith [hz.2.1.2])
    rwa [((hΓSpec a).2.1 z hz.2.1.1).1] at hlam0
  · intro x hx ζ hζ_lo hζ_hi
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_lo; norm_num at hζ_lo
    have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
      rwa [inv_inv] at h1
    have hF := hrad_seg false x ζ hx (mem_ball_zero_iff.mpr hζ_hi)
    have hT := hrad_seg true x ζ⁻¹ hx (mem_ball_zero_iff.mpr hζinv_hi)
    have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x
      have h2 := mem_ball_zero_iff.mp hx; linarith
    have hcrit := hO_crit false (x, ζ) hx_l2 (by rw [mem_ball_zero_iff]; linarith) hζ0
      (by rw [mem_ball_zero_iff]; linarith) hF.1.1 hT.1.1
    simp only [Bool.not_false, alphaChartSwap] at hcrit
    refine ⟨⟨hcrit.1, hF.1, by rw [hcrit.2]; exact hT.1⟩, hcrit.2.symm, fun s hs => ?_⟩
    have hseg := hF.2 s hs
    have hlam_ball : (s : ℂ) • alphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have h1 : ‖alphaFree false x‖ < ε :=
        lt_of_le_of_lt (slb_alphaFree_norm_le false x) (mem_ball_zero_iff.mp hx)
      have h2 : s * ‖alphaFree false x‖ ≤ 1 * ‖alphaFree false x‖ :=
        mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      linarith
    have hH_inv := ((hHSpec false).2.2.2.2 _ hF.1.1 _ hlam_ball).2.2
    have hovl := (hOvlSpec false (H_q false (x, ζ)) hcrit.1).1 _ hlam_ball hseg.1
    exact ⟨hseg.2.1, hseg.2.2, hovl.1, hovl.2.1, hH_inv, hovl.2.2⟩
  · intro a x hx ζ hζ
    have h := hrad_seg a x ζ hx hζ
    exact ⟨h.1, fun s hs => ⟨(h.2 s hs).2.1, (h.2 s hs).2.2⟩⟩
  · intro a ζ hζ
    have hζ_norm : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
    exact ⟨(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1, hCentral_mem_U' a ζ hζ_norm⟩
  · intro ζ hζ_lo hζ_hi
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_lo; norm_num at hζ_lo
    have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
      rwa [inv_inv] at h1
    have hUF := hCentral_mem_U' false ζ hζ_hi
    have hUT := hCentral_mem_U' true ζ⁻¹ hζinv_hi
    have hcrit := hO_crit false (0, ζ) (by simpa using hr_pos)
      (by rw [mem_ball_zero_iff]; linarith) hζ0 (by rw [mem_ball_zero_iff]; linarith)
      (by rw [(hCentralH false ζ (by rw [mem_ball_zero_iff]; linarith)).1]; exact hUF.1)
      (by simp only [Bool.not_false, alphaChartSwap]
          rw [(hCentralH true ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1]; exact hUT.1)
    simp only [Bool.not_false, alphaChartSwap] at hcrit
    rw [(hCentralH false ζ (by rw [mem_ball_zero_iff]; linarith)).1,
      (hCentralH true ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1] at hcrit
    exact ⟨⟨hcrit.1, hUF, by rw [hcrit.2]; exact hUT⟩, hcrit.2⟩

/-! ### Section 3: Parallel-frame identity `tFactor = e1ParallelFactor1` -/

private theorem slb_tFactor_ode
    (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (U' : Bool → Set (Fin 3 → ℂ))
    (hR₀_le : R₀ ≤ ρ) (hFlat : HasFlatCommutingAlpha h E_q R₀)
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (hU'_sub : ∀ a, U' a ⊆ U_q a)
    (hConn_an : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E_q y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E_q x m))
    (hCurv0 : ∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ) (A : SpinIndex) (v : Point),
      alphaSpinQuad (primedCurvature h E_q x (alphaSpaceVec E_q a A (x, ζ)) v) a ζ = 0)
    (htF_diff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_q a))
    (htF_base : ∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hτQ_desc : ∀ a, ∀ z ∈ U_q a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E_q a (Γ_q a lam₀ z) W =
        τ_q a z (fderiv ℂ (H_q a) (Γ_q a lam₀ z) W)) :
    ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U' a → ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) r,
      ∀ A : SpinIndex,
        fderiv ℂ (fun mu => tFactor a mu z) lam₀ (Pi.single A 1) +
          alphaRelConn h E_q a A (Γ_q a lam₀ z) * tFactor a lam₀ z = 0 := by
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨rH, _, _, hHSpec⟩ := hSLQ.2.2.2.2.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  intro a z hzU' lam₀ hlam₀ A
  have hzU : z ∈ U_q a := hU'_sub a hzU'
  have hlam₀_2r : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := ball_subset_ball (by linarith) hlam₀
  let W : (Fin 2 → ℂ) → Point × ℂ :=
    fun mu => fderiv ℂ (fun z' => Γ_q a mu z') z (Pi.single 2 1)
  have hH_W : ∀ mu ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      fderiv ℂ (H_q a) (Γ_q a mu z) (W mu) = Pi.single 2 1 := by
    intro mu hmu
    have hcomp_eq : (H_q a ∘ Γ_q a mu) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem ((hAtlasQ.1 a).mem_nhds hzU)
        (fun z' hz' => ((hHSpec a).2.2.2.2 z' hz' mu hmu).2.2)
    have hΓmu_diff : DifferentiableAt ℂ (fun z' => Γ_q a mu z') z :=
      ((hΓSpec a).1 (mu, z) ⟨hmu, hzU⟩).differentiableAt.comp z
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have hH_diff : DifferentiableAt ℂ (H_q a) (Γ_q a mu z) :=
      ((hHSpec a).1 (Γ_q a mu z)
        ⟨((hHSpec a).2.2.2.2 z hzU mu hmu).1, ((hHSpec a).2.2.2.2 z hzU mu hmu).2.1⟩).differentiableAt
    have hchain := (hH_diff.hasFDerivAt.comp z hΓmu_diff.hasFDerivAt).fderiv
    have h1 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single 2 1)) hchain
    rw [hcomp_eq.fderiv_eq, fderiv_id] at h1
    exact h1.symm
  have hconst_fn : ∀ mu ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      tFactor a mu z ^ 2 * alphaThetaForm h E_q a (Γ_q a mu z) (W mu) = if a then 1 else -1 := by
    have hτ_val : τ_q a z (Pi.single 2 1) = if a then 1 else -1 := by
      have h0 := hτQ_desc a z hzU 0 (mem_ball_self (by linarith)) (W 0)
      rw [(htF_base a z hzU).1, one_pow, one_mul, hH_W 0 (mem_ball_self (by linarith))] at h0
      have hW0 : W 0 = (0, 1) := by
        have heq : (fun z' => Γ_q a 0 z') =ᶠ[𝓝 z] alphaSection a :=
          Filter.eventuallyEq_of_mem ((hAtlasQ.1 a).mem_nhds hzU)
            (fun z' hz' => ((hΓSpec a).2.1 z' hz').1)
        change fderiv ℂ (fun z' => Γ_q a 0 z') z (Pi.single 2 1) = (0, 1)
        rw [heq.fderiv_eq]
        let L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ :=
          ({ toFun := alphaSection a
             map_add' := fun u v => by
               cases a <;> apply Prod.ext
               · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [alphaSection, alphaMkPoint]
               · simp [alphaSection]
               · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [alphaSection, alphaMkPoint]
               · simp [alphaSection]
             map_smul' := fun c u => by
               cases a <;> apply Prod.ext
               · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [alphaSection, alphaMkPoint]
               · simp [alphaSection]
               · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [alphaSection, alphaMkPoint]
               · simp [alphaSection] } : (Fin 3 → ℂ) →ₗ[ℂ] Point × ℂ).toContinuousLinearMap
        change fderiv ℂ L z (Pi.single 2 1) = (0, 1)
        rw [L.hasFDerivAt.fderiv]
        change alphaSection a (Pi.single 2 1) = (0, 1)
        cases a <;> apply Prod.ext
        · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [alphaSection, alphaMkPoint]
        · simp [alphaSection]
        · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [alphaSection, alphaMkPoint]
        · simp [alphaSection]
      rw [← h0, hW0]
      unfold alphaThetaForm primedSpinConnDir
      simp [alphaSpinQuad]
    intro mu hmu
    have hdesc := hτQ_desc a z hzU mu hmu (W mu)
    rw [hH_W mu hmu, hτ_val] at hdesc
    exact hdesc
  set p := Γ_q a lam₀ z
  have hp1_R₀ : p.1 ∈ ball (0 : Point) R₀ := ((hΓSpec a).2.2.1 z hzU lam₀ hlam₀_2r).1
  have hp1_ρ : p.1 ∈ ball (0 : Point) ρ := ball_subset_ball hR₀_le hp1_R₀
  have hp2_4 : p.2 ∈ ball (0 : ℂ) 4 :=
    ball_subset_ball (by norm_num) ((hΓSpec a).2.2.1 z hzU lam₀ hlam₀_2r).2.1
  have hConn_p : ∀ m i j, AnalyticAt ℂ (fun y => frameConnMatrix h E_q y m i j) p.1 :=
    fun m i j => (hConn_an p.1 hp1_ρ m).1 i j
  have hSkew_p : ∀ m : Index, SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E_q p.1 m) :=
    fun m => (hConn_an p.1 hp1_ρ m).2
  have hΓ_an : AnalyticAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ_q a q.1 q.2) (lam₀, z) :=
    (hΓSpec a).1 (lam₀, z) ⟨hlam₀_2r, hzU⟩
  have hΓ_c2 : ContDiffAt ℂ 2 (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ_q a q.1 q.2) (lam₀, z) :=
    hΓ_an.contDiffAt.of_le (by norm_cast)
  have hW_fd_eq : DifferentiableAt ℂ W lam₀ ∧
      fderiv ℂ W lam₀ (Pi.single A 1) = fderiv ℂ (alphaFieldNorm h E_q a A) p (W lam₀) := by
    let F := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ_q a q.1 q.2
    have hF_fd_diff : DifferentiableAt ℂ (fderiv ℂ F) (lam₀, z) :=
      (hΓ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hW_eq_F : W =ᶠ[𝓝 lam₀] fun mu => fderiv ℂ F (mu, z) (0, Pi.single 2 1) := by
      filter_upwards [isOpen_ball.mem_nhds hlam₀_2r] with mu hmu
      have hF_diff : DifferentiableAt ℂ F (mu, z) := ((hΓSpec a).1 (mu, z) ⟨hmu, hzU⟩).differentiableAt
      have hcomp := (hF_diff.hasFDerivAt.comp z
        ((hasFDerivAt_const mu z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z))).fderiv
      have h1 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single 2 1)) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] at h1
      exact h1
    have hF_mu_diff : DifferentiableAt ℂ (fun mu => fderiv ℂ F (mu, z) (0, Pi.single 2 1)) lam₀ := by
      have h1 : DifferentiableAt ℂ
          (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => fderiv ℂ F q (0, Pi.single 2 1)) (lam₀, z) :=
        (ContinuousLinearMap.apply ℂ (Point × ℂ) ((0 : Fin 2 → ℂ), (Pi.single 2 1 : Fin 3 → ℂ))).differentiableAt.comp
          (lam₀, z) hF_fd_diff
      exact h1.comp (f := fun mu : Fin 2 → ℂ => (mu, z)) lam₀
        (differentiableAt_id.prodMk (differentiableAt_const z))
    refine ⟨hF_mu_diff.congr_of_eventuallyEq hW_eq_F, ?_⟩
    have hL : fderiv ℂ W lam₀ (Pi.single A 1) =
        fderiv ℂ (fderiv ℂ F) (lam₀, z) (Pi.single A 1, 0) (0, Pi.single 2 1) := by
      rw [hW_eq_F.fderiv_eq]
      have h1 := ((ContinuousLinearMap.apply ℂ (Point × ℂ) ((0 : Fin 2 → ℂ), (Pi.single 2 1 : Fin 3 → ℂ))).hasFDerivAt.comp
        (lam₀, z) hF_fd_diff.hasFDerivAt).comp lam₀ ((hasFDerivAt_id (𝕜 := ℂ) lam₀).prodMk (hasFDerivAt_const z lam₀))
      have hres := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single A 1)) h1.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, ContinuousLinearMap.apply_apply] at hres
      exact hres
    have hR_eq : (fun z' => alphaFieldNorm h E_q a A (Γ_q a lam₀ z')) =ᶠ[𝓝 z]
        fun z' => fderiv ℂ F (lam₀, z') (Pi.single A 1, 0) := by
      filter_upwards [(hAtlasQ.1 a).mem_nhds hzU] with z' hz'
      have hF_diff : DifferentiableAt ℂ F (lam₀, z') := ((hΓSpec a).1 (lam₀, z') ⟨hlam₀_2r, hz'⟩).differentiableAt
      have hcomp := (hF_diff.hasFDerivAt.comp lam₀
        ((hasFDerivAt_id (𝕜 := ℂ) lam₀).prodMk (hasFDerivAt_const z' lam₀))).fderiv
      have h1 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single A 1)) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h1
      have h2 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single A 1))
        ((hΓSpec a).2.2.1 z' hz' lam₀ hlam₀_2r).2.2.2.fderiv
      have hdir : fderiv ℂ (fun mu => Γ_q a mu z') lam₀ (Pi.single A 1) = alphaFieldNorm h E_q a A (Γ_q a lam₀ z') := by
        rw [h2]; fin_cases A <;> simp
      rw [← hdir]; exact h1
    have hR : fderiv ℂ (alphaFieldNorm h E_q a A) p (W lam₀) =
        fderiv ℂ (fderiv ℂ F) (lam₀, z) (0, Pi.single 2 1) (Pi.single A 1, 0) := by
      have hΓz_diff : DifferentiableAt ℂ (fun z' => Γ_q a lam₀ z') z :=
        hΓ_an.differentiableAt.comp z ((differentiableAt_const lam₀).prodMk differentiableAt_id)
      have hA_diff : DifferentiableAt ℂ (alphaFieldNorm h E_q a A) p :=
        ((hFlat.2 a p hp1_R₀ hp2_4).2.1 A).1.differentiableAt
      have h1 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single 2 1))
        (hA_diff.hasFDerivAt.comp z hΓz_diff.hasFDerivAt).fderiv
      simp only [ContinuousLinearMap.comp_apply] at h1
      have hW_lhs : fderiv ℂ (alphaFieldNorm h E_q a A) p (W lam₀) =
          fderiv ℂ (fun z' => alphaFieldNorm h E_q a A (Γ_q a lam₀ z')) z (Pi.single 2 1) := h1.symm
      rw [hW_lhs, hR_eq.fderiv_eq]
      have h2 := ((ContinuousLinearMap.apply ℂ (Point × ℂ) ((Pi.single A 1 : Fin 2 → ℂ), (0 : Fin 3 → ℂ))).hasFDerivAt.comp
        (lam₀, z) hF_fd_diff.hasFDerivAt).comp z ((hasFDerivAt_const lam₀ z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z))
      have hres := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single 2 1)) h2.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, ContinuousLinearMap.apply_apply] at hres
      exact hres
    rw [hL, hR]
    exact hΓ_c2.isSymmSndFDerivAt (by norm_num) (Pi.single A 1, 0) (0, Pi.single 2 1)
  have horth_deriv : alphaThetaForm h E_q a p (fderiv ℂ (alphaFieldNorm h E_q a A) p (W lam₀)) =
      -fderiv ℂ (fun q => alphaThetaForm h E_q a q (alphaFieldNorm h E_q a A p)) p (W lam₀) := by
    have hcomp := slb_alphaThetaForm_comp_fderiv a (p_fn := fun q : Point × ℂ => q)
      (W_fn := alphaFieldNorm h E_q a A)
      differentiableAt_id ((hFlat.2 a p hp1_R₀ hp2_4).2.1 A).1.differentiableAt hConn_p
    have hzero : (fun q : Point × ℂ => alphaThetaForm h E_q a q (alphaFieldNorm h E_q a A q)) =
        fun _ => (0 : ℂ) :=
      funext fun q => slb_alphaThetaForm_alphaFieldNorm_zero h E_q a A q
    have h1 := hcomp.2 (W lam₀)
    rw [hzero, fderiv_const_apply, zero_apply, fderiv_fun_id, ContinuousLinearMap.id_apply] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hΓmu_fd := ((hΓSpec a).2.2.1 z hzU lam₀ hlam₀_2r).2.2.2
  have hΓmu_dir : fderiv ℂ (fun mu => Γ_q a mu z) lam₀ (Pi.single A 1) = alphaFieldNorm h E_q a A p := by
    rw [hΓmu_fd.fderiv]; fin_cases A <;> simp [p]
  have hθ_comp := slb_alphaThetaForm_comp_fderiv a hΓmu_fd.differentiableAt hW_fd_eq.1 hConn_p
  have hθ_dir : fderiv ℂ (fun mu => alphaThetaForm h E_q a (Γ_q a mu z) (W mu)) lam₀ (Pi.single A 1) =
      2 * alphaRelConn h E_q a A p * alphaThetaForm h E_q a p (W lam₀) := by
    rw [hθ_comp.2 (Pi.single A 1), hΓmu_dir, hW_fd_eq.2, horth_deriv, ← sub_eq_add_neg]
    exact slb_dtheta_alphaFieldNorm a A p (W lam₀) hConn_p hSkew_p
      (fun C => hCurv0 p.1 hp1_ρ a p.2 C (W lam₀).1)
  have ht_diff : DifferentiableAt ℂ (fun mu => tFactor a mu z) lam₀ :=
    ((htF_diff a).differentiableAt ((isOpen_ball.prod (hAtlasQ.1 a)).mem_nhds ⟨hlam₀_2r, hzU⟩)).comp
      lam₀ (differentiableAt_id.prodMk (differentiableAt_const z))
  have ht2_fd : HasFDerivAt (fun mu => tFactor a mu z ^ 2)
      ((2 * tFactor a lam₀ z) • fderiv ℂ (fun mu => tFactor a mu z) lam₀) lam₀ := by
    have h1 := ht_diff.hasFDerivAt.mul ht_diff.hasFDerivAt
    have heq : (fun mu => tFactor a mu z ^ 2) = fun mu => tFactor a mu z * tFactor a mu z :=
      funext fun mu => sq _
    rw [heq]
    convert h1 using 1
    ext v; simp [smul_eq_mul]; ring
  have hprod_fd : HasFDerivAt
      (fun mu => tFactor a mu z ^ 2 * alphaThetaForm h E_q a (Γ_q a mu z) (W mu))
      (tFactor a lam₀ z ^ 2 • fderiv ℂ (fun mu => alphaThetaForm h E_q a (Γ_q a mu z) (W mu)) lam₀ +
        alphaThetaForm h E_q a (Γ_q a lam₀ z) (W lam₀) •
          ((2 * tFactor a lam₀ z) • fderiv ℂ (fun mu => tFactor a mu z) lam₀)) lam₀ :=
    ht2_fd.mul hθ_comp.1.hasFDerivAt
  have hprod_ev : (fun mu => tFactor a mu z ^ 2 * alphaThetaForm h E_q a (Γ_q a mu z) (W mu)) =ᶠ[𝓝 lam₀]
      fun _ => (if a then (1 : ℂ) else -1) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hlam₀_2r) hconst_fn
  have hzero_fd : fderiv ℂ (fun mu => tFactor a mu z ^ 2 * alphaThetaForm h E_q a (Γ_q a mu z) (W mu))
      lam₀ (Pi.single A 1) = 0 := by
    rw [hprod_ev.fderiv_eq, fderiv_const_apply, zero_apply]
  rw [hprod_fd.fderiv] at hzero_fd
  simp only [add_apply, smul_apply, smul_eq_mul, hθ_dir] at hzero_fd
  have ht_ne : tFactor a lam₀ z ≠ 0 := (htF_base a z hzU).2 lam₀ hlam₀_2r
  have hθ_ne : alphaThetaForm h E_q a p (W lam₀) ≠ 0 := by
    intro h0
    have hc := hconst_fn lam₀ hlam₀_2r
    rw [h0, mul_zero] at hc
    cases a <;> simp at hc
  have hfactor : (2 * tFactor a lam₀ z * alphaThetaForm h E_q a p (W lam₀)) *
      (fderiv ℂ (fun mu => tFactor a mu z) lam₀ (Pi.single A 1) +
        alphaRelConn h E_q a A p * tFactor a lam₀ z) = 0 := by
    linear_combination hzero_fd
  exact (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero ht_ne) hθ_ne)

private theorem slb_tFactor_eq_parallel1
    (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (U' : Bool → Set (Fin 3 → ℂ))
    (hR₀_le : R₀ ≤ ρ) (hFlat : HasFlatCommutingAlpha h E_q R₀)
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (hU'_sub : ∀ a, U' a ⊆ U_q a)
    (hConn_an : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E_q y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E_q x m))
    (hCurv0 : ∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ) (A : SpinIndex) (v : Point),
      alphaSpinQuad (primedCurvature h E_q x (alphaSpaceVec E_q a A (x, ζ)) v) a ζ = 0)
    (htF_diff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_q a))
    (htF_base : ∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hτQ_desc : ∀ a, ∀ z ∈ U_q a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E_q a (Γ_q a lam₀ z) W =
        τ_q a z (fderiv ℂ (H_q a) (Γ_q a lam₀ z) W))
    (hP1_all : ∀ a : Bool,
      AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor1 h E_q Γ_q a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U' a) ∧
      AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 h E_q Γ_q a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U' a) ∧
      (∀ z ∈ U' a, e1ParallelFactor1 h E_q Γ_q a 0 z = 1 ∧ e1ParallelFactor6 h E_q Γ_q a 0 z = 1) ∧
      (∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * (r / 2)), ∀ z ∈ U' a,
        e1ParallelFactor1 h E_q Γ_q a lam z ≠ 0 ∧ e1ParallelFactor6 h E_q Γ_q a lam z ≠ 0 ∧
        ∀ A : SpinIndex,
          fderiv ℂ (fun mu => e1ParallelFactor6 h E_q Γ_q a mu z) lam (Pi.single A 1) +
            6 * e1AlphaRelConn h E_q a A (Γ_q a lam z) * e1ParallelFactor6 h E_q Γ_q a lam z = 0)) :
    ∀ a, ∀ z ∈ U' a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) r,
      tFactor a lam₀ z = e1ParallelFactor1 h E_q Γ_q a lam₀ z := by
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  have h2re2_eq : 2 * (r / 2) = r := by ring
  have htF_ode := slb_tFactor_ode h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor τ_q U'
    hR₀_le hFlat hSLQ hU'_sub hConn_an hCurv0 htF_diff htF_base hτQ_desc
  intro a z hzU' lam₀ hlam₀
  have hzU : z ∈ U_q a := hU'_sub a hzU'
  have hP1 := hP1_all a
  exact slb_ode_ratio_eq_one hr_pos
    (F := fun mu => tFactor a mu z)
    (G := fun mu => e1ParallelFactor1 h E_q Γ_q a mu z)
    (G6 := fun mu => e1ParallelFactor6 h E_q Γ_q a mu z)
    (α := fun A mu => alphaRelConn h E_q a A (Γ_q a mu z))
    (fun mu hmu =>
      ((htF_diff a).differentiableAt ((isOpen_ball.prod (hAtlasQ.1 a)).mem_nhds
        ⟨ball_subset_ball (by linarith) hmu, hzU⟩)).comp
        mu (differentiableAt_id.prodMk (differentiableAt_const z)))
    (fun mu hmu =>
      slb_diff_fst_slice (F := fun q => e1ParallelFactor1 h E_q Γ_q a q.1 q.2)
        (hP1.1 (mu, z) ⟨by rwa [h2re2_eq], hzU'⟩))
    (fun mu hmu =>
      slb_diff_fst_slice (F := fun q => e1ParallelFactor6 h E_q Γ_q a q.1 q.2)
        (hP1.2.1 (mu, z) ⟨by rwa [h2re2_eq], hzU'⟩))
    (fun _ => rfl)
    (htF_base a z hzU).1 (hP1.2.2.1 z hzU').1
    (fun mu hmu => (hP1.2.2.2 mu (by rwa [h2re2_eq]) z hzU').1)
    (fun mu hmu => (hP1.2.2.2 mu (by rwa [h2re2_eq]) z hzU').2.1)
    (fun mu hmu A => htF_ode a z hzU' mu hmu A)
    (fun mu hmu A => by
      have h1 := (hP1.2.2.2 mu (by rwa [h2re2_eq]) z hzU').2.2 A
      rwa [slb_e1AlphaRelConn_eq] at h1)
    lam₀ hlam₀

/-! ### Section 4: `lam_q = e1TwoChartBundleTrans`, `e1TwoChartCocycle`, and `OrdinaryClassEquiv` -/

private theorem slb_cocycle_and_class_transfer
    (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (htF_base : ∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamQ : IsHoloLineBundle U_q O_q φ_q lam_q)
    (hLamQ_sl : ∀ a, ∀ z ∈ O_q a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ_q a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam_q a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ_q a lam₀ z).1) (φ_q a (!a) z) /
          (tFactor a lam₀ z * (Γ_q a lam₀ z).2))
    (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ))
    (hU'_def : ∀ a, U' a = {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2})
    (hO'_def : ∀ a b, O' a b = {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b})
    (hAtlas' : IsHoloAtlas 3 U' O' φ_q)
    (hCentral_same_sky : ∀ a ζ,
      AtlasSame O' φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) ∧
      AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ))
    (htF_eq_par1 : ∀ a, ∀ z ∈ U' a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) r,
      tFactor a lam₀ z = e1ParallelFactor1 h E_q Γ_q a lam₀ z)
    (hLamZ_an : AnalyticOnNhd ℂ (e1QuotientLineTrans h E_q φ_q Γ_q) (O' false true))
    (hLamZ_ne : ∀ z ∈ O' false true, e1QuotientLineTrans h E_q φ_q Γ_q z ≠ 0) :
    (∀ a b, ∀ z ∈ O' a b, lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z) ∧
    (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O' false true) →
      (∀ i j, DifferentiableOn ℂ (e1TwoChartCocycle h E_q φ_q Γ_q b i j) (O' i j)) ∧
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        e1TwoChartCocycle h E_q φ_q Γ_q b i l z =
          e1TwoChartCocycle h E_q φ_q Γ_q b i j z +
            lam_q i j z ^ 6 * e1TwoChartCocycle h E_q φ_q Γ_q b j l (φ_q i j z))) ∧
    (∀ β : Bool → Bool → (Fin 3 → ℂ) → ℂ,
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        β i l z = β i j z + lam_q i j z ^ 6 * β j l (φ_q i j z)) →
      ∀ i j, ∀ z ∈ O' i j, β i j z = e1TwoChartCocycle h E_q φ_q Γ_q (β false true) i j z) ∧
    (∀ β₁ β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ,
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        β₁ i l z = β₁ i j z + lam_q i j z ^ 6 * β₁ j l (φ_q i j z)) →
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        β₂ i l z = β₂ i j z + lam_q i j z ^ 6 * β₂ j l (φ_q i j z)) →
      OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) (e1TwoChartBundleTrans h E_q φ_q Γ_q)
        (e1TwoChartCocycle h E_q φ_q Γ_q (β₁ false true))
        (e1TwoChartCocycle h E_q φ_q Γ_q (β₂ false true)) →
      OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β₁ β₂ ∧
      OrdinaryClassEquiv U_q O_q φ_q ℓ_q lam_q β₁ β₂) := by
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  have hU'_mem : ∀ {a z}, z ∈ U' a →
      z ∈ U_q a ∧ ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2 :=
    fun {a z} hz => by rwa [hU'_def a] at hz
  have hO'_mem : ∀ {a b z}, z ∈ O' a b → z ∈ O_q a b ∧ z ∈ U' a ∧ φ_q a b z ∈ U' b :=
    fun {a b z} hz => by rwa [hO'_def a b] at hz
  have hLam_eq_trans : ∀ a b, ∀ z ∈ O' a b,
      lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z := by
    have hFT : ∀ z ∈ O' false true, lam_q false true z = e1QuotientLineTrans h E_q φ_q Γ_q z := by
      intro z hz
      obtain ⟨hzO, hzU', hφU'⟩ := hO'_mem hz
      obtain ⟨hzU, hz_l2⟩ := hU'_mem hzU'
      have hsec_l2 : ‖(WithLp.toLp 2 (Γ_q false 0 z).1 : EuclideanSpace ℂ Index)‖ < r := by
        rw [((hΓSpec false).2.1 z hzU).1]; linarith
      have hsl := hLamQ_sl false z hzO 0 (mem_ball_self (by linarith)) hsec_l2
      rw [Bool.not_false, ((hΓSpec false).2.1 z hzU).1, (htF_base false z hzU).1, one_mul] at hsl
      have hfree_eq : alphaFree true (alphaSection false z).1 = ![z 0, z 1] := by
        ext A; fin_cases A <;> simp [alphaFree, alphaU, alphaSection, alphaMkPoint]
      have hfree_ball : ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) r := by
        rw [mem_ball_zero_iff, ← hfree_eq]
        have h1 := slb_alphaFree_norm_le true (alphaSection false z).1
        have h2 := slb_norm_le_l2 (alphaSection false z).1
        linarith
      rw [hfree_eq, htF_eq_par1 true (φ_q false true z) hφU' ![z 0, z 1] hfree_ball] at hsl
      change lam_q false true z = (z 2)⁻¹ * e1ParallelFactor1 h E_q Γ_q true ![z 0, z 1] (φ_q false true z)
      have hsec2 : (alphaSection false z).2 = z 2 := rfl
      rw [hsl, hsec2, div_eq_inv_mul]
    intro a b z hz
    obtain ⟨hzO, hzU', _⟩ := hO'_mem hz
    cases a <;> cases b
    · simp only [e1TwoChartBundleTrans, ↓reduceIte]; exact hLamQ.2.1 false z (hU'_mem hzU').1
    · simp only [e1TwoChartBundleTrans, Bool.false_eq_true, ↓reduceIte]; exact hFT z hz
    · simp only [e1TwoChartBundleTrans, Bool.true_eq_false, ↓reduceIte]
      have hφ_mem := hAtlas'.2.2.2.2.1 true false hz
      have hcoc := hLamQ.2.2 true false true z hzO (hO'_mem hφ_mem).1
      rw [hLamQ.2.1 true z (hU'_mem hzU').1, hFT _ hφ_mem] at hcoc
      exact eq_inv_of_mul_eq_one_right hcoc
    · simp only [e1TwoChartBundleTrans, ↓reduceIte]; exact hLamQ.2.1 true z (hU'_mem hzU').1
  have hCoc_hol_law : ∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O' false true) →
      (∀ i j, DifferentiableOn ℂ (e1TwoChartCocycle h E_q φ_q Γ_q b i j) (O' i j)) ∧
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        e1TwoChartCocycle h E_q φ_q Γ_q b i l z =
          e1TwoChartCocycle h E_q φ_q Γ_q b i j z +
            lam_q i j z ^ 6 * e1TwoChartCocycle h E_q φ_q Γ_q b j l (φ_q i j z)) := by
    intro b hb
    constructor
    · intro i j
      cases i <;> cases j
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b false false = fun _ => (0 : ℂ) :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]; exact differentiableOn_const (0 : ℂ)
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b false true = b :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]; exact hb
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b true false =
            fun w => -(e1QuotientLineTrans h E_q φ_q Γ_q (φ_q true false w) ^ 6)⁻¹ *
              b (φ_q true false w) :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]
        intro z hz
        have hφ_mem := hAtlas'.2.2.2.2.1 true false hz
        have hφ_diff : DifferentiableAt ℂ (φ_q true false) z :=
          (hAtlas'.2.2.2.1 true false).differentiableAt ((hAtlas'.2.1 true false).1.mem_nhds hz)
        have hlam_diff := (hLamZ_an (φ_q true false z) hφ_mem).differentiableAt
        have hlam_ne := hLamZ_ne (φ_q true false z) hφ_mem
        have hb_diff := hb.differentiableAt ((hAtlas'.2.1 false true).1.mem_nhds hφ_mem)
        have htot : DifferentiableAt ℂ
            (fun w => -(e1QuotientLineTrans h E_q φ_q Γ_q (φ_q true false w) ^ 6)⁻¹ *
              b (φ_q true false w)) z :=
          ((slb_diffAt_pow6 (hlam_diff.comp z hφ_diff)).inv (pow_ne_zero 6 hlam_ne)).neg.mul
            (hb_diff.comp z hφ_diff)
        exact htot.differentiableWithinAt
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b true true = fun _ => (0 : ℂ) :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]; exact differentiableOn_const (0 : ℂ)
    · intro i j l z hij hjl
      rw [hLam_eq_trans i j z hij]
      cases i <;> cases j <;> cases l
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
      · have hφ : φ_q false false z = z := (hAtlas'.2.2.1 false).2 z (hO'_mem hij).2.1
        simp [e1TwoChartCocycle, e1TwoChartBundleTrans, hφ]
      · have hφ_inv : φ_q true false (φ_q false true z) = z := hAtlas'.2.2.2.2.2.1 false true z hij
        have hne : e1QuotientLineTrans h E_q φ_q Γ_q z ≠ 0 := hLamZ_ne z hij
        simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, hφ_inv]
        field_simp [hne]; ring
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
      · simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.true_eq_false, Bool.false_eq_true,
          ↓reduceIte, inv_pow]
        ring
      · have hφ : φ_q true true z = z := (hAtlas'.2.2.1 true).2 z (hO'_mem hij).2.1
        simp [e1TwoChartCocycle, e1TwoChartBundleTrans, hφ]
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
  have hCoc_repr : ∀ β : Bool → Bool → (Fin 3 → ℂ) → ℂ,
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        β i l z = β i j z + lam_q i j z ^ 6 * β j l (φ_q i j z)) →
      ∀ i j, ∀ z ∈ O' i j, β i j z = e1TwoChartCocycle h E_q φ_q Γ_q (β false true) i j z := by
    intro β hβ i j z hz
    have hdiag : ∀ k, ∀ w ∈ O' k k, β k k w = 0 := by
      intro k w hw
      have hφ : φ_q k k w = w := (hAtlas'.2.2.1 k).2 w (hO'_mem hw).2.1
      have h1 := hβ k k k w hw (by rw [hφ]; exact hw)
      rw [hφ, hLamQ.2.1 k w (hU'_mem (hO'_mem hw).2.1).1, one_pow, one_mul] at h1
      linear_combination -h1
    cases i <;> cases j
    · simpa [e1TwoChartCocycle] using hdiag false z hz
    · simp [e1TwoChartCocycle]
    · have hφ_mem := hAtlas'.2.2.2.2.1 true false hz
      have hcoc := hβ true false true z hz hφ_mem
      have hz_tt : z ∈ O' true true := by rw [(hAtlas'.2.2.1 true).1]; exact (hO'_mem hz).2.1
      rw [hdiag true z hz_tt, hLam_eq_trans true false z hz] at hcoc
      simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.true_eq_false, ↓reduceIte,
        inv_pow] at hcoc ⊢
      linear_combination -hcoc
    · simpa [e1TwoChartCocycle] using hdiag true z hz
  refine ⟨hLam_eq_trans, hCoc_hol_law, hCoc_repr, ?_⟩
  intro β₁ β₂ hβ₁ hβ₂ ⟨V, b_ce, hV_nbhd, hb_diff, hcob⟩
  have hEq' : OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β₁ β₂ := by
    refine ⟨V, b_ce, hV_nbhd, hb_diff, fun i j y hy hyV hφyV => ?_⟩
    rw [hCoc_repr β₁ hβ₁ i j y hy, hCoc_repr β₂ hβ₂ i j y hy, hLam_eq_trans i j y hy]
    exact hcob i j y hy hyV hφyV
  refine ⟨hEq', V, b_ce, ?_, hb_diff, fun i j y hy hyV hφyV => ?_⟩
  · refine ⟨fun i => ⟨(hV_nbhd.1 i).1, fun z hz => (hU'_mem ((hV_nbhd.1 i).2 hz)).1⟩, ?_⟩
    rintro p ⟨a, ζ, rfl⟩
    obtain ⟨q, hsame', hqV⟩ := hV_nbhd.2 (e1QuotientSkyLine H_q 0 a ζ) ⟨a, ζ, rfl⟩
    exact ⟨q, slb_atlasSame_trans hAtlasQ (hCentral_same_sky a ζ).2 ⟨(hO'_mem hsame'.1).1, hsame'.2⟩, hqV⟩
  · have hy' : y ∈ O' i j := by rw [hO'_def i j]; exact ⟨hy, (hV_nbhd.1 i).2 hyV, (hV_nbhd.1 j).2 hφyV⟩
    rw [hCoc_repr β₁ hβ₁ i j y hy', hCoc_repr β₂ hβ₂ i j y hy', hLam_eq_trans i j y hy']
    exact hcob i j y hy' hyV hφyV

/-! ### Section 5: Sky-line restriction, `IsOrdinaryPhysicalScale`, `IsOrdinaryObject`, and `OrdinaryComparable` -/

private theorem slb_phys_scale_transfer
    (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ))
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (hU'_open_sub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a)
    (hO'_def : ∀ a b, O' a b = {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b})
    (hAtlas' : IsHoloAtlas 3 U' O' φ_q)
    (hε_pos : 0 < ε)
    (hℓ'_same_Q : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ,
      (e1QuotientSkyLine H_q x a ζ).2 ∈ U' (e1QuotientSkyLine H_q x a ζ).1 ∧
      AtlasSame O_q φ_q (ℓ_q x a ζ) (e1QuotientSkyLine H_q x a ζ))
    (g : MetricField)
    (hg : IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q g) :
    IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q g := by
  classical
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  let ℓ' := e1QuotientSkyLine H_q
  refine ⟨hg.1, ?_⟩
  filter_upwards [hg.2, isOpen_ball.mem_nhds (mem_ball_self hε_pos)] with x hx hx_ball
  rcases hx with ⟨E, m, k, u, hE_iso, ⟨Wm, hWm_nhds, hm_hol⟩, hm_same, hm_emb, hm_mark, hm_cal, hm_root⟩
  have hEV : ∀ᶠ y in 𝓝 (0 : Point), x + E y ∈ ball (0 : Point) ε :=
    (continuousAt_const.add E.continuous.continuousAt).eventually
      (isOpen_ball.mem_nhds (by simpa using hx_ball))
  have hW₁_nhds : {y : Point | y ∈ Wm ∧ x + E y ∈ ball (0 : Point) ε ∧
      ∀ a ζ, ∃ a' ζ', AtlasSame O_q φ_q (m y a ζ) (ℓ_q (x + E y) a' ζ')} ∈ 𝓝 (0 : Point) :=
    Filter.inter_mem hWm_nhds (Filter.inter_mem hEV hm_same)
  obtain ⟨W₁, hW₁_sub, hW₁_open, h0W₁⟩ := _root_.mem_nhds_iff.mp hW₁_nhds
  let m' : Point → Bool → ℂ → Bool × (Fin 3 → ℂ) := fun y a ζ =>
    if (m y a ζ).2 ∈ U' (m y a ζ).1 then m y a ζ
    else (!(m y a ζ).1, φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2)
  have hm'_prop : ∀ y ∈ W₁, ∀ a ζ,
      (m' y a ζ).2 ∈ U' (m' y a ζ).1 ∧
      AtlasSame O_q φ_q (m' y a ζ) (m y a ζ) ∧
      ∃ a' ζ', AtlasSame O' φ_q (m' y a ζ) (ℓ' (x + E y) a' ζ') := by
    intro y hy a ζ
    obtain ⟨_, hyBall, hySame⟩ := hW₁_sub hy
    obtain ⟨a', ζ', hsame_q⟩ := hySame a ζ
    have hsame_ℓ' := hℓ'_same_Q (x + E y) hyBall a' ζ'
    have hsame_pq : AtlasSame O_q φ_q (m y a ζ) (ℓ' (x + E y) a' ζ') :=
      slb_atlasSame_trans hAtlasQ hsame_q hsame_ℓ'.2
    dsimp only [m']
    split_ifs with hmem
    · refine ⟨hmem, slb_atlasSame_refl hAtlasQ ((hU'_open_sub _).2 hmem), a', ζ',
        by rw [hO'_def]; exact ⟨hsame_pq.1, hmem, by rw [hsame_pq.2]; exact hsame_ℓ'.1⟩, hsame_pq.2⟩
    · have hne : (ℓ' (x + E y) a' ζ').1 = !(m y a ζ).1 := by
        apply slb_bool_ne
        intro heq
        have hcoord : (m y a ζ).2 = (ℓ' (x + E y) a' ζ').2 := by
          have h2 := hsame_pq.2
          rw [← heq, (hAtlasQ.2.2.1 (m y a ζ).1).2 _ ((hAtlasQ.2.1 _ _).2 hsame_pq.1)] at h2
          exact h2
        exact hmem (by rw [hcoord, heq]; exact hsame_ℓ'.1)
      have hO_pq : (m y a ζ).2 ∈ O_q (m y a ζ).1 (!(m y a ζ).1) := by rw [← hne]; exact hsame_pq.1
      have hφ_eq : φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2 = (ℓ' (x + E y) a' ζ').2 := by
        rw [← hne]; exact hsame_pq.2
      have hU'_val : φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2 ∈ U' (!(m y a ζ).1) := by
        rw [hφ_eq, ← hne]; exact hsame_ℓ'.1
      refine ⟨hU'_val, ⟨hAtlasQ.2.2.2.2.1 _ _ hO_pq, hAtlasQ.2.2.2.2.2.1 _ _ _ hO_pq⟩, a', ζ', ?_⟩
      have hself : (!(m y a ζ).1, φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2) =
          ℓ' (x + E y) a' ζ' := Prod.ext hne.symm hφ_eq
      rw [hself]
      exact slb_atlasSame_refl hAtlas' hsame_ℓ'.1
  have hm'_loc : ∀ (a : Bool) (y₀ : Point) (ζ₀ : ℂ) (j : Bool),
      y₀ ∈ W₁ → AtlasInChart O' (m' y₀ a ζ₀) j →
      (∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀),
        y.1 ∈ W₁ ∧ AtlasInChart O' (m' y.1 a y.2) j ∧
        atlasCoord φ_q (m' y.1 a y.2) j = atlasCoord φ_q (m y.1 a y.2) j) ∧
      IsAtlasHolAt O' φ_q (fun y : Point × ℂ => m' y.1 a y.2) (y₀, ζ₀) j := by
    intro a y₀ ζ₀ j hy₀ hj'
    have hp0 := hm'_prop y₀ hy₀ a ζ₀
    have hj'_mem : (m' y₀ a ζ₀).2 ∈ O_q (m' y₀ a ζ₀).1 j ∧ (m' y₀ a ζ₀).2 ∈ U' (m' y₀ a ζ₀).1 ∧
        φ_q (m' y₀ a ζ₀).1 j (m' y₀ a ζ₀).2 ∈ U' j := by
      change (m' y₀ a ζ₀).2 ∈ O' (m' y₀ a ζ₀).1 j at hj'; rwa [hO'_def] at hj'
    have hjQ := slb_atlasSame_inChart hAtlasQ hp0.2.1 hj'_mem.1
    obtain ⟨j₀, hj₀⟩ := hm_hol a (y₀, ζ₀) ⟨(hW₁_sub hy₀).1, trivial⟩
    have hm_hol_j := slb_isAtlasHolAt_change_chart hAtlasQ hj₀ hjQ.1
    have hcoord_U' : atlasCoord φ_q (m y₀ a ζ₀) j ∈ U' j := by rw [hjQ.2]; exact hj'_mem.2.2
    have hmem_U' : ∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀), atlasCoord φ_q (m y.1 a y.2) j ∈ U' j :=
      hm_hol_j.2.continuousAt.eventually ((hU'_open_sub j).1.mem_nhds hcoord_U')
    have hW₁_ev : ∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀), y.1 ∈ W₁ :=
      continuous_fst.continuousAt.eventually (hW₁_open.mem_nhds hy₀)
    have hev : ∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀),
        y.1 ∈ W₁ ∧ AtlasInChart O' (m' y.1 a y.2) j ∧
        atlasCoord φ_q (m' y.1 a y.2) j = atlasCoord φ_q (m y.1 a y.2) j := by
      filter_upwards [hW₁_ev, hm_hol_j.1, hmem_U'] with y hyW₁ hyQ hyU'
      have hpy := hm'_prop y.1 hyW₁ a y.2
      have htr := slb_atlasSame_inChart hAtlasQ (slb_atlasSame_symm hAtlasQ hpy.2.1) hyQ
      refine ⟨hyW₁, ?_, htr.2⟩
      change (m' y.1 a y.2).2 ∈ O' (m' y.1 a y.2).1 j
      rw [hO'_def]
      refine ⟨htr.1, hpy.1, ?_⟩
      change atlasCoord φ_q (m' y.1 a y.2) j ∈ U' j
      rw [htr.2]; exact hyU'
    exact ⟨hev, hev.mono fun _ h => h.2.1,
      hm_hol_j.2.congr_of_eventuallyEq (hev.mono fun _ h => h.2.2)⟩
  have hm'_in_to_Q : ∀ a ζ j, AtlasInChart O' (m' 0 a ζ) j →
      AtlasInChart O_q (m 0 a ζ) j ∧ atlasCoord φ_q (m' 0 a ζ) j = atlasCoord φ_q (m 0 a ζ) j := by
    intro a ζ j hj'
    have hj'_q : (m' 0 a ζ).2 ∈ O_q (m' 0 a ζ).1 j := by
      change (m' 0 a ζ).2 ∈ O' (m' 0 a ζ).1 j at hj'; rw [hO'_def] at hj'; exact hj'.1
    have h1 := slb_atlasSame_inChart hAtlasQ (hm'_prop 0 h0W₁ a ζ).2.1 hj'_q
    exact ⟨h1.1, h1.2.symm⟩
  have hm'_vel : ∀ a ζ j, AtlasInChart O' (m' 0 a ζ) j →
      curveVel φ_q (m' 0) a ζ j = curveVel φ_q (m 0) a ζ j := by
    intro a ζ j hj'
    have hev := (hm'_loc a 0 ζ j h0W₁ hj').1
    have hcont : ContinuousAt (fun ζ' : ℂ => ((0 : Point), ζ')) ζ :=
      continuousAt_const.prodMk continuousAt_id
    have heq : (fun ζ' : ℂ => atlasCoord φ_q (m' 0 a ζ') j) =ᶠ[𝓝 ζ]
        fun ζ' : ℂ => atlasCoord φ_q (m 0 a ζ') j :=
      (hcont.eventually hev).mono fun _ h => h.2.2
    exact heq.deriv_eq
  have hm'_var : ∀ (v : Point) a ζ j, AtlasInChart O' (m' 0 a ζ) j →
      deriv (fun s : ℂ => atlasCoord φ_q (m' (s • v) a ζ) j) 0 =
        deriv (fun s : ℂ => atlasCoord φ_q (m (s • v) a ζ) j) 0 := by
    intro v a ζ j hj'
    have hev := (hm'_loc a 0 ζ j h0W₁ hj').1
    have hcont : ContinuousAt (fun s : ℂ => (s • v, ζ)) 0 :=
      (continuousAt_id.smul continuousAt_const).prodMk continuousAt_const
    have h0 : ((0 : ℂ) • v, ζ) = ((0 : Point), ζ) := by simp
    rw [← h0] at hev
    have heq : (fun s : ℂ => atlasCoord φ_q (m' (s • v) a ζ) j) =ᶠ[𝓝 0]
        fun s : ℂ => atlasCoord φ_q (m (s • v) a ζ) j :=
      (hcont.eventually hev).mono fun _ h => h.2.2
    exact heq.deriv_eq
  refine ⟨E, m', k, u, hE_iso, ⟨W₁, hW₁_open.mem_nhds h0W₁, fun a ⟨y₀, ζ₀⟩ ⟨hy₀, _⟩ => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hj : AtlasInChart O' (m' y₀ a ζ₀) (m' y₀ a ζ₀).1 := by
      change (m' y₀ a ζ₀).2 ∈ O' (m' y₀ a ζ₀).1 (m' y₀ a ζ₀).1
      rw [(hAtlas'.2.2.1 _).1]; exact (hm'_prop y₀ hy₀ a ζ₀).1
    exact ⟨(m' y₀ a ζ₀).1, (hm'_loc a y₀ ζ₀ _ hy₀ hj).2⟩
  · filter_upwards [hW₁_open.mem_nhds h0W₁] with y hy a ζ
    exact (hm'_prop y hy a ζ).2.2
  · refine ⟨?_, ?_, ?_⟩
    · intro a ζ a' ζ' hp1
      have hp := hm'_prop 0 h0W₁ a ζ
      have hq := hm'_prop 0 h0W₁ a' ζ'
      have htr := slb_atlasSame_trans hAtlasQ hp.2.1 (slb_atlasSame_trans hAtlasQ
        (hm_emb.1 a ζ a' ζ' hp1) (slb_atlasSame_symm hAtlasQ hq.2.1))
      exact ⟨by rw [hO'_def]; exact ⟨htr.1, hp.1, by rw [htr.2]; exact hq.1⟩, htr.2⟩
    · intro a ζ a' ζ' hsame'
      have hp := hm'_prop 0 h0W₁ a ζ
      have hq := hm'_prop 0 h0W₁ a' ζ'
      have hsame_q : AtlasSame O_q φ_q (m' 0 a ζ) (m' 0 a' ζ') :=
        ⟨by have h1 := hsame'.1; rw [hO'_def] at h1; exact h1.1, hsame'.2⟩
      exact hm_emb.2.1 a ζ a' ζ' (slb_atlasSame_trans hAtlasQ
        (slb_atlasSame_symm hAtlasQ hp.2.1) (slb_atlasSame_trans hAtlasQ hsame_q hq.2.1))
    · intro a ζ j hj
      rw [hm'_vel a ζ j hj]; exact hm_emb.2.2 a ζ j (hm'_in_to_Q a ζ j hj).1
  · refine ⟨fun A => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun a j => (hm_mark.1 A).1 a j |>.mono fun ζ hζ => (hm'_in_to_Q a ζ j hζ).1
    · intro a ζ i j hi hj
      have hiQ := hm'_in_to_Q a ζ i hi
      rw [hiQ.2]; exact (hm_mark.1 A).2.1 a ζ i j hiQ.1 (hm'_in_to_Q a ζ j hj).1
    · intro ζ j hζ0 hF hT
      exact (hm_mark.1 A).2.2 ζ j hζ0 (hm'_in_to_Q false ζ j hF).1 (hm'_in_to_Q true ζ⁻¹ j hT).1
    · intro a ζ j hj; rw [hm'_vel a ζ j hj]; exact hm_mark.2.1 a ζ j (hm'_in_to_Q a ζ j hj).1
    · intro v a ζ j hj
      rw [hm'_var v a ζ j hj, hm'_vel a ζ j hj]
      exact hm_mark.2.2 v a ζ j (hm'_in_to_Q a ζ j hj).1
  · refine ⟨fun a j => (hm_cal.1 a j).mono fun ζ hζ => (hm'_in_to_Q a ζ j hζ).1, ?_, ?_, ?_, ?_⟩
    · intro a ζ i j hi hj
      have hiQ := hm'_in_to_Q a ζ i hi
      rw [hiQ.2]; exact hm_cal.2.1 a ζ i j hiQ.1 (hm'_in_to_Q a ζ j hj).1
    · intro ζ j hζ0 hF hT
      exact hm_cal.2.2.1 ζ j hζ0 (hm'_in_to_Q false ζ j hF).1 (hm'_in_to_Q true ζ⁻¹ j hT).1
    · exact fun a ζ j hj => hm_cal.2.2.2.1 a ζ j (hm'_in_to_Q a ζ j hj).1
    · intro a ζ j hj
      have hjQ := hm'_in_to_Q a ζ j hj
      rw [hjQ.2, hm'_vel a ζ j hj]; exact hm_cal.2.2.2.2 a ζ j hjQ.1
  · intro a ζ j hj
    have hjQ := hm'_in_to_Q a ζ j hj
    rw [hjQ.2, hm'_vel a ζ j hj]; exact hm_root a ζ j hjQ.1

private theorem slb_restrict_ordinary_object
    (hCompEquiv : T_2_3_ordinary_comparable_equiv)
    (Λ : ℂ) (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ))
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (hU'_def : U' = fun a => {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2})
    (hO'_def : O' = fun a b => {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b})
    (hU'_open_sub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a)
    (hAtlas' : IsHoloAtlas 3 U' O' φ_q)
    (hCentral_same_sky : ∀ a ζ,
      AtlasSame O' φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) ∧
      AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ))
    (hE2 : IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q)
    (κ_q : Bool → ℂ → Bool → ℂ) (β₀ β' : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hObj : IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q)
    (hPhys : IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h)
    (hβ'_diff : ∀ i j, DifferentiableOn ℂ (β' i j) (O' i j))
    (hβ'_coc : ∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
      β' i l z = β' i j z + lam_q i j z ^ 6 * β' j l (φ_q i j z)) :
    IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q ∧
    IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q h ∧
    (OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β' β₀ →
      OrdinaryComparable U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q
        U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q ∧
      OrdinaryComparable U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q
        U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q) := by
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨rH, hr_lt_rH, _, hHSpec⟩ := hSLQ.2.2.2.2.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  have hOvlSpec := hSLQ.2.2.2.2.2.2.2.2.1
  have hℓHol := hSLQ.2.2.2.2.2.2.2.2.2.1
  have hℓHit := hSLQ.2.2.2.2.2.2.2.2.2.2.1
  have hℓEmb := hSLQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hCentralH := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO_crit := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hε_pos : 0 < ε := hE2.2.1
  have hε_lt : ε < r / 2 := hE2.2.2.1
  have hH_U' : ∀ a, ∀ x ∈ ball (0 : Point) ε, ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ), H_q a (x, ζ) ∈ U' a :=
    fun a x hx ζ hζ => (hE2.2.2.2.2.2.2.2.2.1 a x hx ζ hζ).1
  have hO'_sub : ∀ a b, O' a b ⊆ O_q a b := fun a b z hz => by rw [hO'_def] at hz; exact hz.1
  let ℓ' := e1QuotientSkyLine H_q
  have hℓ'_same_Q : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ,
      (ℓ' x a ζ).2 ∈ U' (ℓ' x a ζ).1 ∧ AtlasSame O_q φ_q (ℓ_q x a ζ) (ℓ' x a ζ) := by
    intro x hx a ζ
    have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x
      have h2 := mem_ball_zero_iff.mp hx; linarith
    dsimp only [ℓ', e1QuotientSkyLine]
    split_ifs with hle
    · have hζ_lt : ‖ζ‖ < 4 / 3 := by linarith
      have hHit := hℓHit x a ζ hx_l2 hζ_lt
      exact ⟨hH_U' a x hx ζ (mem_ball_zero_iff.mpr hζ_lt), hHit.2.1, hHit.2.2⟩
    · have hgt : 1 < ‖ζ‖ := not_le.mp hle
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
      have hHit := hℓHit x (!a) ζ⁻¹ hx_l2 hinv_lt
      have hp1 : P1Same a ζ (!a) ζ⁻¹ := Or.inr ⟨by cases a <;> decide, hζ0, rfl⟩
      have h1 := ((hℓEmb x hx_l2).1 a ζ (!a) ζ⁻¹).1 hp1
      exact ⟨hH_U' (!a) x hx ζ⁻¹ (mem_ball_zero_iff.mpr hinv_lt),
        slb_atlasSame_trans hAtlasQ h1 ⟨hHit.2.1, hHit.2.2⟩⟩
  have hℓ'_inChart_to_Q : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ j,
      AtlasInChart O' (ℓ' x a ζ) j →
      AtlasInChart O_q (ℓ_q x a ζ) j ∧
      atlasCoord φ_q (ℓ' x a ζ) j = atlasCoord φ_q (ℓ_q x a ζ) j := by
    intro x hx a ζ j hj
    have h1 := slb_atlasSame_inChart hAtlasQ
      (slb_atlasSame_symm hAtlasQ (hℓ'_same_Q x hx a ζ).2) (hO'_sub _ _ hj)
    exact ⟨h1.1, h1.2.symm⟩
  have hℓ'_inChart0_iff : ∀ a ζ j,
      AtlasInChart O' (ℓ' 0 a ζ) j ↔ AtlasInChart O_q (ℓ_q 0 a ζ) j := by
    intro a ζ j
    constructor
    · exact fun hj => (hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ j hj).1
    · intro hjQ
      have hsame0 := (hℓ'_same_Q 0 (mem_ball_self hε_pos) a ζ).2
      have hU'0 := (hℓ'_same_Q 0 (mem_ball_self hε_pos) a ζ).1
      have h1 := (slb_atlasSame_inChart hAtlasQ hsame0 hjQ).1
      change (ℓ' 0 a ζ).2 ∈ O' (ℓ' 0 a ζ).1 j
      rw [hO'_def]
      refine ⟨h1, hU'0, ?_⟩
      set q := ℓ' 0 a ζ
      by_cases hch : q.1 = j
      · subst hch; rw [(hAtlasQ.2.2.1 q.1).2 q.2 ((hU'_open_sub _).2 hU'0)]; exact hU'0
      · have hne : j = !q.1 := slb_bool_ne hch
        subst hne
        have hsec0 : (alphaSection q.1 q.2).1 = 0 := by
          dsimp only [q, ℓ', e1QuotientSkyLine]
          split_ifs with hle
          · rw [(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1]
            exact slb_alphaSection_zero_fst a ζ
          · have hgt : 1 < ‖ζ‖ := not_le.mp hle
            have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
              rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
            rw [(hCentralH (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1]
            exact slb_alphaSection_zero_fst (!a) ζ⁻¹
        have hOvl := (hOvlSpec q.1 q.2 h1).1 0 (mem_ball_self (by linarith))
          (by rw [((hΓSpec q.1).2.1 q.2 ((hU'_open_sub _).2 hU'0)).1, hsec0]; simpa using hr_pos)
        rw [((hΓSpec q.1).2.1 q.2 ((hU'_open_sub _).2 hU'0)).1] at hOvl
        have hφ_eq : φ_q q.1 (!q.1) q.2 = ![0, 0, (alphaSection q.1 q.2).2⁻¹] := by
          rw [← hOvl.2.2]; dsimp only [alphaChartSwap]; rw [hsec0, (hCentralH (!q.1) _ hOvl.2.1).1]
        rw [hU'_def]
        refine ⟨(hAtlasQ.2.1 (!q.1) q.1).2 (hAtlasQ.2.2.2.2.1 q.1 (!q.1) h1), ?_⟩
        rw [hφ_eq, slb_alphaSection_zero_fst]; simpa using half_pos hr_pos
  have hℓ'_hol_loc : ∀ (a : Bool) (x₀ : Point) (ζ₀ : ℂ) (j : Bool),
      x₀ ∈ ball (0 : Point) ε → AtlasInChart O' (ℓ' x₀ a ζ₀) j →
      (∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀),
        y.1 ∈ ball (0 : Point) ε ∧ AtlasInChart O' (ℓ' y.1 a y.2) j ∧
        atlasCoord φ_q (ℓ' y.1 a y.2) j = atlasCoord φ_q (ℓ_q y.1 a y.2) j) ∧
      IsAtlasHolAt O' φ_q (fun y : Point × ℂ => ℓ' y.1 a y.2) (x₀, ζ₀) j := by
    intro a x₀ ζ₀ j hx₀ hj'
    have hx₀_l2 : ‖(WithLp.toLp 2 x₀ : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x₀
      have h2 := mem_ball_zero_iff.mp hx₀; linarith
    have hjQ := hℓ'_inChart_to_Q x₀ hx₀ a ζ₀ j hj'
    obtain ⟨j₀, hj₀⟩ := hℓHol a (x₀, ζ₀) ⟨hx₀_l2, trivial⟩
    have hℓq_hol_j := slb_isAtlasHolAt_change_chart hAtlasQ hj₀ hjQ.1
    have hcoord_U' : atlasCoord φ_q (ℓ_q x₀ a ζ₀) j ∈ U' j := by
      rw [← hjQ.2]; change (ℓ' x₀ a ζ₀).2 ∈ O' (ℓ' x₀ a ζ₀).1 j at hj'; rw [hO'_def] at hj'; exact hj'.2.2
    have hmem_U' : ∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀), atlasCoord φ_q (ℓ_q y.1 a y.2) j ∈ U' j :=
      hℓq_hol_j.2.continuousAt.eventually ((hU'_open_sub j).1.mem_nhds hcoord_U')
    have hball_ev : ∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀), y.1 ∈ ball (0 : Point) ε :=
      continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hx₀)
    have hev : ∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀),
        y.1 ∈ ball (0 : Point) ε ∧ AtlasInChart O' (ℓ' y.1 a y.2) j ∧
        atlasCoord φ_q (ℓ' y.1 a y.2) j = atlasCoord φ_q (ℓ_q y.1 a y.2) j := by
      filter_upwards [hball_ev, hℓq_hol_j.1, hmem_U'] with y hy_ball hyQ hyU'
      have hsame := (hℓ'_same_Q y.1 hy_ball a y.2).2
      have hU'y := (hℓ'_same_Q y.1 hy_ball a y.2).1
      have htr := slb_atlasSame_inChart hAtlasQ hsame hyQ
      refine ⟨hy_ball, ?_, htr.2⟩
      change (ℓ' y.1 a y.2).2 ∈ O' (ℓ' y.1 a y.2).1 j
      rw [hO'_def]; refine ⟨htr.1, hU'y, ?_⟩
      change atlasCoord φ_q (ℓ' y.1 a y.2) j ∈ U' j
      rw [htr.2]; exact hyU'
    exact ⟨hev, hev.mono fun _ h => h.2.1,
      hℓq_hol_j.2.congr_of_eventuallyEq (hev.mono fun _ h => h.2.2)⟩
  have hℓ'_curveVel_eq : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ j, AtlasInChart O' (ℓ' x a ζ) j →
      curveVel φ_q (ℓ' x) a ζ j = curveVel φ_q (ℓ_q x) a ζ j := by
    intro x hx a ζ j hj
    have hcont : ContinuousAt (fun ζ' : ℂ => (x, ζ')) ζ := continuousAt_const.prodMk continuousAt_id
    have heq : (fun ζ' : ℂ => atlasCoord φ_q (ℓ' x a ζ') j) =ᶠ[𝓝 ζ]
        fun ζ' : ℂ => atlasCoord φ_q (ℓ_q x a ζ') j :=
      (hcont.eventually (hℓ'_hol_loc a x ζ j hx hj).1).mono fun _ h => h.2.2
    exact heq.deriv_eq
  have hℓ'_var_eq : ∀ x ∈ ball (0 : Point) ε, ∀ (v : Point) a ζ j, AtlasInChart O' (ℓ' x a ζ) j →
      deriv (fun s : ℂ => atlasCoord φ_q (ℓ' (x + s • v) a ζ) j) 0 =
        deriv (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j) 0 := by
    intro x hx v a ζ j hj
    have hev := (hℓ'_hol_loc a x ζ j hx hj).1
    have hcont : ContinuousAt (fun s : ℂ => (x + s • v, ζ)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    have h0 : (x + (0 : ℂ) • v, ζ) = (x, ζ) := by simp
    rw [← h0] at hev
    have heq : (fun s : ℂ => atlasCoord φ_q (ℓ' (x + s • v) a ζ) j) =ᶠ[𝓝 0]
        fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j :=
      (hcont.eventually hev).mono fun _ h => h.2.2
    exact heq.deriv_eq
  have hD := hObj.1.1
  obtain ⟨u_mark, hu_mark, hu_root⟩ := hObj.1.2
  obtain ⟨g_lbl, hg_phys, hg_lam⟩ := hObj.2
  have hLam' : IsHoloLineBundle U' O' φ_q lam_q :=
    ⟨fun i j => (hD.2.1.1 i j).mono (hO'_sub i j),
     fun i z hz => hD.2.1.2.1 i z ((hU'_open_sub i).2 hz),
     fun i j l z hij hjl => hD.2.1.2.2 i j l z (hO'_sub _ _ hij) (hO'_sub _ _ hjl)⟩
  have hObj' : IsOrdinaryObject Λ U' O' φ_q ℓ' lam_q aK_q τ_q β' κ_q := by
    refine ⟨⟨⟨hAtlas', hLam',
      ⟨ball (0 : Point) ε, isOpen_ball.mem_nhds (mem_ball_self hε_pos), fun a ⟨x₀, ζ₀⟩ ⟨hx₀, _⟩ => by
        have hj : AtlasInChart O' (ℓ' x₀ a ζ₀) (ℓ' x₀ a ζ₀).1 := by
          change (ℓ' x₀ a ζ₀).2 ∈ O' (ℓ' x₀ a ζ₀).1 (ℓ' x₀ a ζ₀).1
          rw [(hAtlas'.2.2.1 _).1]; exact (hℓ'_same_Q x₀ hx₀ a ζ₀).1
        exact ⟨(ℓ' x₀ a ζ₀).1, (hℓ'_hol_loc a x₀ ζ₀ _ hx₀ hj).2⟩⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, hβ'_diff, hβ'_coc, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨u_mark, ?_, ?_⟩⟩,
      ⟨g_lbl, slb_phys_scale_transfer h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q lam_q aK_q τ_q
        U' O' hSLQ hU'_open_sub (fun a b => by rw [hO'_def]) hAtlas' hε_pos hℓ'_same_Q g_lbl hg_phys,
       hg_lam⟩⟩
    · filter_upwards [hD.2.2.2.1, isOpen_ball.mem_nhds (mem_ball_self hε_pos)] with x hx hx_ball
      rcases hx with ⟨hEmbQ, hInjQ, hSurjQ⟩
      have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
        have h1 := slb_l2_le_two_norm x
        have h2 := mem_ball_zero_iff.mp hx_ball; linarith
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro a ζ a' ζ' hp1
        have hP := hℓ'_same_Q x hx_ball a ζ
        have hQ := hℓ'_same_Q x hx_ball a' ζ'
        have htr := slb_atlasSame_trans hAtlasQ (slb_atlasSame_symm hAtlasQ hP.2)
          (slb_atlasSame_trans hAtlasQ (hEmbQ.1 a ζ a' ζ' hp1) hQ.2)
        exact ⟨by rw [hO'_def]; exact ⟨htr.1, hP.1, by rw [htr.2]; exact hQ.1⟩, htr.2⟩
      · intro a ζ a' ζ' hsame'
        have hP := hℓ'_same_Q x hx_ball a ζ
        have hQ := hℓ'_same_Q x hx_ball a' ζ'
        exact hEmbQ.2.1 a ζ a' ζ' (slb_atlasSame_trans hAtlasQ hP.2
          (slb_atlasSame_trans hAtlasQ ⟨hO'_sub _ _ hsame'.1, hsame'.2⟩
            (slb_atlasSame_symm hAtlasQ hQ.2)))
      · intro a ζ j hj
        rw [hℓ'_curveVel_eq x hx_ball a ζ j hj]
        exact hEmbQ.2.2 a ζ j (hℓ'_inChart_to_Q x hx_ball a ζ j hj).1
      · intro v hv
        refine hInjQ v fun a ζ j hjQ => ?_
        let i := (ℓ' x a ζ).1
        have hi' : AtlasInChart O' (ℓ' x a ζ) i := by
          change (ℓ' x a ζ).2 ∈ O' i i
          rw [(hAtlas'.2.2.1 i).1]; exact (hℓ'_same_Q x hx_ball a ζ).1
        obtain ⟨t, ht⟩ := hv a ζ i hi'
        rw [hℓ'_var_eq x hx_ball v a ζ i hi', hℓ'_curveVel_eq x hx_ball a ζ i hi'] at ht
        have hiQ := (hℓ'_inChart_to_Q x hx_ball a ζ i hi').1
        have htr_ij := slb_atlasInChart_transition hAtlasQ hiQ hjQ
        obtain ⟨j₀, hj₀⟩ := hℓHol a (x, ζ) ⟨hx_l2, trivial⟩
        have hhol_i := slb_isAtlasHolAt_change_chart hAtlasQ hj₀ hiQ
        have hφ_diff : DifferentiableAt ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i) :=
          (hAtlasQ.2.2.2.1 i j).differentiableAt ((hAtlasQ.2.1 i j).1.mem_nhds htr_ij.1)
        have hev_coord : ∀ᶠ y : Point × ℂ in 𝓝 (x, ζ),
            atlasCoord φ_q (ℓ_q y.1 a y.2) j = φ_q i j (atlasCoord φ_q (ℓ_q y.1 a y.2) i) := by
          have hmem := hhol_i.2.continuousAt.eventually ((hAtlasQ.2.1 i j).1.mem_nhds htr_ij.1)
          filter_upwards [hhol_i.1, hmem] with y hyi hyij
          exact (hAtlasQ.2.2.2.2.2.2.1 (ℓ_q y.1 a y.2).1 i j (ℓ_q y.1 a y.2).2 hyi hyij).2.symm
        have hvar_j : deriv (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j) 0 =
            fderiv ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)
              (deriv (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) i) 0) := by
          have hcont : ContinuousAt (fun s : ℂ => (x + s • v, ζ)) 0 :=
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
          have h0 : (x + (0 : ℂ) • v, ζ) = (x, ζ) := by simp
          have hev_s : (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j) =ᶠ[𝓝 0]
              fun s : ℂ => φ_q i j (atlasCoord φ_q (ℓ_q (x + s • v) a ζ) i) := by
            rw [← h0] at hev_coord; exact hcont.eventually hev_coord
          have hpath : DifferentiableAt ℂ (fun s : ℂ => (x + s • v, ζ)) (0 : ℂ) :=
            ((differentiableAt_const x).add
              (differentiableAt_id.smul_const v)).prodMk (differentiableAt_const ζ)
          have hdiff_s : DifferentiableAt ℂ (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) i) 0 :=
            DifferentiableAt.comp
              (g := fun y : Point × ℂ => atlasCoord φ_q (ℓ_q y.1 a y.2) i)
              (0 : ℂ) (h0 ▸ hhol_i.2) hpath
          rw [hev_s.deriv_eq]
          have hφ0 : HasFDerivAt (φ_q i j) (fderiv ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i))
              (atlasCoord φ_q (ℓ_q (x + (0 : ℂ) • v) a ζ) i) := by
            simpa using hφ_diff.hasFDerivAt
          exact (hφ0.comp_hasDerivAt 0 hdiff_s.hasDerivAt).deriv
        have hvel_j : curveVel φ_q (ℓ_q x) a ζ j =
            fderiv ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i) (curveVel φ_q (ℓ_q x) a ζ i) := by
          have hcont : ContinuousAt (fun ζ' : ℂ => (x, ζ')) ζ :=
            continuousAt_const.prodMk continuousAt_id
          have hev_z : (fun ζ' : ℂ => atlasCoord φ_q (ℓ_q x a ζ') j) =ᶠ[𝓝 ζ]
              fun ζ' : ℂ => φ_q i j (atlasCoord φ_q (ℓ_q x a ζ') i) := hcont.eventually hev_coord
          have hdiff_z : DifferentiableAt ℂ (fun ζ' : ℂ => atlasCoord φ_q (ℓ_q x a ζ') i) ζ :=
            hhol_i.2.comp ζ ((differentiableAt_const x).prodMk differentiableAt_id)
          unfold curveVel
          rw [hev_z.deriv_eq]
          exact (hφ_diff.hasFDerivAt.comp_hasDerivAt ζ hdiff_z.hasDerivAt).deriv
        exact ⟨t, by rw [hvar_j, hvel_j, ht, map_smul]⟩
      · intro u hu
        let u_ext : Bool → ℂ → Bool → (Fin 3 → ℂ) := fun a ζ j =>
          (transJac (φ_q (ℓ' x a ζ).1 j) (ℓ' x a ζ).2).mulVec (u a ζ (ℓ' x a ζ).1)
        have htransJac_mul : ∀ i j k (y : Fin 3 → ℂ), y ∈ O_q i j → φ_q i j y ∈ O_q j k →
            transJac (φ_q j k) (φ_q i j y) * transJac (φ_q i j) y = transJac (φ_q i k) y := by
          intro i j k y hij hjk
          have hφ1 : DifferentiableAt ℂ (φ_q i j) y :=
            (hAtlasQ.2.2.2.1 i j).differentiableAt ((hAtlasQ.2.1 i j).1.mem_nhds hij)
          have hφ2 : DifferentiableAt ℂ (φ_q j k) (φ_q i j y) :=
            (hAtlasQ.2.2.2.1 j k).differentiableAt ((hAtlasQ.2.1 j k).1.mem_nhds hjk)
          have hev : (φ_q j k ∘ φ_q i j) =ᶠ[𝓝 y] φ_q i k := by
            filter_upwards [(hAtlasQ.2.1 i j).1.mem_nhds hij,
              hφ1.continuousAt.eventually ((hAtlasQ.2.1 j k).1.mem_nhds hjk)] with w hw1 hw2
            exact (hAtlasQ.2.2.2.2.2.2.1 i j k w hw1 hw2).2
          have hfd := (hφ2.hasFDerivAt.comp y hφ1.hasFDerivAt).fderiv
          rw [hev.fderiv_eq] at hfd
          unfold transJac; rw [← LinearMap.toMatrix'_comp]; congr 1
          refine LinearMap.ext fun v => ?_
          simpa using congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) hfd.symm
        have hu_ext_eq : ∀ a ζ j, AtlasInChart O' (ℓ' x a ζ) j → u_ext a ζ j = u a ζ j := by
          intro a ζ j hj
          have hi : AtlasInChart O' (ℓ' x a ζ) (ℓ' x a ζ).1 := by
            change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 (ℓ' x a ζ).1
            rw [(hAtlas'.2.2.1 _).1]; exact (hℓ'_same_Q x hx_ball a ζ).1
          have hcoord : atlasCoord φ_q (ℓ' x a ζ) (ℓ' x a ζ).1 = (ℓ' x a ζ).2 :=
            (hAtlas'.2.2.1 _).2 _ (hℓ'_same_Q x hx_ball a ζ).1
          have h1 := hu.2.1 a ζ (ℓ' x a ζ).1 j hi hj
          rw [hcoord] at h1; exact h1.symm
        have hu_ext_trans : ∀ a ζ i j, AtlasInChart O_q (ℓ_q x a ζ) i →
            AtlasInChart O_q (ℓ_q x a ζ) j →
            u_ext a ζ j = (transJac (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)).mulVec (u_ext a ζ i) := by
          intro a ζ i j hiQ hjQ
          have hsame := (hℓ'_same_Q x hx_ball a ζ).2
          have hi := slb_atlasSame_inChart hAtlasQ hsame hiQ
          have hj := slb_atlasSame_inChart hAtlasQ hsame hjQ
          have hij := slb_atlasInChart_transition hAtlasQ hi.1 hj.1
          dsimp only [u_ext]
          rw [Matrix.mulVec_mulVec, ← hi.2]
          change _ = (transJac (φ_q i j) (φ_q (ℓ' x a ζ).1 i (ℓ' x a ζ).2) *
            transJac (φ_q (ℓ' x a ζ).1 i) (ℓ' x a ζ).2).mulVec (u a ζ (ℓ' x a ζ).1)
          rw [htransJac_mul (ℓ' x a ζ).1 i j (ℓ' x a ζ).2 hi.1 hij.1]
        have hu_ext_sec : IsCurveVecSection O_q φ_q (fun i j => transJac (φ_q i j)) (ℓ_q x) 0 u_ext := by
          refine ⟨?_, hu_ext_trans, ?_⟩
          · intro a j ζ₀ hζ₀
            have hchoose : ∃ i : Bool, (∀ᶠ ζ in 𝓝 ζ₀, AtlasInChart O' (ℓ' x a ζ) i) ∧
                AtlasInChart O_q (ℓ_q x a ζ₀) i := by
              by_cases hle : ‖ζ₀‖ ≤ 1
              · refine ⟨a, ?_, (hℓHit x a ζ₀ hx_l2 (by linarith)).2.1⟩
                filter_upwards [isOpen_ball.mem_nhds (show ζ₀ ∈ ball (0 : ℂ) (4 / 3 : ℝ) by
                  rw [mem_ball_zero_iff]; linarith)] with ζ hζ
                have hH := hH_U' a x hx_ball ζ hζ
                by_cases h1 : ‖ζ‖ ≤ 1
                · change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 a
                  dsimp only [ℓ', e1QuotientSkyLine]; simp only [h1, ↓reduceIte]
                  rw [(hAtlas'.2.2.1 a).1]; exact hH
                · have hgt : 1 < ‖ζ‖ := not_le.mp h1
                  have hhi : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
                  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
                  have hζinv : ‖ζ⁻¹‖ < 4 / 3 := by
                    rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
                  have hT := hH_U' (!a) x hx_ball ζ⁻¹ (mem_ball_zero_iff.mpr hζinv)
                  have hcrit := hO_crit (!a) (x, ζ⁻¹) hx_l2
                    (by rw [mem_ball_zero_iff]; linarith) (inv_ne_zero hζ0)
                    (by rw [inv_inv, mem_ball_zero_iff]; linarith) ((hU'_open_sub _).2 hT)
                    (by simp only [Bool.not_not, alphaChartSwap, inv_inv]; exact (hU'_open_sub _).2 hH)
                  simp only [Bool.not_not, alphaChartSwap, inv_inv] at hcrit
                  change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 a
                  dsimp only [ℓ', e1QuotientSkyLine]; simp only [h1, ↓reduceIte]
                  rw [hO'_def]
                  exact ⟨hcrit.1, hT, by rw [hcrit.2]; exact hH⟩
              · have hgt : 1 < ‖ζ₀‖ := not_le.mp hle
                have hζ₀0 : ζ₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
                have hinv0 : ‖ζ₀⁻¹‖ < 4 / 3 := by
                  rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
                refine ⟨!a, ?_, ?_⟩
                · filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)] with ζ hζ
                  have hinv : ‖ζ⁻¹‖ < 4 / 3 := by
                    rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hζ]
                  change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 (!a)
                  dsimp only [ℓ', e1QuotientSkyLine]; simp only [not_le.mpr hζ, ↓reduceIte]
                  rw [(hAtlas'.2.2.1 (!a)).1]
                  exact hH_U' (!a) x hx_ball ζ⁻¹ (mem_ball_zero_iff.mpr hinv)
                · have hHit := hℓHit x (!a) ζ₀⁻¹ hx_l2 hinv0
                  have h1 := ((hℓEmb x hx_l2).1 a ζ₀ (!a) ζ₀⁻¹).1
                    (Or.inr ⟨by cases a <;> decide, hζ₀0, rfl⟩)
                  exact (slb_atlasSame_inChart hAtlasQ (slb_atlasSame_symm hAtlasQ h1) hHit.2.1).1
            obtain ⟨i, hi_ev, hiQ0⟩ := hchoose
            obtain ⟨j₁, hj₁⟩ := hℓHol a (x, ζ₀) ⟨hx_l2, trivial⟩
            have hhol_i := slb_isAtlasHolAt_change_chart hAtlasQ hj₁ hiQ0
            have hhol_j := slb_isAtlasHolAt_change_chart hAtlasQ hj₁ hζ₀
            have htr_ij := slb_atlasInChart_transition hAtlasQ hiQ0 hζ₀
            have hev_eq : (fun ζ => u_ext a ζ j) =ᶠ[𝓝 ζ₀]
                fun ζ => (transJac (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)).mulVec (u a ζ i) := by
              have hcont : ContinuousAt (fun ζ : ℂ => (x, ζ)) ζ₀ :=
                continuousAt_const.prodMk continuousAt_id
              filter_upwards [hi_ev, hcont.eventually hhol_i.1, hcont.eventually hhol_j.1] with ζ hζi' hζiQ hζjQ
              rw [hu_ext_trans a ζ i j hζiQ hζjQ, hu_ext_eq a ζ i hζi']
            have hu_diff : DifferentiableAt ℂ (fun ζ => u a ζ i) ζ₀ :=
              (hu.1 a i).differentiableAt hi_ev
            have hcoord_diff : DifferentiableAt ℂ (fun ζ => atlasCoord φ_q (ℓ_q x a ζ) i) ζ₀ :=
              hhol_i.2.comp ζ₀ ((differentiableAt_const x).prodMk differentiableAt_id)
            have hφ_c2 : ContDiffAt ℂ 2 (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ₀) i) := by
              set y₀ := atlasCoord φ_q (ℓ_q x a ζ₀) i
              by_cases hij : i = j
              · subst hij
                have hev : φ_q i i =ᶠ[𝓝 y₀] id :=
                  Filter.eventuallyEq_of_mem ((hAtlasQ.1 i).mem_nhds ((hAtlasQ.2.1 i i).2 htr_ij.1))
                    (fun w hw => (hAtlasQ.2.2.1 i).2 w hw)
                exact contDiffAt_id.congr_of_eventuallyEq hev
              · have hne : j = !i := slb_bool_ne hij
                subst hne
                obtain ⟨p, hp1_l2, hp2_2, hp2_ne, hp2_inv, hpH, _⟩ := (hOvlSpec i y₀ htr_ij.1).2
                let lam := alphaFree i p.1
                have hlam_2r : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
                  rw [mem_ball_zero_iff]
                  have h1 := slb_alphaFree_norm_le i p.1
                  have h2 := slb_norm_le_l2 p.1; linarith
                have hΓy₀ : Γ_q i lam y₀ = p := by
                  rw [← hpH]; exact (hHSpec i).2.2.2.1 p hp1_l2 hp2_2
                have hy₀U : y₀ ∈ U_q i := (hAtlasQ.2.1 i (!i)).2 htr_ij.1
                have hΓ_c2 : ContDiffAt ℂ 2 (fun z' => Γ_q i lam z') y₀ :=
                  (((hΓSpec i).1 (lam, y₀) ⟨hlam_2r, hy₀U⟩).contDiffAt.of_le (by norm_cast)).comp
                    y₀ (contDiffAt_const.prodMk contDiffAt_id)
                have hSwap_c2 : ContDiffAt ℂ 2 (fun z' => alphaChartSwap (Γ_q i lam z')) y₀ :=
                  (contDiffAt_fst.comp y₀ hΓ_c2).prodMk
                    ((contDiffAt_snd.comp y₀ hΓ_c2).inv (by
                      change (Γ_q i lam y₀).2 ≠ 0; rw [hΓy₀]; exact hp2_ne))
                have hp1_rH : p.1 ∈ ball (0 : Point) rH := by
                  rw [mem_ball_zero_iff]
                  have h2 := slb_norm_le_l2 p.1; linarith
                have hH_c2 : ContDiffAt ℂ 2 (H_q (!i)) (alphaChartSwap (Γ_q i lam y₀)) := by
                  rw [hΓy₀]
                  exact ((hHSpec (!i)).1 (alphaChartSwap p) ⟨hp1_rH, hp2_inv⟩).contDiffAt.of_le
                    (by norm_cast)
                have hcomp_c2 : ContDiffAt ℂ 2
                    (fun z' => H_q (!i) (alphaChartSwap (Γ_q i lam z'))) y₀ :=
                  hH_c2.comp y₀ hSwap_c2
                have hcont_l2 : ContinuousAt
                    (fun z' => ‖(WithLp.toLp 2 (Γ_q i lam z').1 : EuclideanSpace ℂ Index)‖) y₀ :=
                  (((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).continuousAt.comp
                    (continuous_fst.continuousAt.comp hΓ_c2.continuousAt)).norm)
                have hev_l2 : ∀ᶠ z' in 𝓝 y₀,
                    ‖(WithLp.toLp 2 (Γ_q i lam z').1 : EuclideanSpace ℂ Index)‖ < r :=
                  hcont_l2.eventually (isOpen_Iio.mem_nhds (by
                    change ‖(WithLp.toLp 2 (Γ_q i lam y₀).1 : EuclideanSpace ℂ Index)‖ < r
                    rw [hΓy₀]; exact hp1_l2))
                have hev_φ : φ_q i (!i) =ᶠ[𝓝 y₀] fun z' => H_q (!i) (alphaChartSwap (Γ_q i lam z')) := by
                  filter_upwards [(hAtlasQ.2.1 i (!i)).1.mem_nhds htr_ij.1, hev_l2] with z' hz' hl2
                  exact ((hOvlSpec i z' hz').1 lam hlam_2r hl2).2.2.symm
                exact hcomp_c2.congr_of_eventuallyEq hev_φ
            have hφ_fd_diff : DifferentiableAt ℂ (fderiv ℂ (φ_q i j)) (atlasCoord φ_q (ℓ_q x a ζ₀) i) :=
              (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
            have hjac_diff : ∀ r c : Fin 3, DifferentiableAt ℂ
                (fun y => transJac (φ_q i j) y r c) (atlasCoord φ_q (ℓ_q x a ζ₀) i) := by
              intro r c
              let L : ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) →L[ℂ] ℂ :=
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) r).comp
                  (ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (Pi.single c (1 : ℂ)))
              have h1 : (fun y => transJac (φ_q i j) y r c) = fun y => L (fderiv ℂ (φ_q i j) y) := by
                funext y; simp [L, transJac, LinearMap.toMatrix'_apply]
              rw [h1]
              exact L.differentiableAt.comp (atlasCoord φ_q (ℓ_q x a ζ₀) i) hφ_fd_diff
            have hrhs_diff : DifferentiableAt ℂ
                (fun ζ => (transJac (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)).mulVec (u a ζ i)) ζ₀ := by
              rw [differentiableAt_pi]
              intro r; simp only [Matrix.mulVec, dotProduct]
              exact DifferentiableAt.fun_sum fun c _ =>
                ((hjac_diff r c).comp ζ₀ hcoord_diff).mul (differentiableAt_pi.mp hu_diff c)
            exact (hrhs_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
          · intro ζ j hζ0 hF hT
            simp only [zpow_zero, one_smul]
            have hchoose_k : ∃ k : Bool, AtlasInChart O' (ℓ' x false ζ) k ∧
                AtlasInChart O' (ℓ' x true ζ⁻¹) k := by
              by_cases hlt : ‖ζ‖ < 1
              · have hgt : 1 < ‖ζ⁻¹‖ := by
                  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr hlt
                refine ⟨false, ?_, ?_⟩
                · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_lt hlt, ↓reduceIte]
                  change H_q false (x, ζ) ∈ O' false false
                  rw [(hAtlas'.2.2.1 false).1]
                  exact hH_U' false x hx_ball ζ (by rw [mem_ball_zero_iff]; linarith)
                · dsimp only [ℓ', e1QuotientSkyLine]; simp only [not_le.mpr hgt, ↓reduceIte, inv_inv]
                  change H_q false (x, ζ) ∈ O' false false
                  rw [(hAtlas'.2.2.1 false).1]
                  exact hH_U' false x hx_ball ζ (by rw [mem_ball_zero_iff]; linarith)
              · by_cases hgt : 1 < ‖ζ‖
                · have hlt' : ‖ζ⁻¹‖ < 1 := by
                    rw [norm_inv]; exact (inv_lt_one₀ (by linarith)).2 hgt
                  refine ⟨true, ?_, ?_⟩
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [not_le.mpr hgt, ↓reduceIte]
                    change H_q true (x, ζ⁻¹) ∈ O' true true
                    rw [(hAtlas'.2.2.1 true).1]
                    exact hH_U' true x hx_ball ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_lt hlt', ↓reduceIte]
                    change H_q true (x, ζ⁻¹) ∈ O' true true
                    rw [(hAtlas'.2.2.1 true).1]
                    exact hH_U' true x hx_ball ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
                · have heq1 : ‖ζ‖ = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
                  have hinv1 : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, heq1, inv_one]
                  refine ⟨true, ?_, ?_⟩
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_eq heq1, ↓reduceIte]
                    exact (hE2.2.2.2.2.2.2.2.1 x hx_ball ζ (by linarith) (by linarith)).1
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_eq hinv1, ↓reduceIte]
                    change H_q true (x, ζ⁻¹) ∈ O' true true
                    rw [(hAtlas'.2.2.1 true).1]
                    exact hH_U' true x hx_ball ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
            obtain ⟨k, hkF, hkT⟩ := hchoose_k
            have hkFQ := hℓ'_inChart_to_Q x hx_ball false ζ k hkF
            have hkTQ := hℓ'_inChart_to_Q x hx_ball true ζ⁻¹ k hkT
            have hsameFT := hEmbQ.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
            have hcoord_eq := (slb_atlasSame_inChart hAtlasQ hsameFT hkFQ.1).2.symm
            rw [hu_ext_trans false ζ k j hkFQ.1 hF, hu_ext_trans true ζ⁻¹ k j hkTQ.1 hT,
              hu_ext_eq false ζ k hkF, hu_ext_eq true ζ⁻¹ k hkT, hcoord_eq]
            have hu_eq := hu.2.2 ζ k hζ0 hkF hkT
            simp only [zpow_zero, one_smul] at hu_eq
            rw [hu_eq]
        obtain ⟨v, hv⟩ := hSurjQ u_ext hu_ext_sec
        refine ⟨v, fun a ζ j hj => ?_⟩
        rw [← hu_ext_eq a ζ j hj, hℓ'_var_eq x hx_ball v a ζ j hj, hℓ'_curveVel_eq x hx_ball a ζ j hj]
        exact hv a ζ j (hℓ'_inChart_to_Q x hx_ball a ζ j hj).1
    · obtain ⟨u₁, u₂, hu₁, hu₂, hlin⟩ := hD.2.2.2.2.1
      refine ⟨u₁, u₂, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact fun a j => (hu₁.1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
      · intro a ζ i j hi hj
        have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
        rw [hiQ.2]; exact hu₁.2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
      · exact fun ζ j hζ0 hF hT =>
          hu₁.2.2 ζ j hζ0 ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
      · exact fun a j => (hu₂.1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
      · intro a ζ i j hi hj
        have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
        rw [hiQ.2]; exact hu₂.2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
      · exact fun ζ j hζ0 hF hT =>
          hu₂.2.2 ζ j hζ0 ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
      · intro a ζ j hj
        rw [hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
        exact hlin a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
    · exact fun i => ⟨(hD.2.2.2.2.2.1 i).1.mono (hU'_open_sub i).2,
        fun y hy => (hD.2.2.2.2.2.1 i).2 y ((hU'_open_sub i).2 hy)⟩
    · exact fun i j y hy => hD.2.2.2.2.2.2.1 i j y (hO'_sub i j hy)
    · exact fun i => (hD.2.2.2.2.2.2.2.1 i).mono (hU'_open_sub i).2
    · exact fun i j y hy w => hD.2.2.2.2.2.2.2.2.1 i j y (hO'_sub i j hy) w
    · exact fun a j => (hD.2.2.2.2.2.2.2.2.2.2.2.1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
    · intro a ζ i j hi hj
      have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
      rw [hiQ.2]; exact hD.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
    · exact fun ζ j hζ0 hF hT => hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ζ j hζ0
        ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
    · exact fun a ζ j hj => hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
    · intro a ζ j hj
      have hjQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ j hj
      rw [hjQ.2, hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
      exact hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ζ j hjQ.1
    · refine ⟨fun A => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact fun a j => ((hu_mark.1 A).1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
      · intro a ζ i j hi hj
        have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
        rw [hiQ.2]; exact (hu_mark.1 A).2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
      · exact fun ζ j hζ0 hF hT => (hu_mark.1 A).2.2 ζ j hζ0
          ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
      · intro a ζ j hj
        rw [hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
        exact hu_mark.2.1 a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
      · intro v a ζ j hj
        have hvar := hℓ'_var_eq 0 (mem_ball_self hε_pos) v a ζ j hj
        simp only [zero_add] at hvar
        rw [hvar, hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
        exact hu_mark.2.2 v a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
    · intro a ζ j hj
      have hjQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ j hj
      rw [hjQ.2, hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
      exact hu_root a ζ j hjQ.1
  refine ⟨hObj',
    slb_phys_scale_transfer h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q lam_q aK_q τ_q
      U' O' hSLQ hU'_open_sub (fun a b => by rw [hO'_def]) hAtlas' hε_pos hℓ'_same_Q h hPhys, ?_⟩
  intro ⟨V, b_ce, hV_nbhd, hb_diff, hcob⟩
  have hV_nbhd_Q : IsAtlasNbhd U_q O_q φ_q V {q | ∃ a ζ, q = ℓ_q 0 a ζ} := by
    refine ⟨fun i => ⟨(hV_nbhd.1 i).1, (hV_nbhd.1 i).2.trans (hU'_open_sub i).2⟩, ?_⟩
    rintro q ⟨a, ζ, rfl⟩
    obtain ⟨p, hsame', hpV⟩ := hV_nbhd.2 (ℓ' 0 a ζ) ⟨a, ζ, rfl⟩
    exact ⟨p, slb_atlasSame_trans hAtlasQ (hCentral_same_sky a ζ).2 ⟨hO'_sub _ _ hsame'.1, hsame'.2⟩, hpV⟩
  have hV_sky_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ a ζ,
      AtlasMapsTo O' φ_q O_q φ_q V id (ℓ' x a ζ) (ℓ_q x a ζ) := by
    have hfor_a : ∀ a : Bool, ∃ ε_a > 0, ε_a ≤ ε ∧
        ∀ x ∈ ball (0 : Point) ε_a, ∀ ζ ∈ closedBall (0 : ℂ) 1,
          ∃ p₀, AtlasSame O' φ_q (a, H_q a (x, ζ)) p₀ ∧ p₀.2 ∈ V p₀.1 := by
      intro a
      let Sa : Set (Point × ℂ) :=
        (ball (0 : Point) ε ×ˢ ball (0 : ℂ) (4 / 3 : ℝ)) ∩
          (⋃ j : Bool, {q | H_q a q ∈ O' a j ∧ φ_q a j (H_q a q) ∈ V j})
      have hSa_open : IsOpen Sa := by
        have hH_cont : ContinuousOn (H_q a) (ball (0 : Point) ε ×ˢ ball (0 : ℂ) (4 / 3 : ℝ)) :=
          (hHSpec a).1.continuousOn.mono
            (Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num)))
        have heq : Sa = ⋃ j : Bool,
            ((ball (0 : Point) ε ×ˢ ball (0 : ℂ) (4 / 3 : ℝ)) ∩
              H_q a ⁻¹' ({z ∈ O' a j | φ_q a j z ∈ V j})) := by
          ext q; simp [Sa, Set.mem_iUnion]
        rw [heq]
        refine isOpen_iUnion fun j => ?_
        have hOpen_j : IsOpen {z ∈ O' a j | φ_q a j z ∈ V j} :=
          (hAtlas'.2.2.2.1 a j).continuousOn.isOpen_inter_preimage
            (hAtlas'.2.1 a j).1 (hV_nbhd.1 j).1
        exact hH_cont.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hOpen_j
      have hsub : ({(0 : Point)} ×ˢ closedBall (0 : ℂ) 1) ⊆ Sa := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
        obtain ⟨p₀, hsame', hp₀V⟩ := hV_nbhd.2 (ℓ' 0 a ζ) ⟨a, ζ, rfl⟩
        have hℓ0 : ℓ' 0 a ζ = (a, H_q a (0, ζ)) := by
          dsimp [ℓ', e1QuotientSkyLine]; simp only [hζ_le, ↓reduceIte]
        rw [hℓ0] at hsame'
        refine ⟨⟨mem_ball_self hε_pos, by rw [mem_ball_zero_iff]; linarith⟩,
          Set.mem_iUnion.mpr ⟨p₀.1, hsame'.1, by rw [hsame'.2]; exact hp₀V⟩⟩
      obtain ⟨U₀, V₀, hU₀_open, _, h0U₀, hKV₀, hUV₀⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) hSa_open hsub
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU₀_open 0 (h0U₀ (Set.mem_singleton 0))
      refine ⟨min δ ε, lt_min hδ_pos hε_pos, min_le_right _ _, fun x hx ζ hζ => ?_⟩
      obtain ⟨j, hj1, hj2⟩ := Set.mem_iUnion.mp
        (hUV₀ (a := (x, ζ)) ⟨hball (ball_subset_ball (min_le_left _ _) hx), hKV₀ hζ⟩).2
      exact ⟨(j, φ_q a j (H_q a (x, ζ))), ⟨hj1, rfl⟩, hj2⟩
    obtain ⟨εF, hεF_pos, hεF_le, hεF⟩ := hfor_a false
    obtain ⟨εT, hεT_pos, _, hεT⟩ := hfor_a true
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (lt_min hεF_pos hεT_pos))] with x hx a ζ
    have hx_ε : x ∈ ball (0 : Point) ε := ball_subset_ball ((min_le_left _ _).trans hεF_le) hx
    have hsame_q := (hℓ'_same_Q x hx_ε a ζ).2
    have hget : ∃ p₀, AtlasSame O' φ_q (ℓ' x a ζ) p₀ ∧ p₀.2 ∈ V p₀.1 := by
      dsimp only [ℓ', e1QuotientSkyLine]
      split_ifs with hle
      · cases a
        · exact hεF x (ball_subset_ball (min_le_left _ _) hx) ζ (mem_closedBall_zero_iff.mpr hle)
        · exact hεT x (ball_subset_ball (min_le_right _ _) hx) ζ (mem_closedBall_zero_iff.mpr hle)
      · have hgt : 1 < ‖ζ‖ := not_le.mp hle
        have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact le_of_lt ((inv_lt_one₀ (by linarith)).2 hgt)
        cases a
        · exact hεT x (ball_subset_ball (min_le_right _ _) hx) ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv_le)
        · exact hεF x (ball_subset_ball (min_le_left _ _) hx) ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv_le)
    obtain ⟨p₀, hsame', hp₀V⟩ := hget
    exact ⟨p₀, hsame', hp₀V, slb_atlasSame_trans hAtlasQ
      (slb_atlasSame_symm hAtlasQ ⟨hO'_sub _ _ hsame'.1, hsame'.2⟩)
      (slb_atlasSame_symm hAtlasQ hsame_q)⟩
  have hComp_fwd : OrdinaryComparable U' O' φ_q ℓ' lam_q aK_q τ_q β' κ_q
      U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q := by
    refine ⟨id, V, V, id, id, lam_q, fun i i' y => b_ce i y - β₀ i i' y,
      analyticAt_id, rfl, hasFDerivAt_id (𝕜 := ℂ) (0 : Point), hV_nbhd, hV_nbhd_Q, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun p q _ _ h => ⟨hO'_sub _ _ h.1, h.2⟩, fun p hp => ⟨p.1, ?_, ?_⟩⟩
      · exact Filter.mem_of_superset
          ((hAtlasQ.1 p.1).mem_nhds ((hU'_open_sub p.1).2 ((hV_nbhd.1 p.1).2 hp)))
          fun y hy => by change y ∈ O_q p.1 p.1; rw [(hAtlasQ.2.2.1 p.1).1]; exact hy
      · have hev : (fun y => atlasCoord φ_q (p.1, y) p.1) =ᶠ[𝓝 p.2] id :=
          Filter.eventuallyEq_of_mem ((hAtlasQ.1 p.1).mem_nhds ((hU'_open_sub p.1).2 ((hV_nbhd.1 p.1).2 hp)))
            (fun y hy => (hAtlasQ.2.2.1 p.1).2 y hy)
        exact differentiableAt_id.congr_of_eventuallyEq hev
    · refine ⟨fun p q hp hq h => ⟨by
          rw [hO'_def]; exact ⟨h.1, (hV_nbhd.1 p.1).2 hp, by dsimp only [id] at h ⊢; rw [h.2]; exact (hV_nbhd.1 q.1).2 hq⟩,
        h.2⟩, fun p hp => ⟨p.1, ?_, ?_⟩⟩
      · exact Filter.mem_of_superset
          ((hU'_open_sub p.1).1.mem_nhds ((hV_nbhd.1 p.1).2 hp))
          fun y hy => by change y ∈ O' p.1 p.1; rw [(hAtlas'.2.2.1 p.1).1]; exact hy
      · have hev : (fun y => atlasCoord φ_q (p.1, y) p.1) =ᶠ[𝓝 p.2] id :=
          Filter.eventuallyEq_of_mem ((hU'_open_sub p.1).1.mem_nhds ((hV_nbhd.1 p.1).2 hp))
            (fun y hy => (hAtlas'.2.2.1 p.1).2 y hy)
        exact differentiableAt_id.congr_of_eventuallyEq hev
    · rintro p q ⟨p₀, hp₀, hp₀V, hq⟩
      exact ⟨p₀, slb_atlasSame_symm hAtlasQ hq, hp₀V, slb_atlasSame_symm hAtlas' hp₀⟩
    · rintro p q ⟨q₀, hq₀, hq₀V, hp⟩
      exact ⟨q₀, slb_atlasSame_symm hAtlas' hp, hq₀V, slb_atlasSame_symm hAtlasQ hq₀⟩
    · filter_upwards [hV_sky_ev] with x hx; exact ⟨fun a ζ => (a, ζ), hx⟩
    · intro a ζ
      obtain ⟨p₀, hsame', hp₀V⟩ := hV_nbhd.2 (ℓ' 0 a ζ) ⟨a, ζ, rfl⟩
      exact ⟨p₀, hsame', hp₀V, slb_atlasSame_trans hAtlasQ
        (slb_atlasSame_symm hAtlasQ ⟨hO'_sub _ _ hsame'.1, hsame'.2⟩)
        (slb_atlasSame_symm hAtlasQ (hCentral_same_sky a ζ).2)⟩
    · intro i i'
      exact ⟨(hD.2.1.1 i i').mono (fun y hy => hy.2),
        ((hb_diff i).mono (fun y hy => hy.1)).sub ((hD.2.2.2.2.2.2.2.2.2.1 i i').mono (fun y hy => hy.2))⟩
    · intro i i₂ i' i₂' y y₂ _ _ hsame hi' hi₂'
      have h1 := hD.2.1.2.2 i i₂ i₂' y (hO'_sub _ _ hsame.1) (by rw [hsame.2]; exact hi₂')
      have h2 := hD.2.1.2.2 i i' i₂' y hi'
        (slb_atlasInChart_transition hAtlasQ hi'
          ((hAtlasQ.2.2.2.2.2.2.1 i i₂ i₂' y (hO'_sub _ _ hsame.1) (by rw [hsame.2]; exact hi₂')).1)).1
      rw [hsame.2] at h1; exact h1.trans h2.symm
    · intro i i' y hyV hyO
      have hφ_inv_ne : lam_q i i' y ≠ 0 := by
        have h1 := hD.2.1.2.2 i i' i y hyO (hAtlasQ.2.2.2.2.1 i i' hyO)
        rw [hD.2.1.2.1 i y ((hU'_open_sub i).2 ((hV_nbhd.1 i).2 hyV))] at h1
        exact right_ne_zero_of_mul_eq_one h1
      exact ⟨hφ_inv_ne, hD.2.2.2.2.2.2.1 i i' y hyO, fun w => hD.2.2.2.2.2.2.2.2.1 i i' y hyO w⟩
    · intro a ζ i i' hi' _ _ hi'Q
      have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi'
      have h1 := hD.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i i' hiQ.1 hi'Q
      have htr := slb_atlasInChart_transition hAtlasQ hiQ.1 hi'Q
      have hne : lam_q i i' (atlasCoord φ_q (ℓ_q 0 a ζ) i) ≠ 0 := by
        have h2 := hD.2.1.2.2 i i' i _ htr.1 (hAtlasQ.2.2.2.2.1 i i' htr.1)
        rw [hD.2.1.2.1 i _ ((hAtlasQ.2.1 i i').2 htr.1)] at h2
        exact right_ne_zero_of_mul_eq_one h2
      rw [hiQ.2, h1, mul_inv_cancel_left₀ hne]
    · intro i j i' j' y hij hyV hφyV hyi' hφyj'
      have hij' : y ∈ O_q i j := hO'_sub i j hij
      have h_ijj' := hD.2.2.2.2.2.2.2.2.2.2.1 i j j' y hij' hφyj'
      have hij'_mem : y ∈ O_q i j' := (hAtlasQ.2.2.2.2.2.2.1 i j j' y hij' hφyj').1
      have hi'j'_mem : φ_q i i' y ∈ O_q i' j' :=
        (hAtlasQ.2.2.2.2.2.2.1 i' i j' (φ_q i i' y) (hAtlasQ.2.2.2.2.1 i i' hyi')
          (by rw [hAtlasQ.2.2.2.2.2.1 i i' y hyi']; exact hij'_mem)).1
      have h_ii'j' := hD.2.2.2.2.2.2.2.2.2.2.1 i i' j' y hyi' hi'j'_mem
      have hdiff := hcob i j y hij hyV hφyV
      change β' i j y - lam_q i i' y ^ 6 * β₀ i' j' (φ_q i i' y) =
        lam_q i j y ^ 6 * (b_ce j (φ_q i j y) - β₀ j j' (φ_q i j y)) - (b_ce i y - β₀ i i' y)
      linear_combination hdiff + h_ii'j' - h_ijj'
  exact ⟨hComp_fwd, hCompEquiv.2.2.2.2.1 hObj'.1.1 hObj.1.1 hComp_fwd⟩

/-! ### Section 6: Main theorem assembly -/

/-- Proof of `T_7_2_short_leaf_e2_bridge`. -/
theorem S_7_2_short_leaf_e2_bridge_v1
    (hAlphaInt : T_7_2_alpha_integrable)
    (hPenrose : T_e_1_penrose_inverse)
    (hCompEquiv : T_2_3_ordinary_comparable_equiv) :
    T_7_2_short_leaf_e2_bridge := by
  intro Λ h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
    hhNorm hEqRad hNegWeyl0 _ hR₀_le hFlat hSLQ htF_diff htF_base hLamQ hLamQ_sl hτQ_desc
  have hAI := hAlphaInt Λ h ρ E_q hhNorm hEqRad hNegWeyl0
  let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
  let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
  obtain ⟨ε, hU'_open_sub, hAtlas', hCentral_same_sky, hU'_nbhd, hE2⟩ :=
    slb_build_e2_data h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q hFlat hSLQ
  have hP := hPenrose Λ h ρ E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q hhNorm hEqRad hR₀_le hE2
  have htF_eq_par1 := slb_tFactor_eq_parallel1 h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q
    tFactor τ_q U' hR₀_le hFlat hSLQ (fun a => (hU'_open_sub a).2)
    hAI.1 hAI.2.2.1 htF_diff htF_base hτQ_desc hP.1.1
  obtain ⟨hLam_eq_trans, hCoc_hol_law, hCoc_repr, hClassTransfer⟩ :=
    slb_cocycle_and_class_transfer h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q
      hSLQ htF_base hLamQ hLamQ_sl U' O' (fun _ => rfl) (fun _ _ => rfl) hAtlas'
      hCentral_same_sky htF_eq_par1 hP.1.2.1 hP.1.2.2.1
  exact ⟨U', O', ε, hU'_open_sub, fun _ _ => rfl, hU'_nbhd, hE2, htF_eq_par1, hLam_eq_trans,
    hCentral_same_sky, hCoc_hol_law, hCoc_repr, hClassTransfer,
    fun κ_q β₀ β' hObj hPhys hβ'_diff hβ'_coc =>
      slb_restrict_ordinary_object hCompEquiv Λ h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q
        lam_q aK_q τ_q U' O' hSLQ rfl rfl hU'_open_sub hAtlas' hCentral_same_sky hE2
        κ_q β₀ β' hObj hPhys hβ'_diff hβ'_coc⟩

end ProjectiveTwistorEinsteinGerms.Cards
