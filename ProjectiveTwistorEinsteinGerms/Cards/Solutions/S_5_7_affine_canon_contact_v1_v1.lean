module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_canon_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_canonical_family_tractor_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_velocity_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_spin_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_velocity_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiberwise_inverse_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_sided_ray_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_hilbert_polar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hilbert_contact_descent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_box_normalized_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_in_plaque
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_component
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_incidence_cuts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_charted_plaque_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_inverse_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_patch_center
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_distinct_plaque_centers
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_finite_comparison_cores
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_biholomorphic_patches
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_patch_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_chart_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_contact_change_target_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_transverse_time
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_subunit_sky_match
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_ruling_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_polar_covector
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_segre_ordered
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_projective_bijection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_factors_stay_distinct
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_projective_coverage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_projective_continuation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proof of `T_5_7_affine_canon_contact_v1`

Constructs the canonical contact biholomorphism `(V, W, f, bk)` over `id` from any independently
admitted calibrated affine object `C : CalibratedAffineTuple ι` recovering metric germ `g` to any
canonical ray object `S'` of `g` (`IsCanonicalRayOf Λ g S'`), without requiring any rank-6 tractor
bundle on `C`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic Atlas and Algebraic Helpers -/

private lemma ac_atlasSame_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ)
    {p q : ι × (Fin n → ℂ)} (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp, he⟩ := h₁
  refine ⟨?_, ?_⟩
  · rw [← he]; exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]; exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private lemma ac_atlasSame_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ)
    {p q r : ι × (Fin n → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hp, he⟩ := h₁
  obtain ⟨hq, hf⟩ := h₂
  obtain ⟨hm, hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm, hcomp.symm.trans (by rwa [he])⟩

private lemma ac_nearby_sky_atlas_angle {ι : Type} {U O φ α c Q}
    (h : IsSkyIncidence (ι := ι) U O φ α c Q) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), ∃ i, IsAtlasHolAt O φ (Q x a b) z i := by
  obtain ⟨A, hA, hHol⟩ := h.2.2.1
  filter_upwards [show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ A from hA] with x hx
  intro a b z
  obtain ⟨i, hi⟩ := hHol a b (x, z) ⟨hx, Set.mem_univ _⟩
  let m := fun w : ℂ × ℂ => (x, w)
  have dm : DifferentiableAt ℂ m z := (differentiableAt_const x).prodMk differentiableAt_id
  refine ⟨i, dm.continuousAt.tendsto.eventually hi.1, ?_⟩
  have d : DifferentiableAt ℂ (fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i) (x, z) := hi.2
  simpa only [m, Function.comp_def] using d.comp z dm

private lemma ac_near_sky_projective_reflexive (s : Bool × Bool) (z : ℂ × ℂ) :
    P1P1Same s.1 s.2 z s.1 s.2 z := ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma ac_pure_polar (lam π : Fin 2 → ℂ) (v : MPt) :
    metricPair FixedTangent.metric (fun p : Index => lam p.1 * π p.2) v = rayKodModel lam π v := by
  rw [metricPair, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, rayKodModel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [metric_symmetric q p]
  ring

private lemma ac_plaque_hitBase_diff (c : Bool × Bool) (w : Fin 5 → ℂ) :
    DifferentiableAt ℂ (hitBase c) w := by
  rw [differentiableAt_pi]
  intro p
  change DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then 0
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const _
  all_goals exact differentiableAt_pi.mp differentiableAt_id _

private lemma ac_plaque_dir_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hs (a : Bool) (s : SpinIndex) (z : ℂ) : DifferentiableAt ℂ (fun t => p1Spinor a t s) z := by
    unfold p1Spinor
    split_ifs <;> fun_prop
  have dz (i : Fin 5) : DifferentiableAt ℂ (fun z : Fin 5 → ℂ => z i) w :=
    differentiableAt_pi.mp differentiableAt_id i
  rw [differentiableAt_pi]
  intro m
  change DifferentiableAt ℂ (fun u => ∑ b, F (hitBase c u) m b *
    (p1Spinor c.1 (u 3) b.1 * p1Spinor c.2 (u 4) b.2)) w
  apply DifferentiableAt.fun_sum
  intro b _
  exact (((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (ac_plaque_hitBase_diff c w)).mul (((hs _ _ _).comp w (dz 3)).mul ((hs _ _ _).comp w (dz 4)))

private lemma ac_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma ac_christoffel_smul (g : MetricField) (x v : MPt) (a : ℂ) :
    christoffelAction g x (a • v) (a • v) = (a * a) • christoffelAction g x v v := by
  ext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma ac_metricPair_smul (M : Matrix Index Index ℂ) (v : MPt) (a : ℂ) :
    metricPair M (a • v) (a • v) = (a * a) * metricPair M v v := by
  unfold metricPair
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc]

/-! ### 2. `q`-Fiber Null Pregeodesic for Independent Calibrated Affine Objects -/

private lemma ac_qfiber_null_pregeodesic
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (i : ι) (γ : ℂ → MPt) (z : ℂ → ℂ × ℂ) (s : ℂ),
      γ s = x → AtlasInChart C.O (C.Q x a b (z s)) i →
      AnalyticAt ℂ γ s → AnalyticAt ℂ z s → (deriv γ s, deriv z s) ≠ 0 →
      (∀ᶠ r in 𝓝 s, atlasCoord C.phi (C.Q (γ r) a b (z r)) i = atlasCoord C.phi (C.Q x a b (z s)) i) →
      deriv γ s ≠ 0 ∧ metricPair (g x) (deriv γ s) (deriv γ s) = 0 ∧
      ∃ k : ℂ, deriv (deriv γ) s + christoffelAction g x (deriv γ s) (deriv γ s) = k • deriv γ s := by
  have hSky := hObj.1
  have hAt := hSky.1
  have hLift := hObj.2.2.2.2.1
  obtain ⟨W, hW, hHol⟩ := hSky.2.2.1
  have hB2 := hBridge.2.1 ι C hSky hLift
  have hB4 := hBridge.2.2.2 ι C hSky hLift g hRec
  filter_upwards [hW, hSky.2.2.2, hLift, hB2, hB4] with x hxW hSkyAt hLiftAt hB2At hB4At
  intro a b i γ z s hγs hIn hγAn hzAn hne hqConst
  let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun p => atlasCoord C.phi (C.Q p.1 a b p.2) i
  let tauF : MPt × (ℂ × ℂ) → ℂ := fun p => C.tau p.1 a b p.2 i
  let zc : Fin 5 → ℂ := q (x, z s)
  -- Local chart membership and differentiability of `q` near `(x, z s)`
  obtain ⟨k, hkNear, hkDiff⟩ := hHol a b (x, z s) ⟨hxW, Set.mem_univ _⟩
  have hki := ac_atlasCoord_overlap hAt hkNear.self_of_nhds hIn
  have hInNear : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z s), AtlasInChart C.O (C.Q p.1 a b p.2) i := by
    filter_upwards [hkNear, hkDiff.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)] with p hp1 hp2
    exact (hAt.2.2.2.2.2.2.1 (C.Q p.1 a b p.2).1 k i (C.Q p.1 a b p.2).2 hp1 hp2).1
  have hqDiff : DifferentiableAt ℂ q (x, z s) := by
    have hEq : q =ᶠ[𝓝 (x, z s)] fun p => C.phi k i (atlasCoord C.phi (C.Q p.1 a b p.2) k) := by
      filter_upwards [hkNear, hkDiff.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)] with p hp1 hp2
      exact (hAt.2.2.2.2.2.2.1 (C.Q p.1 a b p.2).1 k i (C.Q p.1 a b p.2).2 hp1 hp2).2.symm
    have hComp : DifferentiableAt ℂ (fun p => C.phi k i (atlasCoord C.phi (C.Q p.1 a b p.2) k)) (x, z s) := by
      simpa only [Function.comp_def] using
        (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp (x, z s) hkDiff
    exact hComp.congr_of_eventuallyEq hEq
  -- `(deriv γ s, deriv z s) ∈ ker d(q)`
  have hpath : HasDerivAt (fun r => (γ r, z r)) (deriv γ s, deriv z s) s := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hγAn.differentiableAt.hasDerivAt.hasFDerivAt.prodMk hzAn.differentiableAt.hasDerivAt.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro d; simp
  have hker : fderiv ℂ q (x, z s) (deriv γ s, deriv z s) = 0 := by
    have hcomp : HasDerivAt (fun r => q (γ r, z r)) (fderiv ℂ q (x, z s) (deriv γ s, deriv z s)) s := by
      have h1 := (by rw [hγs]; exact hqDiff.hasFDerivAt : HasFDerivAt q (fderiv ℂ q (x, z s)) (γ s, z s)).comp_hasDerivAt s hpath
      simpa only [Function.comp_def] using h1
    have hconst : HasDerivAt (fun r => q (γ r, z r)) 0 s :=
      (hasDerivAt_const s zc).congr_of_eventuallyEq hqConst
    exact hcomp.unique hconst
  -- `deriv γ s ≠ 0` because `C.Q x a b` is an embedding (`IsSkyEmbedding`)
  have hγNe : deriv γ s ≠ 0 := by
    intro h0
    have hslice : HasFDerivAt (fun z' : ℂ × ℂ => q (x, z'))
        ((fderiv ℂ q (x, z s)).comp (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) (z s) := by
      simpa only [Function.comp_def] using hqDiff.hasFDerivAt.comp (z s) (hasFDerivAt_prodMk_right (𝕜 := ℂ) x (z s))
    have hkerZ : fderiv ℂ (fun z' => q (x, z')) (z s) (deriv z s) = 0 := by
      rw [hslice.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      rwa [h0] at hker
    have hz0 : deriv z s = 0 := hSkyAt.2.1.2 a b (z s) i hIn (by rwa [map_zero])
    exact hne (Prod.ext h0 hz0)
  -- Analyticity and nonvanishing derivative of `τCurve r = C.tau (γ r) a b (z r) i`
  have hTauAn : AnalyticAt ℂ tauF (x, z s) := (hB2At a b (z s) i hIn).2.1
  let τCurve : ℂ → ℂ := fun r => tauF (γ r, z r)
  have hτAn : AnalyticAt ℂ τCurve s := by
    have h1 : AnalyticAt ℂ tauF (γ s, z s) := by rwa [hγs]
    exact h1.comp_of_eq (hγAn.prod hzAn) rfl
  have hτDerivEq : deriv τCurve s = fderiv ℂ tauF (x, z s) (deriv γ s, deriv z s) := by
    have h1 : HasFDerivAt tauF (fderiv ℂ tauF (x, z s)) (γ s, z s) := by
      rw [hγs]; exact hTauAn.differentiableAt.hasFDerivAt
    exact (by simpa only [Function.comp_def] using h1.comp_hasDerivAt s hpath :
      HasDerivAt τCurve (fderiv ℂ tauF (x, z s) (deriv γ s, deriv z s)) s).deriv
  have hτNe : deriv τCurve s ≠ 0 := by
    rw [hτDerivEq]
    exact hLiftAt.2.2.2.2 a b (z s) i hIn (deriv γ s) (deriv z s) hker hne
  -- Local analytic inverse `σ` of `τCurve` near `u0 = τCurve s`
  let u0 : ℂ := τCurve s
  let σ : ℂ → ℂ := hτAn.hasStrictDerivAt.localInverse τCurve (deriv τCurve s) s hτNe
  have hσAn : AnalyticAt ℂ σ u0 := hτAn.analyticAt_localInverse hτNe
  have hLeft : ∀ᶠ r in 𝓝 s, σ (τCurve r) = r := hτAn.hasStrictDerivAt.eventually_left_inverse hτNe
  have hRight : ∀ᶠ u in 𝓝 u0, τCurve (σ u) = u := hτAn.hasStrictDerivAt.eventually_right_inverse hτNe
  have hσ0 : σ u0 = s := hLeft.self_of_nhds
  let γT : ℂ → MPt := fun u => γ (σ u)
  let zT : ℂ → ℂ × ℂ := fun u => z (σ u)
  have hγTAn : AnalyticAt ℂ γT u0 := (by rw [hσ0]; exact hγAn : AnalyticAt ℂ γ (σ u0)).comp hσAn
  have hzTAn : AnalyticAt ℂ zT u0 := (by rw [hσ0]; exact hzAn : AnalyticAt ℂ z (σ u0)).comp hσAn
  have hσTend : Tendsto σ (𝓝 u0) (𝓝 s) := by rw [← hσ0]; exact hσAn.continuousAt.tendsto
  have hPathTend : Tendsto (fun r => (γ r, z r)) (𝓝 s) (𝓝 (x, z s)) := by
    rw [← hγs]; exact (hγAn.continuousAt.prodMk hzAn.continuousAt).tendsto
  have hD_ev : ∀ᶠ u in 𝓝 u0, DifferentiableAt ℂ γT u ∧ DifferentiableAt ℂ zT u ∧
      AtlasInChart C.O (C.Q (γT u) a b (zT u)) i ∧
      atlasCoord C.phi (C.Q (γT u) a b (zT u)) i = zc ∧
      C.tau (γT u) a b (zT u) i = C.tau (γT u0) a b (zT u0) i + 1 * (u - u0) := by
    filter_upwards [hγTAn.eventually_analyticAt, hzTAn.eventually_analyticAt,
      hσTend.eventually (hPathTend.eventually hInNear), hσTend.eventually hqConst, hRight]
      with u h1 h2 h3 h4 h5
    refine ⟨h1.differentiableAt, h2.differentiableAt, h3, h4, ?_⟩
    change τCurve (σ u) = τCurve (σ u0) + 1 * (u - u0)
    rw [h5, hσ0]; change u = u0 + 1 * (u - u0); ring
  obtain ⟨D, hDsub, hDopen, hu0D⟩ := _root_.mem_nhds_iff.mp hD_ev
  have hγTu0 : γT u0 = x := by change γ (σ u0) = x; rw [hσ0, hγs]
  have hGeo := hB4At i zc a b γT zT D u0 hDopen hu0D hγTu0
    (fun u hu => (hDsub hu).1.differentiableWithinAt)
    (fun u hu => (hDsub hu).2.1.differentiableWithinAt)
    (fun u hu => ⟨(hDsub hu).2.2.1, (hDsub hu).2.2.2.1⟩)
    1 one_ne_zero (fun u hu => (hDsub hu).2.2.2.2)
  rw [hγTu0] at hGeo
  -- Express `deriv γ` via `γ = γT ∘ τCurve` near `s` and differentiate at `s`
  have hγEq : γ =ᶠ[𝓝 s] fun r => γT (τCurve r) :=
    hLeft.mono fun r hr => by change γ r = γ (σ (τCurve r)); rw [hr]
  have hγDerivEv : deriv γ =ᶠ[𝓝 s] fun r => deriv τCurve r • deriv γT (τCurve r) := by
    have hτTend : Tendsto τCurve (𝓝 s) (𝓝 u0) := hτAn.continuousAt.tendsto
    filter_upwards [hγEq.eventually_nhds, hτAn.eventually_analyticAt,
      hτTend.eventually hγTAn.eventually_analyticAt] with r hrEq hrτ hrγT
    have hd1 : HasDerivAt (fun t => γT (τCurve t)) (deriv τCurve r • deriv γT (τCurve r)) r :=
      hrγT.differentiableAt.hasDerivAt.scomp r hrτ.differentiableAt.hasDerivAt
    exact (hd1.congr_of_eventuallyEq hrEq).deriv
  have hγDeriv0 : deriv γ s = deriv τCurve s • deriv γT u0 := hγDerivEv.self_of_nhds
  have hNull : metricPair (g x) (deriv γ s) (deriv γ s) = 0 := by
    rw [hγDeriv0, ac_metricPair_smul, hGeo.1, mul_zero]
  have hSecDeriv : HasDerivAt (deriv γ)
      (deriv τCurve s • (deriv τCurve s • (-christoffelAction g x (deriv γT u0) (deriv γT u0))) +
        deriv (deriv τCurve) s • deriv γT u0) s := by
    have h1 : HasDerivAt (deriv τCurve) (deriv (deriv τCurve) s) s :=
      hτAn.deriv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun r => deriv γT (τCurve r))
        (deriv τCurve s • (-christoffelAction g x (deriv γT u0) (deriv γT u0))) s := by
      simpa only [Function.comp_def] using hGeo.2.scomp s hτAn.differentiableAt.hasDerivAt
    exact (h1.smul h2).congr_of_eventuallyEq hγDerivEv
  refine ⟨hγNe, hNull, deriv (deriv τCurve) s / deriv τCurve s, ?_⟩
  rw [hSecDeriv.deriv, hγDeriv0, ac_christoffel_smul]
  have hCancel : (deriv (deriv τCurve) s / deriv τCurve s) • (deriv τCurve s • deriv γT u0) =
      deriv (deriv τCurve) s • deriv γT u0 := by
    rw [smul_smul, div_mul_cancel₀ _ hτNe]
  rw [hCancel, smul_neg, smul_neg, smul_smul]
  abel

/-! ### 3. Replay of Canonical Phase, Plaque Flow, Compatibility, Gluing, and Sky Seed without Tractors -/

private lemma ac_recovered_phase_chart
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hfield : T_4_3_incidence_velocity_field)
    (hspin : T_4_3_phase_spin_coordinates)
    (hfi : T_4_3_fiber_velocity_inverse)
    (hinv : T_4_3_fiberwise_inverse_chart)
    (hC : T_holo_contDiffOn)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    (r : ℝ) (F : Point → Matrix Index Index ℂ) (hr : 0 < r) (hF : IsRadialFrameOn g r F)
    (a b : Bool) (z₀ : ℂ × ℂ) :
    ∃ (i : ι) (c₀ : Bool × Bool)
      (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
      (h : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) (MPt × (ℂ × ℂ)))
      (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (s : MPt × (ℂ × ℂ) → ℂ),
      let p := (p1Hat c₀.1, p1Hat c₀.2)
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
      let V := fun u : MPt × (ℂ × ℂ) => deriv (fun t : ℂ => (e.symm (q u, t)).1) (u.1 p)
      ((0 : MPt), z₀) ∈ e.source ∧ (∀ u, e u = (q u, u.1 p)) ∧
      ContDiffAt ℂ 2 e (0, z₀) ∧ ContDiffAt ℂ 2 e.symm (q (0, z₀), 0) ∧
      ((0 : MPt), z₀) ∈ h.source ∧ (∀ u, h u = (u.1, D u)) ∧
      ContDiffAt ℂ 1 h (0, z₀) ∧ ContDiffAt ℂ 1 h.symm (0, D (0, z₀)) ∧
      ‖(D (0, z₀)).1‖ ≤ 1 ∧ ‖(D (0, z₀)).2‖ ≤ 1 ∧
      ∀ᶠ u in 𝓝 ((0 : MPt), z₀),
        AtlasInChart C.O (C.Q u.1 a b u.2) i ∧ s u ≠ 0 ∧ V u p = 1 ∧
        V u = s u • (F u.1).mulVec (nullDir c₀ (D u)) ∧
        ContDiffAt ℂ 2 q u ∧ DifferentiableAt ℂ V u ∧
        metricPair (g u.1) (V u) (V u) = 0 ∧
        ∃ w : ℂ × ℂ, fderiv ℂ q u (V u, w) = 0 := by
  obtain ⟨i, p, e, hs, he, hci, hm, hd⟩ :=
    (hfield ι C.U C.O C.phi C.alpha C.c C.Q hObj.1).self_of_nhds a b z₀
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
  let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).2
  let V := fun u : MPt × (ℂ × ℂ) => deriv (X (q u)) (u.1 p)
  let W := fun u : MPt × (ℂ × ℂ) => deriv (Z (q u)) (u.1 p)
  have hpt' := ac_qfiber_null_pregeodesic hBridge hObj hRec
  have hx : Tendsto (Prod.fst : MPt × (ℂ × ℂ) → MPt) (𝓝 ((0 : MPt), z₀)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hnull : ∀ᶠ u in 𝓝 ((0 : MPt), z₀), DifferentiableAt ℂ V u ∧
      metricPair (g u.1) (V u) (V u) = 0 := by
    filter_upwards [hd, hx.eventually hpt'] with u hu hup
    obtain ⟨hmem, hqC, hV, hp, hker, hback, hX, hZ, hpos⟩ := hu
    have hb₁ : X (q u) (u.1 p) = u.1 := congrArg Prod.fst hback
    have hb₂ : Z (q u) (u.1 p) = u.2 := congrArg Prod.snd hback
    have hne : (V u, W u) ≠ 0 := by
      intro h0
      exact one_ne_zero (hp.symm.trans (congrArg (fun v : MPt × (ℂ × ℂ) => v.1 p) h0))
    have hmem' : AtlasInChart C.O (C.Q u.1 a b (Z (q u) (u.1 p))) i := by rwa [hb₂]
    have hqeq : ∀ᶠ t in 𝓝 (u.1 p), atlasCoord C.phi (C.Q (X (q u) t) a b (Z (q u) t)) i =
        atlasCoord C.phi (C.Q u.1 a b (Z (q u) (u.1 p))) i := by
      rw [hb₂]; exact hpos
    exact ⟨hV, (hup a b i (X (q u)) (Z (q u)) (u.1 p) hb₁ hmem' hX hZ hne hqeq).2.1⟩
  obtain ⟨c₀, D, s, hcp, hz₁, hz₂, hds⟩ :=
    hspin g r F hr hF z₀ V p hd.self_of_nhds.2.2.2.1 hm hnull
  obtain ⟨Φ, _, hΦ⟩ := (hfi ι C.U C.O C.phi C.alpha C.c C.Q hObj.1).self_of_nhds a b
  let n := fun w => nullDir c₀ w
  let ρ := fun w => (-(Φ (n w) 2) / Φ (n w) 3, -(Φ (n w) 1) / Φ (n w) 3)
  have hslice : Tendsto (fun z : ℂ × ℂ => ((0 : MPt), z)) (𝓝 z₀) (𝓝 ((0 : MPt), z₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hread : ∀ᶠ z in 𝓝 z₀, Φ (n (D (0, z))) 3 ≠ 0 ∧ ρ (D (0, z)) = z := by
    filter_upwards [hslice.eventually hd.eventually_nhds, hslice.eventually hds] with z hl hs'
    obtain ⟨hin', hqC, _, hp, hker, _⟩ := hl.self_of_nhds
    have hvne : V (0, z) ≠ 0 := by
      intro hn
      exact one_ne_zero (hp.symm.trans (congrFun hn p))
    have hj := hΦ z i (hl.mono fun _ h => h.1) hqC (V (0, z)) (W (0, z)) hvne hker
    have heq : V (0, z) = s (0, z) • n (D (0, z)) := by
      simpa only [hF.1, Matrix.one_mulVec] using hs'.2.2.2
    rw [heq] at hj
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hj
    have hn := (mul_ne_zero_iff.mp hj.1).2
    refine ⟨hn, Prod.ext ?_ ?_⟩
    · change -(Φ (n (D (0, z))) 2) / Φ (n (D (0, z))) 3 = z.1
      rw [hj.2.1]; field_simp [hs'.2.2.1, hn]
    · change -(Φ (n (D (0, z))) 1) / Φ (n (D (0, z))) 3 = z.2
      rw [hj.2.2]; field_simp [hs'.2.2.1, hn]
  have hnD : Differentiable ℂ n := by
    intro z; rw [differentiableAt_pi]; intro k
    change DifferentiableAt ℂ (fun w : ℂ × ℂ => p1Spinor c₀.1 w.1 k.1 * p1Spinor c₀.2 w.2 k.2) z
    unfold p1Spinor; split_ifs <;> fun_prop
  let Φc := LinearMap.toContinuousLinearMap Φ
  have hφ := Φc.differentiableAt.comp (D (0, z₀)) (hnD _)
  have hφ' (j : Fin 4) : DifferentiableAt ℂ (fun w => Φ (n w) j) (D (0, z₀)) :=
    differentiableAt_pi.mp hφ j
  have hrat (j : Fin 4) : DifferentiableAt ℂ (fun w => -(Φ (n w) j) / Φ (n w) 3) (D (0, z₀)) := by
    exact ((hφ' j).neg.fun_mul ((hφ' 3).fun_inv hread.self_of_nhds.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hrho : DifferentiableAt ℂ ρ (D (0, z₀)) := (hrat 2).prodMk (hrat 1)
  have h1 : ContDiffAt ℂ 1 D (0, z₀) := by
    obtain ⟨N, hN, hNo, h₀⟩ := _root_.eventually_nhds_iff.mp hds
    have hp₁ : DifferentiableOn ℂ (fun u => (D u).1) N := fun u hu =>
      (hN u hu).1.fst.differentiableWithinAt
    have hp₂ : DifferentiableOn ℂ (fun u => (D u).2) N := fun u hu =>
      (hN u hu).1.snd.differentiableWithinAt
    have h₁ := (hC _ N _ hNo hp₁ 1).contDiffAt (hNo.mem_nhds h₀)
    have h₂ := (hC _ N _ hNo hp₂ 1).contDiffAt (hNo.mem_nhds h₀)
    exact_mod_cast h₁.prodMk h₂
  obtain ⟨h, hsrc, hh, hback⟩ := hinv D ρ z₀ h1 hrho (hread.mono fun _ h => h.2)
  have hfor : ContDiffAt ℂ 1 h (0, z₀) := by
    have hf : (fun u => h u) = fun u => (u.1, D u) := funext hh
    rw [show (h : _ → _) = _ from hf]
    exact (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).contDiff.contDiffAt.prodMk h1
  refine ⟨i, c₀, e, h, D, s, hs, ?_, ?_, ?_, hsrc, hh, hfor, hback, hz₁, hz₂, ?_⟩
  · simpa only [hcp] using he
  · have hef : (e : _ → _) = fun u => (q u, u.1 p) := funext he
    rw [hef]
    exact hd.self_of_nhds.2.1.prodMk
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp
        (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).contDiff.contDiffAt)
  · exact hci
  · filter_upwards [hd, hds, hnull] with u hu hv hn
    simp only [hcp]
    exact ⟨hu.1, hv.2.2.1, hu.2.2.2.1, hv.2.2.2, hu.2.1, hn.1, hn.2, W u, hu.2.2.2.2.1⟩

private lemma ac_ray_canonical_phase_inverse
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hsky : T_4_3_canonical_family_tractor_data)
    (hfield : T_4_3_incidence_velocity_field)
    (hspin : T_4_3_phase_spin_coordinates)
    (hfi : T_4_3_fiber_velocity_inverse)
    (hinv : T_4_3_fiberwise_inverse_chart)
    (hC : T_holo_contDiffOn)
    (hcut : T_4_3_two_sided_ray_slice)
    (hpolar : T_4_3_incidence_hilbert_polar)
    (hdesc : T_4_3_hilbert_contact_descent)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    {κ : Type} {U' O' φ' α' c' Q' G' H' I' Y' T'}
    (hcan : IsCanonicalRayOf Λ g (U', O', φ', α', c', Q', G', H', I', Y', T')) :
    ∃ (lab : κ ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (ρ r r₁ K Tm : ℝ),
      0 < r₁ ∧ 5 * r₁ ≤ r ∧ 3 * r ≤ Tm ∧ r < ρ ∧ 0 < K ∧
      IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
      (∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
        (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0) ∧
      (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F x).mulVec (nullDir d z)‖ < K) ∧
      (∀ j, U' j = canonChart r (lab j)) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) ∧
      (∀ x : Point, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ),
        (Q' x a b z).2 ∈ U' (Q' x a b z).1 ∧ ∃ s τ : ℂ, s ≠ 0 ∧
          canonHitAt F γ Tm x
            ((F x).mulVec (nullDir ((p1Normal a z.1).1, (p1Normal b z.2).1)
              ((p1Normal a z.1).2, (p1Normal b z.2).2)))
            (lab (Q' x a b z).1) (Q' x a b z).2 s τ) ∧
      (∀ i j w w', w ∈ U' i → w' ∈ U' j →
        (AtlasSame O' φ' (i, w) (j, w') ↔ ∃ b τ, canonHitAt F γ Tm
          (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ)) ∧
      ∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (P : RayIncidencePatch ι κ)
        (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (s : MPt × (ℂ × ℂ) → ℂ),
        let i := P.sourceChart
        let d := lab P.targetChart
        let p := (p1Hat d.1, p1Hat d.2)
        let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
        let V := fun u : MPt × (ℂ × ℂ) => deriv (fun t : ℂ => (P.box.symm (q u, t)).1) (u.1 p)
        P.sourceSpin = (a, b) ∧ IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z₀ ∧
        ContDiffAt ℂ 1 D (0, z₀) ∧ D (0, z₀) = hitDir (P.forward (q (0, z₀))) ∧
        ‖(D (0, z₀)).1‖ ≤ 1 ∧ ‖(D (0, z₀)).2‖ ≤ 1 ∧
        ∀ᶠ u in 𝓝 ((0 : MPt), z₀), DifferentiableAt ℂ V u ∧ V u p = 1 ∧ s u ≠ 0 ∧
          V u = s u • (F u.1).mulVec (nullDir d (D u)) ∧
          ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v : MPt,
            metricPair (g u.1) (V u) v = ν * skyKod C.phi C.alpha C.Q u.1 v a b u.2 i := by
  obtain ⟨lab, F, γ, _, ρ, r, r₁, K, Tm, hr₁, h5, h3, hrρ, hK, hF, hflow, hg, hbound, hU, hHil, hstay, hQ, hover,
    _, hself⟩ := hsky Λ g κ U' O' φ' α' c' Q' G' H' I' Y' T' hcan
  have hr : 0 < r := by linarith
  refine ⟨lab, F, γ, ρ, r, r₁, K, Tm, hr₁, h5, h3, hrρ, hK, hF, hflow, hg, hbound, hU, hstay, hQ, hover, ?_⟩
  intro a b z₀
  obtain ⟨i, c₀, e, h, D, s, he₀, he, heC, heiC, hh₀, hh, hhC, hhiC, hz₁, hz₂, hnear⟩ :=
    ac_recovered_phase_chart hBridge hfield hspin hfi hinv hC hObj hRec r F hr hF a b z₀
  let j := lab.symm c₀
  have hj : lab j = c₀ := lab.apply_symm_apply _
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
  let u₀ := ((0 : MPt), z₀)
  let y₀ := q u₀
  let S := fun y : Fin 5 → ℂ => e.symm (y, 0)
  have e₀ : e u₀ = (y₀, 0) := he _
  have h₀ : h u₀ = (0, D u₀) := hh _
  have hei : ContDiffAt ℂ 1 e.symm (e u₀) := by rw [e₀]; exact heiC.of_le (by decide)
  have hhi : ContDiffAt ℂ 1 h.symm (h u₀) := h₀ ▸ hhiC
  have epart (u : MPt × (ℂ × ℂ)) : (e u).2 = u.1 (p1Hat c₀.1, p1Hat c₀.2) :=
    congrArg (fun v : (Fin 5 → ℂ) × ℂ => v.2) (he u)
  have hpart (u : MPt × (ℂ × ℂ)) : (h u).1 = u.1 := by
    rw [hh u]
  have hb₁ : ‖(h u₀).2.1‖ ≤ 1 := by rw [h₀]; exact hz₁
  have hb₂ : ‖(h u₀).2.2‖ ≤ 1 := by rw [h₀]; exact hz₂
  obtain ⟨f, bk, hl, hrk⟩ := hcut c₀ z₀ r e h hr he₀ hh₀ epart hpart
    (heC.of_le (by decide)) hei hhC hhi hb₁ hb₂
  have hleft : (e u₀).1 = y₀ := congrArg Prod.fst e₀
  rw [hleft] at hl hrk
  have ht : Tendsto (fun y : Fin 5 → ℂ => (y, (0 : ℂ))) (𝓝 y₀) (𝓝 (e u₀)) :=
    e₀ ▸ (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hs : Tendsto S (𝓝 y₀) (𝓝 u₀) := by
    have hcomp := hei.continuousAt.tendsto.comp ht
    change Tendsto S (𝓝 y₀) (𝓝 (e.symm (e u₀))) at hcomp
    rwa [e.left_inv he₀] at hcomp
  have htar := ht.eventually (e.open_target.mem_nhds (e.map_source he₀))
  let p := (p1Hat c₀.1, p1Hat c₀.2)
  let V := fun u : MPt × (ℂ × ℂ) => deriv (fun t : ℂ => (e.symm (q u, t)).1) (u.1 p)
  have hbase0 : Tendsto (fun y => (S y).1) (𝓝 y₀) (𝓝 (0 : MPt)) :=
    (continuous_fst.continuousAt (x := u₀)).tendsto.comp hs
  have hpol := hpolar ι C.U C.O C.phi C.alpha C.c C.Q hObj.1
  have hbld : ∀ᶠ y in 𝓝 y₀, (S y).1 ∈ Metric.ball (0 : MPt) ρ :=
    hbase0.eventually (Metric.ball_mem_nhds _ (lt_trans hr hrρ))
  have hsmall : ∀ᶠ y in 𝓝 y₀, (S y).1 ∈ Metric.ball (0 : MPt) r₁ :=
    hbase0.eventually (Metric.ball_mem_nhds _ hr₁)
  have hiden : ∀ᶠ y in 𝓝 y₀, q (S y) = y ∧ hitBase c₀ (f y) = (S y).1 := by
    filter_upwards [hl, htar] with y hy ht'
    have heq := (he (S y)).symm.trans (e.right_inv ht')
    exact ⟨congrArg Prod.fst heq, congrArg Prod.fst (hy.2.2.2.trans (hh (S y)))⟩
  have dc : ContDiffAt ℂ 1 D u₀ := by
    have eq : D = fun u => (h u).2 := funext fun u => (congrArg Prod.snd (hh u)).symm
    rw [eq]; exact hhC.snd
  have cen : D u₀ = hitDir (f y₀) := by
    have back : S y₀ = u₀ := by change e.symm (y₀, 0) = u₀; rw [← e₀, e.left_inv he₀]
    have hit : (hitBase c₀ (f y₀), hitDir (f y₀)) = h (S y₀) := hl.self_of_nhds.2.2.2
    rw [back, hh u₀] at hit
    exact (congrArg Prod.snd hit).symm
  have realPolar : ∀ᶠ u in 𝓝 u₀, ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v : MPt,
      metricPair (g u.1) (V u) v = ν * skyKod C.phi C.alpha C.Q u.1 v a b u.2 i := by
    have baseTendsto : Tendsto (fun u : MPt × (ℂ × ℂ) => u.1) (𝓝 u₀) (𝓝 (0 : MPt)) :=
      continuous_fst.continuousAt.tendsto
    have radius : ∀ᶠ u in 𝓝 u₀, u.1 ∈ Metric.ball (0 : MPt) ρ :=
      baseTendsto.eventually (Metric.ball_mem_nhds _ (lt_trans hr hrρ))
    filter_upwards [hnear.eventually_nhds, baseTendsto.eventually hpol, radius] with u hu hpy hb
    have hph := hu.self_of_nhds
    have hslice : Tendsto (fun z : ℂ × ℂ => (u.1, z)) (𝓝 u.2) (𝓝 u) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have dvel := hph.2.2.2.2.2.1.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2).differentiableAt
    have hmet := hg u.1 (mem_ball_zero_iff.mp hb)
    obtain ⟨ν, hν, heq⟩ := hpy a b u.2 i (hu.mono fun _ h => h.1)
      hph.2.2.2.2.1 (g u.1) (fun z => V (u.1, z)) p hmet.2.1 hmet.2.2 dvel
      ((hslice.eventually hu).mono fun _ h => ⟨h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    refine ⟨ν, hν, ?_⟩
    intro v
    have hdx : HasFDerivAt (fun t : MPt => q (t, u.2))
        ((fderiv ℂ q u).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) u.1 :=
      HasFDerivAt.comp (g := q) (f := fun t : MPt => (t, u.2)) u.1
        (show HasFDerivAt q (fderiv ℂ q u) u from
          (hph.2.2.2.2.1.differentiableAt (by decide)).hasFDerivAt)
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) u.1 u.2)
    change metricPair (g u.1) (V u) v = ν * C.alpha i (q u) (fderiv ℂ (fun t => q (t, u.2)) u.1 v)
    rw [hdx.fderiv]
    exact heq (v, 0)
  have phaseWitness : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ V u ∧ V u p = 1 ∧ s u ≠ 0 ∧
      V u = s u • (F u.1).mulVec (nullDir (lab j) (D u)) ∧
      ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v : MPt, metricPair (g u.1) (V u) v = ν * skyKod C.phi C.alpha C.Q u.1 v a b u.2 i := by
    filter_upwards [hnear, realPolar] with u hu hpol'
    refine ⟨hu.2.2.2.2.2.1, hu.2.2.1, hu.2.1, ?_, hpol'⟩
    simpa only [hj] using hu.2.2.2.1
  refine ⟨⟨(a, b), i, j, e, f, bk⟩, D, s, rfl, ?_, dc, cen, hz₁, hz₂, ?_⟩
  · refine ⟨he₀, by simpa only [hj] using he, heC, heiC, hnear.mono (fun _ h => h.1), ?_, ?_⟩
    · filter_upwards [hl, hs.eventually hnear.eventually_nhds, htar, hbase0.eventually hpol, hbld,
        hiden.eventually_nhds, ht.eventually (hei.eventually (by decide)), hsmall]
        with y hy hlph ht' hpy hb hyid hei' hsm
      have hph := hlph.self_of_nhds
      have eread : e (S y) = (y, 0) := e.right_inv ht'
      have hxy := (he (S y)).symm.trans eread
      have hq : q (S y) = y := congrArg Prod.fst hxy
      have hp : (S y).1 (p1Hat c₀.1, p1Hat c₀.2) = 0 := congrArg Prod.snd hxy
      have hbase := hy.2.2.2.trans (hh (S y))
      have hx : hitBase c₀ (f y) = (S y).1 := congrArg (fun v : MPt × (ℂ × ℂ) => v.1) hbase
      have hz : hitDir (f y) = D (S y) := congrArg (fun v : MPt × (ℂ × ℂ) => v.2) hbase
      have hA := hObj.1.1
      have hUmem : y ∈ C.U i := by
        rw [← hq]
        exact (hA.2.1 i (C.Q (S y).1 a b (S y).2).1).2
          (hA.2.2.2.2.1 (C.Q (S y).1 a b (S y).2).1 i hph.1)
      refine ⟨hUmem, ⟨hph.1, hq⟩, hy.1, hy.2.1, ?_, ?_, ?_, ⟨s (S y), hph.2.1, ?_⟩, ?_⟩
      · simpa only [hU, hj] using hy.2.2.1
      · simpa only [hj] using hx
      · have hw' : f y ∈ U' j := by simpa only [hU, hj] using hy.2.2.1
        have hbx : hitBase (lab j) (f y) = (S y).1 := by simpa only [hj] using hx
        have he' := hself j (f y) hw' (hbx ▸ mem_ball_zero_iff.mp hsm)
        simpa only [hbx] using he'
      · have hline := hph.2.2.2.1
        change deriv (fun t : ℂ => (e.symm (q (S y), t)).1) ((S y).1 (p1Hat c₀.1, p1Hat c₀.2)) =
          s (S y) • (F (S y).1).mulVec (nullDir c₀ (D (S y))) at hline
        rw [hq, hp] at hline
        simpa only [hj, canonDir, hx, hz] using hline
      · let u := S y
        have hslice : Tendsto (fun z : ℂ × ℂ => (u.1, z)) (𝓝 u.2) (𝓝 u) :=
          (continuous_const.prodMk continuous_id).continuousAt.tendsto
        have dvel := hph.2.2.2.2.2.1.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2).differentiableAt
        have hmet := hg u.1 (mem_ball_zero_iff.mp hb)
        obtain ⟨μ, hμ, heq⟩ := hpy a b u.2 i (hlph.mono fun _ h => h.1)
          hph.2.2.2.2.1 (g u.1) (fun z => V (u.1, z)) p hmet.2.1 hmet.2.2 dvel
          ((hslice.eventually hlph).mono fun w hw => ⟨hw.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩)
        have dcut : DifferentiableAt ℂ (fun w : Fin 5 → ℂ => (w, (0 : ℂ))) y :=
          differentiableAt_id.prodMk (differentiableAt_const _)
        have de : DifferentiableAt ℂ e.symm (y, 0) := hei'.differentiableAt (by decide)
        have dS : DifferentiableAt ℂ S y := de.comp y dcut
        have hE : V u = s u • canonDir F c₀ (f y) := by
          rw [canonDir, hx, hz]; exact hph.2.2.2.1
        have hc' (δ : Fin 5 → ℂ) : α' j (f y) δ =
            metricPair (g (hitBase c₀ (f y))) (canonDir F c₀ (f y)) (hitBase c₀ δ) := by
          have hjw : f y ∈ U' j := by simpa only [hU, hj] using hy.2.2.1
          simpa only [hj] using hHil j (f y) hjw δ
        have hpair (v : MPt × (ℂ × ℂ)) : metricPair (g u.1) (V u) v.1 = μ * C.alpha i y (fderiv ℂ q u v) := by
          have he' := heq v
          change metricPair (g u.1) (V u) v.1 = μ * C.alpha i (q u) (fderiv ℂ q u v) at he'
          rw [show q u = y from hq] at he'
          exact he'
        refine ⟨⟨μ / s u, div_ne_zero hμ hph.2.1, hdesc c₀ g F q S f y (C.alpha i y) (α' j (f y))
          (V u) (s u) μ (hph.2.2.2.2.1.differentiableAt (by decide)) dS hy.1 hyid hph.2.1 hμ hE hpair hc'⟩,
          μ, hμ, ?_⟩
        intro v
        have hlaunch : V u = deriv (fun t : ℂ => (e.symm (y, t)).1) 0 := by
          change deriv (fun t : ℂ => (e.symm (q (S y), t)).1) ((S y).1 (p1Hat c₀.1, p1Hat c₀.2)) = _
          rw [hq, hp]
        have hdx : HasFDerivAt (fun t : MPt => q (t, u.2))
            ((fderiv ℂ q u).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) u.1 :=
          HasFDerivAt.comp (g := q) (f := fun t : MPt => (t, u.2)) u.1
            (show HasFDerivAt q (fderiv ℂ q u) u from
              (hph.2.2.2.2.1.differentiableAt (by decide)).hasFDerivAt)
            (hasFDerivAt_prodMk_left (𝕜 := ℂ) u.1 u.2)
        change metricPair (g u.1) (deriv (fun t : ℂ => (e.symm (y, t)).1) 0) v =
          μ * C.alpha i (q u) (fderiv ℂ (fun x' => q (x', u.2)) u.1 v)
        rw [← hlaunch, hdx.fderiv]
        change metricPair (g u.1) (V u) v = μ * C.alpha i (q u) (fderiv ℂ q u (v, 0))
        rw [show q u = y from hq]
        exact hpair (v, 0)
    · filter_upwards [hrk] with w hw
      exact ⟨hw.1, hw.2.1, by simpa only [hU, hj] using hw.2.2.1⟩
  · simpa only [hj] using phaseWitness

private lemma ac_fixed_incidence_plaque
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hbox : T_4_3_box_normalized_velocity)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (p : Index)
    (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
    (hs : ((0 : MPt), z₀) ∈ e.source)
    (he : ∀ u, e u = (atlasCoord C.phi (C.Q u.1 a b u.2) i, u.1 p))
    (hc : ContDiffAt ℂ 2 e.symm (atlasCoord C.phi (C.Q 0 a b z₀) i, 0))
    (hin : ∀ᶠ u in 𝓝 ((0 : MPt), z₀), AtlasInChart C.O (C.Q u.1 a b u.2) i) :
    let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
    let y₀ := q (0, z₀)
    let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
    let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).2
    ∀ᶠ u in 𝓝 (y₀, (0 : ℂ)),
      AnalyticAt ℂ (X u.1) u.2 ∧ X u.1 u.2 p = u.2 ∧
      (AtlasInChart C.O (C.Q (X u.1 u.2) a b (Z u.1 u.2)) i ∧ q (X u.1 u.2, Z u.1 u.2) = u.1) ∧
      deriv (X u.1) u.2 p = 1 ∧
      metricPair (g (X u.1 u.2)) (deriv (X u.1) u.2) (deriv (X u.1) u.2) = 0 ∧
      ∃ k : ℂ, deriv (deriv (X u.1)) u.2 +
        christoffelAction g (X u.1 u.2) (deriv (X u.1) u.2) (deriv (X u.1) u.2) =
          k • deriv (X u.1) u.2 := by
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
  let y₀ := q (0, z₀)
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
  let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).2
  let u₀ := ((0 : MPt), z₀)
  let w₀ := (y₀, (0 : ℂ))
  have e₀ : e u₀ = w₀ := he _
  have ht : w₀ ∈ e.target := e₀ ▸ e.map_source hs
  have eb : e.symm w₀ = u₀ := by rw [← e₀, e.left_inv hs]
  have et : Tendsto e.symm (𝓝 w₀) (𝓝 u₀) := eb ▸ hc.continuousAt.tendsto
  have ex := (continuous_fst.continuousAt (x := u₀)).tendsto.comp et
  have hd := hbox q p e y₀ 0 ht he hc
  have hp := ac_qfiber_null_pregeodesic hBridge hObj hRec
  filter_upwards [hd, et.eventually hin, ex.eventually hp] with u hu hmem hpt
  obtain ⟨_, hv, hX, hZ, hlocal⟩ := hu
  have here := hlocal.self_of_nhds
  have hreg : (deriv (X u.1) u.2, deriv (Z u.1) u.2) ≠ 0 := by
    intro h0
    exact one_ne_zero (hv.symm.trans (congrArg (fun v : MPt × (ℂ × ℂ) => v.1 p) h0))
  have hsame : ∀ᶠ t in 𝓝 u.2, q (X u.1 t, Z u.1 t) = q (X u.1 u.2, Z u.1 u.2) := by
    filter_upwards [hlocal] with t ht'
    exact ht'.1.trans here.1.symm
  have hphys := hpt a b i (X u.1) (Z u.1) u.2 rfl hmem hX hZ hreg hsame
  exact ⟨hX, here.2, ⟨hmem, here.1⟩, hv, hphys.2.1, hphys.2.2⟩

private lemma ac_incidence_plaque_canonical_flow
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hbox : T_4_3_box_normalized_velocity)
    (hfam : T_4_3_family_flow_in_plaque)
    (hc : T_4_3_family_flow_component)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K Tm : ℝ) (_hR : 0 < R) (hρ : R < ρ) (hT : 0 < Tm)
    (hF : IsRadialFrameOn g R F) (hflow : IsGeodesicFlowOn g R K Tm γ)
    (hg : ∀ x : Point, ‖x‖ < ρ → (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0)
    (hbound : ∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K)
    (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (d : Bool × Bool)
    (w : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
    (hs : ((0 : MPt), z₀) ∈ e.source)
    (he : ∀ u, e u = (atlasCoord C.phi (C.Q u.1 a b u.2) i, u.1 (p1Hat d.1, p1Hat d.2)))
    (hec : ContDiffAt ℂ 2 e.symm (atlasCoord C.phi (C.Q 0 a b z₀) i, 0))
    (hin : ∀ᶠ u in 𝓝 ((0 : MPt), z₀), AtlasInChart C.O (C.Q u.1 a b u.2) i)
    (hw : ∀ᶠ y in 𝓝 (atlasCoord C.phi (C.Q 0 a b z₀) i),
      DifferentiableAt ℂ w y ∧ w y ∈ canonChart R d ∧
      hitBase d (w y) = (e.symm (y, 0)).1 ∧
      ∃ t : ℂ, t ≠ 0 ∧ deriv (fun s : ℂ => (e.symm (y, s)).1) 0 = t • canonDir F d (w y)) :
    let p := (p1Hat d.1, p1Hat d.2)
    let y₀ := atlasCoord C.phi (C.Q 0 a b z₀) i
    let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
    let f := fun (y : Fin 5 → ℂ) (t : ℂ) => γ (hitBase d (w y)) (canonDir F d (w y)) t
    let h := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
    ContDiffAt ℂ 1 h (y₀, 0) ∧ h (y₀, 0) = 0 ∧ deriv (fun t => h (y₀, t)) 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 (y₀, (0 : ℂ)),
      f u.1 u.2 = X u.1 (h u) ∧
      deriv (f u.1) u.2 = (deriv (f u.1) u.2 p) • deriv (X u.1) (h u) := by
  let p := (p1Hat d.1, p1Hat d.2)
  let y₀ := atlasCoord C.phi (C.Q 0 a b z₀) i
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
  let f := fun (y : Fin 5 → ℂ) (t : ℂ) => γ (hitBase d (w y)) (canonDir F d (w y)) t
  let h := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
  let k := fun y => canonDir F d (w y)
  let x := fun y => hitBase d (w y)
  have hfix := ac_fixed_incidence_plaque hBridge hbox hObj hRec a b z₀ i p e hs he hec hin
  let u₀ := ((0 : MPt), z₀)
  have ez : e u₀ = (y₀, 0) := he _
  have eb : e.symm (y₀, 0) = u₀ := by rw [← ez, e.left_inv hs]
  have hx₀ : X y₀ 0 = 0 := congrArg Prod.fst eb
  have hpair : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ x y ∧ DifferentiableAt ℂ k y := by
    filter_upwards [hw] with y hy
    exact ⟨(ac_plaque_hitBase_diff d _).comp y hy.1, (ac_plaque_dir_diff g F R hF d _ hy.2.1.1).comp y hy.1⟩
  have hxs : x =ᶠ[𝓝 y₀] fun y => X y 0 := hw.mono fun _ hy => hy.2.2.1
  have hxsmall : x y₀ = 0 := hxs.self_of_nhds.trans hx₀
  have launch (y : Fin 5 → ℂ) (hy : w y ∈ canonChart R d) : ‖k y‖ < K :=
    hbound d (hitBase d (w y)) (hitDir (w y)) hy.1 hy.2.1 hy.2.2
  have ht := hc g γ R K Tm hflow hT x k y₀ p hw.self_of_nhds.2.1.1 (launch _ hw.self_of_nhds.2.1) hpair
  have curl := hfix.self_of_nhds.2.2.2.1
  obtain ⟨b₀, _, hv₀⟩ := hw.self_of_nhds.2.2.2
  have hk₀ : k y₀ p ≠ 0 := by
    intro hzero
    have val := congrFun hv₀ p
    change deriv (X y₀) 0 p = b₀ * k y₀ p at val
    rw [hzero, mul_zero] at val
    exact one_ne_zero (curl.symm.trans val)
  refine ⟨ht.1, ht.2.1.trans (congrFun hxsmall p), by rw [ht.2.2]; exact hk₀, ?_⟩
  have hxt : ContinuousAt (fun y => X y 0) y₀ :=
    hpair.self_of_nhds.1.continuousAt.congr_of_eventuallyEq hxs.symm
  have hpl : ∀ᶠ u in 𝓝 (y₀, (0 : ℂ)), AnalyticAt ℂ (X u.1) u.2 ∧ X u.1 u.2 p = u.2 ∧
      ∃ b : ℂ, deriv (deriv (X u.1)) u.2 +
        christoffelAction g (X u.1 u.2) (deriv (X u.1) u.2) (deriv (X u.1) u.2) =
          b • deriv (X u.1) u.2 := hfix.mono fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.2.2.2⟩
  have ht₀ : Tendsto (fun y : Fin 5 → ℂ => (y, (0 : ℂ))) (𝓝 y₀) (𝓝 (y₀, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hl : ∀ᶠ y in 𝓝 y₀, ‖X y 0‖ < ρ ∧ ‖X y 0‖ < R ∧ ‖k y‖ < K ∧
      deriv (X y) 0 ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ k y = a • deriv (X y) 0 := by
    filter_upwards [hw, ht₀.eventually hfix] with y hy hu
    have xR : ‖X y 0‖ < R := by change ‖(e.symm (y, 0)).1‖ < R; rw [← hy.2.2.1]; exact hy.2.1.1
    obtain ⟨b, hb, hbk⟩ := hy.2.2.2
    refine ⟨xR.trans hρ, xR, launch _ hy.2.1, ?_, b⁻¹, inv_ne_zero hb, ?_⟩
    · exact fun hzero => one_ne_zero (hu.2.2.2.1.symm.trans (congrFun hzero p))
    · rw [hbk, smul_smul, inv_mul_cancel₀ hb, one_smul]
  obtain ⟨δ, hδ, hall⟩ := hfam g γ ρ R K Tm hg hflow hT X k p y₀ hxt hpair.self_of_nhds.2.continuousAt hpl hl
  have hne : ∀ᶠ u in 𝓝 (y₀, (0 : ℂ)), u.1 ∈ ball y₀ δ ∧ u.2 ∈ ball (0 : ℂ) δ :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  filter_upwards [hne, (continuous_fst.continuousAt (x := (y₀, (0 : ℂ)))).tendsto.eventually hxs] with u hu heq
  have hstart : f u.1 = γ (X u.1 0) (k u.1) := by
    change γ (x u.1) (k u.1) = γ (X u.1 0) (k u.1); rw [heq]
  change f u.1 u.2 = X u.1 (f u.1 u.2 p) ∧
    deriv (f u.1) u.2 = (deriv (f u.1) u.2 p) • deriv (X u.1) (f u.1 u.2 p)
  rw [hstart]
  exact hall u.1 hu.1 u.2 hu.2

private lemma ac_incidence_cut_overlap
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hbox : T_4_3_box_normalized_velocity)
    (hfam : T_4_3_family_flow_in_plaque)
    (hc : T_4_3_family_flow_component)
    (hcuts : T_4_3_two_incidence_cuts)
    (hhit : T_4_3_charted_plaque_hit)
    (hback : T_4_3_plaque_inverse_overlap)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    {κ : Type} {U' : κ → Set (Fin 5 → ℂ)} {O' φ'} (lab : κ ≃ Bool × Bool)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K Tm : ℝ) (_hR : 0 < R) (hρ : R < ρ) (hT : 0 < Tm)
    (hF : IsRadialFrameOn g R F) (hf : IsGeodesicFlowOn g R K Tm γ)
    (hg : ∀ x : Point, ‖x‖ < ρ → (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0)
    (hv : ∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K)
    (hU : ∀ k, U' k = canonChart R (lab k))
    (htarget : ∀ k l u w, u ∈ U' k → w ∈ U' l →
      (∃ b τ, canonHitAt F γ Tm (hitBase (lab k) u) (canonDir F (lab k) u) (lab l) w b τ) →
      AtlasSame O' φ' (k, u) (l, w))
    (a b a' b' : Bool) (z z' : ℂ × ℂ) (i j : ι) (k l : κ)
    (e e' : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
    (w w' bk' : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hsame : AtlasSame C.O C.phi (C.Q 0 a' b' z') (C.Q 0 a b z))
    (hi : ∀ᶠ u in 𝓝 ((0 : MPt), z), AtlasInChart C.O (C.Q u.1 a b u.2) i)
    (hj : ∀ᶠ u in 𝓝 ((0 : MPt), z'), AtlasInChart C.O (C.Q u.1 a' b' u.2) j)
    (he : ((0 : MPt), z) ∈ e.source) (he' : ((0 : MPt), z') ∈ e'.source)
    (heq : ∀ u, e u = (atlasCoord C.phi (C.Q u.1 a b u.2) i, u.1 (p1Hat (lab k).1, p1Hat (lab k).2)))
    (heq' : ∀ u, e' u = (atlasCoord C.phi (C.Q u.1 a' b' u.2) j, u.1 (p1Hat (lab l).1, p1Hat (lab l).2)))
    (hd : ContDiffAt ℂ 2 e.symm (atlasCoord C.phi (C.Q 0 a b z) i, 0))
    (hd' : ContDiffAt ℂ 2 e'.symm (atlasCoord C.phi (C.Q 0 a' b' z') j, 0))
    (hw : ∀ᶠ y in 𝓝 (atlasCoord C.phi (C.Q 0 a b z) i),
      DifferentiableAt ℂ w y ∧ w y ∈ U' k ∧
      hitBase (lab k) (w y) = (e.symm (y, 0)).1 ∧
      ∃ t : ℂ, t ≠ 0 ∧ deriv (fun s : ℂ => (e.symm (y, s)).1) 0 = t • canonDir F (lab k) (w y))
    (hw' : ∀ᶠ y in 𝓝 (atlasCoord C.phi (C.Q 0 a' b' z') j),
      bk' (w' y) = y ∧ w' y ∈ U' l ∧
      hitBase (lab l) (w' y) = (e'.symm (y, 0)).1 ∧
      ∃ t : ℂ, t ≠ 0 ∧ deriv (fun s : ℂ => (e'.symm (y, s)).1) 0 = t • canonDir F (lab l) (w' y)) :
    ∀ᶠ u in 𝓝 (atlasCoord C.phi (C.Q 0 a b z) i, atlasCoord C.phi (C.Q 0 a' b' z') j),
      AtlasSame C.O C.phi (i, u.1) (j, u.2) ↔ AtlasSame O' φ' (k, w u.1) (l, w' u.2) := by
  let p := (p1Hat (lab k).1, p1Hat (lab k).2)
  let p' := (p1Hat (lab l).1, p1Hat (lab l).2)
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
  let q' := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a' b' u.2) j
  let y₀ := q (0, z)
  let y₀' := q' (0, z')
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
  let X' := fun (y : Fin 5 → ℂ) (t : ℂ) => (e'.symm (y, t)).1
  have ha := hObj.1.1
  have hs : AtlasSame C.O C.phi (C.Q 0 a b z) (i, y₀) := ⟨hi.self_of_nhds, rfl⟩
  have hs' : AtlasSame C.O C.phi (C.Q 0 a' b' z') (j, y₀') := ⟨hj.self_of_nhds, rfl⟩
  have center := ac_atlasSame_trans ha (ac_atlasSame_symm ha hs)
    (ac_atlasSame_trans ha (ac_atlasSame_symm ha hsame) hs')
  obtain ⟨dh, hh, reg, hpl⟩ := ac_incidence_plaque_canonical_flow hBridge hbox hfam hc hObj hRec
    F γ ρ R K Tm _hR hρ hT hF hf hg hv a b z i (lab k) w e he heq hd hi
    (hw.mono fun y h => ⟨h.1, by rw [← hU k]; exact h.2.1, h.2.2⟩)
  obtain ⟨ds, sz, hmatch⟩ := hcuts ι C.U C.O C.phi C.alpha C.c C.Q hObj.1 a b a' b' z z' i j p p' e e'
    hsame hi.self_of_nhds hj he he' heq heq' hd hd'
  have forward := hhit ι κ C.U C.O C.phi O' φ' U' lab F γ Tm i j k l p y₀ y₀' w w' X X'
    (fun y => X' y 0 p) ha center (htarget k l) hT dh hh reg hpl
    (hw.mono fun _ h => h.2.1) ds sz hmatch (hw'.mono fun _ h => h.2)
  have reverse := hback ι κ C.U C.O C.phi O' φ' i j k l y₀ y₀' w w' bk' ha center forward
    (hw'.mono fun _ h => h.1)
  filter_upwards [forward, reverse] with u h₁ h₂
  exact ⟨h₁, h₂⟩

private lemma ac_fixed_family_patch_compatibility
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hbox : T_4_3_box_normalized_velocity)
    (hfam : T_4_3_family_flow_in_plaque)
    (hc : T_4_3_family_flow_component)
    (hcuts : T_4_3_two_incidence_cuts)
    (hhit : T_4_3_charted_plaque_hit)
    (hback : T_4_3_plaque_inverse_overlap)
    (hread : T_4_3_incidence_patch_center)
    (hapart : T_4_3_distinct_plaque_centers)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    {κ : Type} {U' O' φ' α' c' Q' G' H' I' Y' T'}
    (hobj' : IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T')
    (lab : κ ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ r K Tm : ℝ) (hR : 0 < r) (hrρ : r < ρ) (hT : 0 < Tm)
    (hF : IsRadialFrameOn g r F) (hflow : IsGeodesicFlowOn g r K Tm γ)
    (hg : ∀ x : Point, ‖x‖ < ρ → (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0)
    (hbound : ∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K)
    (hU : ∀ j, U' j = canonChart r (lab j))
    (hover : ∀ i j w w', w ∈ U' i → w' ∈ U' j →
      (AtlasSame O' φ' (i, w) (j, w') ↔ ∃ b τ, canonHitAt F γ Tm
        (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ))
    (B : MPt →ₗ[ℂ] MPt)
    (hB : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 a b z) i →
      ∀ (d : Bool × Bool) (w : ℂ × ℂ) (v : MPt),
        (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g 0) v u = ν * skyKod C.phi C.alpha C.Q 0 u a b z i) →
        (∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d w) →
        ∃ t : ℂ, t ≠ 0 ∧ B (nullDir (a, b) z) = t • nullDir d w)
    (hrel : ∀ s z d w s' z' d' w',
      (∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w) →
      (∃ t : ℂ, t ≠ 0 ∧ B (nullDir s' z') = t • nullDir d' w') →
      (P1P1Same s.1 s.2 z s'.1 s'.2 z' ↔ P1P1Same d.1 d.2 w d'.1 d'.2 w'))
    (P P' : RayIncidencePatch ι κ) (z z' : ℂ × ℂ)
    (H₁ : IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z)
    (H₂ : IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P' z') :
    let y := atlasCoord C.phi (C.Q 0 P.sourceSpin.1 P.sourceSpin.2 z) P.sourceChart
    let y' := atlasCoord C.phi (C.Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z') P'.sourceChart
    ∀ᶠ u in 𝓝 (y, y'),
      AtlasSame C.O C.phi (P.sourceChart, u.1) (P'.sourceChart, u.2) ↔
      AtlasSame O' φ' (P.targetChart, P.forward u.1) (P'.targetChart, P'.forward u.2) := by
  let q := C.Q 0 P.sourceSpin.1 P.sourceSpin.2 z
  let q' := C.Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z'
  let y := atlasCoord C.phi q P.sourceChart
  let y' := atlasCoord C.phi q' P'.sourceChart
  have first := hread ι κ g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z hF.1 H₁
  have second := hread ι κ g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P' z' hF.1 H₂
  obtain ⟨sq, tq, v, pv, sv⟩ := first
  obtain ⟨sq', tq', v', pv', sv'⟩ := second
  obtain ⟨he, heq, _, hI, hin, hf, _⟩ := H₁
  obtain ⟨he', heq', _, hI', hin', hfb, _⟩ := H₂
  have ha := hObj.1.1
  have ha' := hobj'.1.1.1
  by_cases hsame : AtlasSame C.O C.phi q' q
  · apply ac_incidence_cut_overlap hBridge hbox hfam hc hcuts hhit hback hObj hRec
      lab F γ ρ r K Tm hR hrρ hT hF hflow hg hbound hU (fun k l u w hu hw => (hover k l u w hu hw).2)
      P.sourceSpin.1 P.sourceSpin.2 P'.sourceSpin.1 P'.sourceSpin.2 z z' P.sourceChart P'.sourceChart
      P.targetChart P'.targetChart P.box P'.box P.forward P'.forward P'.backward
      hsame hin hin' he he' heq heq' hI hI'
    · filter_upwards [hf] with t h
      obtain ⟨_, _, hd, _, hm, hp, _, hv, _⟩ := h
      exact ⟨hd, hm, hp, hv⟩
    · filter_upwards [hfb] with t h
      obtain ⟨_, _, _, hi, hm, hp, _, hv, _⟩ := h
      exact ⟨hi, hm, hp, hv⟩
  · have hs : ¬ AtlasSame C.O C.phi (P.sourceChart, y) (P'.sourceChart, y') := by
      intro h
      exact hsame (ac_atlasSame_symm ha (ac_atlasSame_trans ha sq (ac_atlasSame_trans ha h (ac_atlasSame_symm ha sq'))))
    have ht : ¬ AtlasSame O' φ' (P.targetChart, P.forward y) (P'.targetChart, P'.forward y') := by
      intro h
      have hQ := ac_atlasSame_trans ha' (ac_atlasSame_symm ha' tq) (ac_atlasSame_trans ha' h tq')
      have htarget := hobj'.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hQ
      have e₁ := hB _ _ _ _ sq.1 _ _ v pv sv
      have e₂ := hB _ _ _ _ sq'.1 _ _ v' pv' sv'
      have hsource := (hrel _ _ _ _ _ _ _ _ e₁ e₂).2 htarget
      have Qsame := hObj.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hsource
      exact hsame (ac_atlasSame_symm ha Qsame)
    obtain ⟨um, _, df, _, wm, _⟩ := hf.self_of_nhds
    obtain ⟨um', _, df', _, wm', _⟩ := hfb.self_of_nhds
    have Hsep := hapart ι κ C.U C.O C.phi U' O' φ' P.sourceChart P'.sourceChart P.targetChart P'.targetChart
      y y' P.forward P'.forward ha ha' um um' wm wm' df df' hs ht
    exact Hsep.mono fun _ h => ⟨fun h₁ => (h.1 h₁).elim, fun h₂ => (h.2 h₂).elim⟩

private lemma ac_fixed_phase_contact_glue
    (hfinite : T_4_3_finite_comparison_cores)
    (hshrink : T_4_3_compact_biholomorphic_patches)
    (hglue : T_4_3_atlas_patch_inverse)
    (hread : T_4_3_incidence_patch_center)
    (hline : T_4_3_segre_chart_lines)
    (hcontact : T_4_3_contact_change_target_chart)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    (g : MetricField)
    {κ : Type} {U' O' φ' α' c' Q' G' H' I' Y' T'}
    (hobj' : IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T')
    (F : Point → Matrix Index Index ℂ) (lab : κ ≃ Bool × Bool) (B : MPt →ₗ[ℂ] MPt)
    (hF : F 0 = 1)
    (hB : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 a b z) i →
      ∀ (d : Bool × Bool) (w : ℂ × ℂ) (v : MPt),
        (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g 0) v u = ν * skyKod C.phi C.alpha C.Q 0 u a b z i) →
        (∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d w) →
        ∃ t : ℂ, t ≠ 0 ∧ B (nullDir (a, b) z) = t • nullDir d w)
    (sur : ∀ d w, ∃ s z, ∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w)
    (proj : ∀ s z d w s' z' d' w',
      (∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w) →
      (∃ t : ℂ, t ≠ 0 ∧ B (nullDir s' z') = t • nullDir d' w') →
      (P1P1Same s.1 s.2 z s'.1 s'.2 z' ↔ P1P1Same d.1 d.2 w d'.1 d'.2 w'))
    (boxes : ∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ P : RayIncidencePatch ι κ,
      P.sourceSpin = s ∧ IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z)
    (compat : ∀ (P P' : RayIncidencePatch ι κ) (z z' : ℂ × ℂ),
      IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z →
      IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P' z' →
      ∀ᶠ u in 𝓝 (atlasCoord C.phi (C.Q 0 P.sourceSpin.1 P.sourceSpin.2 z) P.sourceChart,
        atlasCoord C.phi (C.Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z') P'.sourceChart),
        AtlasSame C.O C.phi (P.sourceChart, u.1) (P'.sourceChart, u.2) ↔
        AtlasSame O' φ' (P.targetChart, P.forward u.1) (P'.targetChart, P'.forward u.2)) :
    ∃ (V : ι → Set (Fin 5 → ℂ)) (W : κ → Set (Fin 5 → ℂ))
      (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (bk : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
      IsAtlasNbhd C.U C.O C.phi V {p | ∃ a b z, p = C.Q 0 a b z} ∧
      IsAtlasNbhd U' O' φ' W {q | ∃ a b z, q = Q' 0 a b z} ∧
      IsAtlasMapOn C.O C.phi O' φ' V f ∧ IsAtlasMapOn O' φ' C.O C.phi W bk ∧
      (∀ p q, AtlasMapsTo C.O C.phi O' φ' V f p q ↔ AtlasMapsTo O' φ' C.O C.phi W bk q p) ∧
      (∀ i y j, y ∈ V i → AtlasInChart O' (f (i, y)) j →
        ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (atlasCoord φ' (f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord φ' (f (i, u)) j) y v) = μ * C.alpha i y v) ∧
      ∀ (P : RayIncidencePatch ι κ) (z : ℂ × ℂ),
        IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z →
        ∀ᶠ u in 𝓝 ((0 : MPt), z),
          AtlasMapsTo C.O C.phi O' φ' V f (C.Q u.1 P.sourceSpin.1 P.sourceSpin.2 u.2)
            (P.targetChart, P.forward (atlasCoord C.phi (C.Q u.1 P.sourceSpin.1 P.sourceSpin.2 u.2) P.sourceChart)) := by
  classical
  let Rel := fun (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
    ∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w
  obtain ⟨A, inst, P, K, D, hD, actual, cover⟩ :=
    hfinite ι κ g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab boxes
  let i := fun a : A => (P a).sourceChart
  let j := fun a : A => (P a).targetChart
  let f₀ := fun a : A => (P a).forward
  let b₀ := fun a : A => (P a).backward
  obtain ⟨D₁, D₂, core, region, fr, br, hpair⟩ := @hshrink ι κ A inst C.U C.O C.phi U' O' φ' i j K D f₀ b₀
    (by
      intro a
      obtain ⟨kc, op, sub, um, d, loc⟩ := hD a
      refine ⟨kc, op, sub, um, d, ?_⟩
      intro x hx
      obtain ⟨u, inv, db, hr, _⟩ := loc x hx
      exact ⟨u, inv, db, hr⟩)
    (by
      intro a b x hx y hy
      obtain ⟨z, hp, rfl⟩ := actual a x hx
      obtain ⟨z', hp', rfl⟩ := actual b y hy
      exact compat (P a) (P b) z z' hp hp')
  let V := fun s => ⋃ a : {a : A // i a = s}, D₁ a.val
  let W := fun s => ⋃ a : {a : A // j a = s}, D₂ a.val
  obtain ⟨f, bk, hV, hW, mf, mb, rf, _, inv⟩ := hglue ι κ A (C.Q 0 false false (0, 0)).1
    (Q' 0 false false (0, 0)).1 C.U C.O C.phi U' O' φ' i j D₁ D₂ f₀ b₀ hObj.1.1 hobj'.1.1.1 region fr br hpair
  let sky := fun s : Bool × Bool => C.Q 0 s.1 s.2
  let sky' := fun d : Bool × Bool => Q' 0 d.1 d.2
  have fw (s : Bool × Bool) (z : ℂ × ℂ) : ∃ d w, Rel s z d w ∧
      AtlasMapsTo C.O C.phi O' φ' V f (sky s z) (sky' d w) := by
    obtain ⟨a, za, ss, valid, hx⟩ := cover s z
    let P₁ := P a
    let y := atlasCoord C.phi (sky P₁.sourceSpin za) (i a)
    obtain ⟨sp, tp, v, hpol, hvel⟩ := hread ι κ g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P₁ za hF valid
    let d := lab (j a)
    let w := hitDir (f₀ a y)
    obtain ⟨t, ht, he⟩ := hB P₁.sourceSpin.1 P₁.sourceSpin.2 za (i a) sp.1 d w v hpol hvel
    obtain ⟨b, hb, hzs⟩ := (hline.1 s P₁.sourceSpin z za).mp ss
    have hy : y ∈ D₁ a := (core a).1 hx
    refine ⟨d, w, ⟨b * t, mul_ne_zero hb ht, ?_⟩, (i a, y), ?_, mem_iUnion.mpr ⟨⟨a, rfl⟩, hy⟩, ?_⟩
    · rw [hzs, map_smul, he, smul_smul]
    · exact ac_atlasSame_trans hObj.1.1 (hObj.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ ss) sp
    · exact ac_atlasSame_trans hobj'.1.1.1 (rf a y hy) tp
  have bw (d : Bool × Bool) (w : ℂ × ℂ) : ∃ s z, Rel s z d w ∧
      AtlasMapsTo O' φ' C.O C.phi W bk (sky' d w) (sky s z) := by
    obtain ⟨s, z, rel⟩ := sur d w
    obtain ⟨d₁, w₁, rel₁, m⟩ := fw s z
    have hss : P1P1Same s.1 s.2 z s.1 s.2 z := ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hdd := (proj s z d₁ w₁ s z d w rel₁ rel).1 hss
    have eq := hobj'.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hdd
    obtain ⟨p, hp, hm, hq⟩ := m
    exact ⟨s, z, rel, (inv _ _).mp ⟨p, hp, hm, ac_atlasSame_trans hobj'.1.1.1 hq eq⟩⟩
  refine ⟨V, W, f, bk, ⟨hV, ?_⟩, ⟨hW, ?_⟩, mf, mb, inv, ?_, ?_⟩
  · rintro _ ⟨a, b, z, rfl⟩
    obtain ⟨_, _, _, p, hp, hm, _⟩ := fw (a, b) z
    exact ⟨p, hp, hm⟩
  · rintro _ ⟨a, b, z, rfl⟩
    obtain ⟨_, _, _, p, hp, hm, _⟩ := bw (a, b) z
    exact ⟨p, hp, hm⟩
  · intro idx y l hy hl
    change y ∈ ⋃ b : {a : A // i a = idx}, D₁ b.val at hy
    obtain ⟨⟨a, hi⟩, hyPatch⟩ := mem_iUnion.mp hy
    change y ∈ D₁ a at hyPatch
    rw [← hi] at hl ⊢
    have hyD := (core a).2.1 hyPatch
    obtain ⟨_, _, _, _, d, h⟩ := hD a
    obtain ⟨_, _, _, _, μ, hμ, he⟩ := h y hyD
    have hyNear : ∀ᶠ y' in 𝓝 y, y' ∈ D₁ a := (region a).1.mem_nhds hyPatch
    have hm : ∀ᶠ y' in 𝓝 y, AtlasSame O' φ' (f (i a, y')) (j a, f₀ a y') :=
      hyNear.mono fun y' h' => rf a y' h'
    obtain ⟨_, hne, hline'⟩ := hcontact κ U' O' φ' α' c' hobj'.1.1.1 hobj'.1.1.2.1
      (fun x => f (i a, x)) (f₀ a) y (j a) (C.alpha (i a) y) μ
      (d.differentiableAt ((hD a).2.1.mem_nhds hyD)) hm hμ he l hl
    exact ⟨_, hne, hline'⟩
  · intro p z valid
    obtain ⟨a, w, ss, selected, coreHit⟩ := cover p.sourceSpin z
    let u₀ := ((0 : MPt), z)
    let Qp := fun u : MPt × (ℂ × ℂ) => C.Q u.1 p.sourceSpin.1 p.sourceSpin.2 u.2
    let q := fun u => atlasCoord C.phi (Qp u) p.sourceChart
    let y := atlasCoord C.phi (sky (P a).sourceSpin w) (i a)
    let Y := fun u => C.phi p.sourceChart (i a) (q u)
    have src := hObj.1.1
    have dst := hobj'.1.1.1
    have hp := (hread ι κ g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab p z hF valid).1
    have hp' := (hread ι κ g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab (P a) w hF selected).1
    have hs := hObj.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ ss
    have center : AtlasSame C.O C.phi (p.sourceChart, q u₀) (i a, y) :=
      ac_atlasSame_trans src (ac_atlasSame_symm src hp) (ac_atlasSame_trans src hs hp')
    have hy : Y u₀ = y := center.2
    have op : IsOpen (C.O p.sourceChart (i a)) := (src.2.1 _ _).1
    have hq_eq : q = fun u => (p.box u).1 := funext fun u => (congrArg Prod.fst (valid.2.1 u)).symm
    have dq : DifferentiableAt ℂ q u₀ := by
      rw [hq_eq]; exact valid.2.2.1.fst.differentiableAt (by decide)
    have dY : DifferentiableAt ℂ Y u₀ :=
      ((src.2.2.2.1 _ _).differentiableAt (op.mem_nhds center.1)).comp u₀ dq
    have tY : Tendsto Y (𝓝 u₀) (𝓝 y) := by rw [← hy]; exact dY.continuousAt.tendsto
    have tpair : Tendsto (fun u => (Y u, q u)) (𝓝 u₀) (𝓝 (y, q u₀)) :=
      tY.prodMk_nhds dq.continuousAt.tendsto
    have oy := dq.continuousAt.tendsto.eventually (op.mem_nhds center.1)
    have my := tY.eventually ((region a).1.mem_nhds ((core a).1 coreHit))
    have eq := tpair.eventually (compat (P a) p w z selected valid)
    filter_upwards [oy, my, eq, valid.2.2.2.2.1] with u ho hm hEq hChart
    have a₁ : AtlasSame C.O C.phi (Qp u) (p.sourceChart, q u) := ⟨hChart, rfl⟩
    have a₂ : AtlasSame C.O C.phi (p.sourceChart, q u) (i a, Y u) := ⟨ho, rfl⟩
    exact ⟨(i a, Y u), ac_atlasSame_trans src a₁ a₂, mem_iUnion.mpr ⟨⟨a, rfl⟩, hm⟩,
      ac_atlasSame_trans dst (rf a (Y u) hm) (hEq.mp (ac_atlasSame_symm src a₂))⟩

private lemma ac_moving_incidence_flight
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hbox : T_4_3_box_normalized_velocity)
    (hfam : T_4_3_family_flow_in_plaque)
    (hc : T_4_3_family_flow_component)
    (hclock : T_4_3_plaque_transverse_time)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K Tm : ℝ) (_hR : 0 < R) (hρ : R < ρ) (hT : 0 < Tm)
    (hF : IsRadialFrameOn g R F) (hflow : IsGeodesicFlowOn g R K Tm γ)
    (hg : ∀ x : Point, ‖x‖ < ρ → (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0)
    (hbound : ∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K)
    (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (d : Bool × Bool)
    (w : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
    (hs : ((0 : MPt), z₀) ∈ e.source)
    (he : ∀ u, e u = (atlasCoord C.phi (C.Q u.1 a b u.2) i, u.1 (p1Hat d.1, p1Hat d.2)))
    (hed : ContDiffAt ℂ 2 e (0, z₀))
    (hec : ContDiffAt ℂ 2 e.symm (atlasCoord C.phi (C.Q 0 a b z₀) i, 0))
    (hin : ∀ᶠ u in 𝓝 ((0 : MPt), z₀), AtlasInChart C.O (C.Q u.1 a b u.2) i)
    (hw : ∀ᶠ y in 𝓝 (atlasCoord C.phi (C.Q 0 a b z₀) i),
      DifferentiableAt ℂ w y ∧ w y ∈ canonChart R d ∧
      hitBase d (w y) = (e.symm (y, 0)).1 ∧
      ∃ t : ℂ, t ≠ 0 ∧ deriv (fun s : ℂ => (e.symm (y, s)).1) 0 = t • canonDir F d (w y)) :
    let p := (p1Hat d.1, p1Hat d.2)
    let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
    let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
    let f := fun (y : Fin 5 → ℂ) (t : ℂ) => γ (hitBase d (w y)) (canonDir F d (w y)) t
    ∃ τ : MPt × (ℂ × ℂ) → ℂ, DifferentiableAt ℂ τ (0, z₀) ∧ τ (0, z₀) = 0 ∧
      ∀ᶠ u in 𝓝 ((0 : MPt), z₀),
        ‖τ u‖ < Tm ∧ f (q u) (τ u) = u.1 ∧
        deriv (f (q u)) (τ u) = (deriv (f (q u)) (τ u) p) • deriv (X (q u)) (u.1 p) := by
  let p := (p1Hat d.1, p1Hat d.2)
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) i
  let y₀ := q (0, z₀)
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y, t)).1
  let f := fun (y : Fin 5 → ℂ) (t : ℂ) => γ (hitBase d (w y)) (canonDir F d (w y)) t
  let h := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
  obtain ⟨dh, hz, ht, hpl⟩ := ac_incidence_plaque_canonical_flow hBridge hbox hfam hc hObj hRec
    F γ ρ R K Tm _hR hρ hT hF hflow hg hbound a b z₀ i d w e hs he hec hin hw
  obtain ⟨ec, hec₀, hecEq, dic, hcoords⟩ := hclock y₀ h dh ht
  let u₀ := ((0 : MPt), z₀)
  let v₀ := (y₀, (0 : ℂ))
  have ez : e u₀ = v₀ := he u₀
  have ecz : ec v₀ = v₀ := by rw [hecEq]; exact congrArg (Prod.mk y₀) hz
  have ecback : ec.symm v₀ = v₀ :=
    (congrArg (fun v => ec.symm v) ecz.symm).trans (ec.left_inv hec₀)
  have hv₀ : (y₀, h (y₀, 0)) = v₀ := congrArg (Prod.mk y₀) hz
  rw [hv₀] at dic hcoords
  have di : DifferentiableAt ℂ ec.symm (e u₀) := by rw [ez]; exact dic.differentiableAt (by decide)
  let B := fun u : MPt × (ℂ × ℂ) => ec.symm (e u)
  let τ := fun u => (B u).2
  have de : DifferentiableAt ℂ e u₀ := hed.differentiableAt (by decide)
  have dB : DifferentiableAt ℂ B u₀ := di.comp u₀ de
  have B₀ : B u₀ = v₀ := by change ec.symm (e u₀) = v₀; rw [ez, ecback]
  have τ₀ : τ u₀ = 0 := congrArg Prod.snd B₀
  have hB : Tendsto B (𝓝 u₀) (𝓝 v₀) := by rw [← B₀]; exact dB.continuousAt.tendsto
  have heN : Tendsto e (𝓝 u₀) (𝓝 v₀) := by rw [← ez]; exact de.continuousAt.tendsto
  have htime : ∀ᶠ u in 𝓝 u₀, ‖τ u‖ < Tm := by
    have hball : Metric.ball (0 : ℂ) Tm ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hT
    have hτ : Tendsto τ (𝓝 u₀) (𝓝 (τ u₀)) := dB.snd.continuousAt.tendsto
    rw [τ₀] at hτ
    exact (hτ.eventually hball).mono fun _ hb => mem_ball_zero_iff.mp hb
  refine ⟨τ, dB.snd, τ₀, ?_⟩
  filter_upwards [htime, hB.eventually hpl, heN.eventually hcoords, e.open_source.mem_nhds hs]
    with u huTime huFlow huCut huSource
  have hy : (B u).1 = q u := huCut.1.trans (congrArg Prod.fst (he u))
  have hm : h (q u, τ u) = u.1 p := by
    have heq := (huCut.2).trans (congrArg Prod.snd (he u))
    change h ((e u).1, τ u) = u.1 p at heq
    rw [he u] at heq; exact heq
  have hb : X (q u) (u.1 p) = u.1 := by
    have hleft := e.left_inv huSource
    rw [he u] at hleft; exact congrArg Prod.fst hleft
  have hf : f (B u).1 (B u).2 = X (B u).1 (h (B u)) ∧
      deriv (f (B u).1) (B u).2 = (deriv (f (B u).1) (B u).2 p) • deriv (X (B u).1) (h (B u)) :=
    huFlow
  have hBu : B u = (q u, τ u) := Prod.ext hy rfl
  rw [hBu] at hf
  exact ⟨huTime, by simpa only [hm, hb] using hf.1, by simpa only [hm] using hf.2⟩

private lemma ac_phase_patch_sky_seed
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hbox : T_4_3_box_normalized_velocity)
    (hfam : T_4_3_family_flow_in_plaque)
    (hc : T_4_3_family_flow_component)
    (hclock : T_4_3_plaque_transverse_time)
    (hMatch : T_4_3_phase_subunit_sky_match)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    {κ : Type} {U' O' φ' α' Q'} (lab : κ ≃ Bool × Bool)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ r r₁ K Tm : ℝ) (ha' : IsHoloAtlas 5 U' O' φ')
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r) (hρ : r < ρ) (hT : 0 < Tm)
    (hF : IsRadialFrameOn g r F) (hf : IsGeodesicFlowOn g r K Tm γ)
    (hg : ∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
      (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0)
    (hstay : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ)
    (hbound : ∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖(F x).mulVec (nullDir d z)‖ < K)
    (hU : ∀ j, U' j = canonChart r (lab j))
    (ho : ∀ i j w w', w ∈ U' i → w' ∈ U' j →
      (AtlasSame O' φ' (i, w) (j, w') ↔ ∃ b τ, canonHitAt F γ Tm
        (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ))
    (hQ : ∀ x : Point, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ),
      (Q' x a b z).2 ∈ U' (Q' x a b z).1 ∧ ∃ s τ : ℂ, s ≠ 0 ∧
        canonHitAt F γ Tm x
          ((F x).mulVec (nullDir ((p1Normal a z.1).1, (p1Normal b z.2).1)
            ((p1Normal a z.1).2, (p1Normal b z.2).2)))
          (lab (Q' x a b z).1) (Q' x a b z).2 s τ)
    (P : RayIncidencePatch ι κ) (z₀ : ℂ × ℂ)
    (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (s : MPt × (ℂ × ℂ) → ℂ)
    (hP : IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z₀)
    (dD : ContDiffAt ℂ 1 D (0, z₀))
    (hD : D (0, z₀) = hitDir (P.forward (atlasCoord C.phi (C.Q 0 P.sourceSpin.1 P.sourceSpin.2 z₀) P.sourceChart)))
    (h₁ : ‖(D (0, z₀)).1‖ ≤ 1) (_h₂ : ‖(D (0, z₀)).2‖ ≤ 1)
    (hSpin : P1P1Same (lab P.targetChart).1 (lab P.targetChart).2 (D (0, z₀)) false false (3 / 4, 0))
    (hVel : ∀ᶠ u in 𝓝 ((0 : MPt), z₀),
      deriv (fun t : ℂ => (P.box.symm (atlasCoord C.phi (C.Q u.1 P.sourceSpin.1 P.sourceSpin.2 u.2) P.sourceChart, t)).1)
        (u.1 (p1Hat (lab P.targetChart).1, p1Hat (lab P.targetChart).2)) =
      s u • (F u.1).mulVec (nullDir (lab P.targetChart) (D u))) :
    let d := lab P.targetChart
    let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 P.sourceSpin.1 P.sourceSpin.2 u.2) P.sourceChart
    ∀ᶠ u in 𝓝 ((0 : MPt), z₀),
      AtlasSame O' φ' (P.targetChart, P.forward (q u)) (Q' u.1 d.1 d.2 (D u)) := by
  let u₀ := ((0 : MPt), z₀)
  let d := lab P.targetChart
  let p := (p1Hat d.1, p1Hat d.2)
  let a := P.sourceSpin.1
  let b := P.sourceSpin.2
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 a b u.2) P.sourceChart
  have hr := hr₁.trans_le hle
  obtain ⟨hd₁, hD₁⟩ : d.1 = false ∧ (D u₀).1 = (3 / 4 : ℂ) := by
    rcases hSpin.1 with h | ⟨_, _, h⟩
    · exact h
    have hy : (D u₀).1 = (4 / 3 : ℂ) := by
      calc (D u₀).1 = (((D u₀).1)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (4 / 3 : ℂ) := by rw [← h]; norm_num
    rw [hy] at h₁; norm_num [norm_div, Complex.norm_natCast] at h₁
  obtain ⟨hd₂, hD₂⟩ : d.2 = false ∧ (D u₀).2 = 0 := by
    rcases hSpin.2 with h | ⟨_, hne, he⟩
    · exact h
    exact False.elim (inv_ne_zero hne he.symm)
  have hdEq : d = (false, false) := Prod.ext hd₁ hd₂
  have hDEq : D u₀ = (3 / 4, 0) := Prod.ext hD₁ hD₂
  let j := lab.symm (true, false)
  have hj : lab j = (true, false) := lab.apply_symm_apply _
  let w := fun u => P.forward (q u)
  obtain ⟨hs, he, dc, di, hin, hCut, _⟩ := hP
  have qread : q = fun u => (P.box u).1 := funext fun u => (congrArg Prod.fst (he u)).symm
  have dq : DifferentiableAt ℂ q u₀ := by rw [qread]; exact (dc.differentiableAt (by decide)).fst
  have dw : DifferentiableAt ℂ w u₀ := (hCut.self_of_nhds.2.2.1).comp u₀ dq
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (P.box.symm (y, t)).1
  have hx : hitBase d (w u₀) = 0 := by
    have hback := P.box.left_inv hs
    have he₀ : P.box u₀ = (q u₀, 0) := he _
    change P.box.symm (P.box u₀) = u₀ at hback
    rw [he₀] at hback
    exact hCut.self_of_nhds.2.2.2.2.2.1.trans (congrArg Prod.fst hback)
  have cut : ∀ᶠ y in 𝓝 (q u₀), DifferentiableAt ℂ P.forward y ∧ P.forward y ∈ canonChart r d ∧
      hitBase d (P.forward y) = X y 0 ∧
      ∃ t : ℂ, t ≠ 0 ∧ deriv (X y) 0 = t • canonDir F d (P.forward y) := by
    filter_upwards [hCut] with y hy
    have hm : P.forward y ∈ canonChart r d := by rw [← hU P.targetChart]; exact hy.2.2.2.2.1
    exact ⟨hy.2.2.1, hm, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.1⟩
  obtain ⟨τ, dτ, hτ, ht⟩ := ac_moving_incidence_flight hBridge hbox hfam hc hclock hObj hRec
    F γ ρ r K Tm hr hρ hT hF hf (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hbound a b z₀ P.sourceChart d
    P.forward P.box hs he dc di hin cut
  have hl : ∀ᶠ u in 𝓝 u₀, w u ∈ U' P.targetChart ∧ ‖τ u‖ < Tm ∧
      γ (hitBase d (w u)) (canonDir F d (w u)) (τ u) = u.1 ∧
      ∃ t : ℂ, deriv (γ (hitBase d (w u)) (canonDir F d (w u))) (τ u) =
        t • (F u.1).mulVec (nullDir d (D u)) := by
    filter_upwards [ht, hVel, dq.continuousAt.tendsto.eventually hCut] with u hu hv hw
    let γu := γ (hitBase d (w u)) (canonDir F d (w u))
    have hv' : deriv γu (τ u) = (deriv γu (τ u) p) • deriv (X (q u)) (u.1 p) := hu.2.2
    refine ⟨hw.2.2.2.2.1, hu.1, hu.2.1, (deriv γu (τ u) p) * s u, ?_⟩
    calc deriv γu (τ u) = (deriv γu (τ u) p) • deriv (X (q u)) (u.1 p) := hv'
      _ = _ := by rw [show deriv (X (q u)) (u.1 p) = _ from hv, smul_smul]
  have dk₀ : canonDir F d (w u₀) = nullDir (false, false) (3 / 4, 0) := by
    unfold canonDir; rw [hx, hF.1, ← hD, hdEq, hDEq, Matrix.one_mulVec]
  have k₀ : canonDir F d (w u₀) (p1Hat (lab j).1, p1Hat (lab j).2) = (3 / 4 : ℂ) := by
    rw [dk₀, hj]; norm_num [nullDir, p1Spinor, p1Hat]
  have k₁ : canonDir F d (w u₀) (p1Other (lab j).1, p1Hat (lab j).2) = 1 := by
    rw [dk₀, hj]; norm_num [nullDir, p1Spinor, p1Hat, p1Other]
  have k₂ : canonDir F d (w u₀) (p1Hat (lab j).1, p1Other (lab j).2) = 0 := by
    rw [dk₀, hj]; norm_num [nullDir, p1Spinor, p1Hat, p1Other]
  exact hMatch g F γ ρ r r₁ K Tm hr₁ hle hT hF hf hg hstay hbound κ U' O' φ' Q' lab ha'
    hU ho hQ P.targetChart j z₀ w D τ hx hD.symm
    (by rw [hD₁]; norm_num [norm_div, Complex.norm_natCast])
    (by change ‖(D u₀).2‖ < 1; rw [hD₂, norm_zero]; exact zero_lt_one)
    dw (dD.differentiableAt (by decide)) dτ hτ
    (by rw [k₀]; norm_num) (by rw [k₀]; norm_num [norm_div, Complex.norm_natCast])
    (by rw [k₁, k₀]; norm_num [norm_div, Complex.norm_natCast]) (by rw [k₂]; simp) hl

private lemma ac_marked_polar_second_ruling
    (hline : T_4_3_segre_ruling_lines)
    (hmetric : T_4_3_metric_polar_covector)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    (a a' b : Bool) (z₁ z₁' z₂ : ℂ) (i i' : ι)
    (d d' : Bool × Bool) (w w' : ℂ × ℂ) (t t' ν ν' : ℂ)
    (hi : AtlasInChart C.O (C.Q 0 a b (z₁, z₂)) i)
    (hi' : AtlasInChart C.O (C.Q 0 a' b (z₁', z₂)) i')
    (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hp : ∀ x, metricPair FixedTangent.metric (t • nullDir d w) x = ν * skyKod C.phi C.alpha C.Q 0 x a b (z₁, z₂) i)
    (hp' : ∀ x, metricPair FixedTangent.metric (t' • nullDir d' w') x = ν' * skyKod C.phi C.alpha C.Q 0 x a' b (z₁', z₂) i') :
    P1Same d.2 w.2 d'.2 w'.2 := by
  obtain ⟨π, _, hk⟩ := hObj.2.1 b z₂
  obtain ⟨lam, hLam⟩ := hk a z₁ i hi
  obtain ⟨lam', hLam'⟩ := hk a' z₁' i' hi'
  have hdet := (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  obtain ⟨M, hM, _, hnd⟩ := hmetric FixedTangent.metric metric_symmetric hdet
  have inj : Function.Injective M := by
    intro p q hpq
    by_contra hn
    have h0 : M (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact hnd _ (sub_ne_zero.mpr hn) h0
  have row (c₁ : Bool × Bool) (z : ℂ × ℂ) (m n : ℂ) (l : Fin 2 → ℂ)
      (he : ∀ x, metricPair FixedTangent.metric (m • nullDir c₁ z) x = n * rayKodModel l π x)
      (j : Fin 2) : m * p1Spinor c₁.2 z.2 j = (n * l (p1Hat c₁.1)) * π j := by
    have hvec : m • nullDir c₁ z = n • (fun p : Index => l p.1 * π p.2) := by
      apply inj; ext x
      calc M (m • nullDir c₁ z) x = metricPair FixedTangent.metric (m • nullDir c₁ z) x := hM _ _
        _ = n * rayKodModel l π x := he x
        _ = M (n • (fun p : Index => l p.1 * π p.2)) x := by
          rw [map_smul]; change _ = n * M (fun p : Index => l p.1 * π p.2) x; rw [hM, ac_pure_polar]
    have heq := congrFun hvec (p1Hat c₁.1, j)
    simpa only [nullDir, Pi.smul_apply, smul_eq_mul,
      show p1Spinor c₁.1 z.1 (p1Hat c₁.1) = 1 by simp [p1Spinor], one_mul, mul_assoc] using heq
  have r₁ := row d w t ν lam (fun x => (hp x).trans (congrArg (ν * ·) (hLam x)))
  have r₂ := row d' w' t' ν' lam' (fun x => (hp' x).trans (congrArg (ν' * ·) (hLam' x)))
  apply (hline.1 _ _ _ _).mp
  let p := p1Spinor d.2 w.2
  let q := p1Spinor d'.2 w'.2
  change p 0 * q 1 - p 1 * q 0 = 0
  have hzero : (t * t') * (p 0 * q 1 - p 1 * q 0) = 0 := by
    calc _ = (t * p 0) * (t' * q 1) - (t * p 1) * (t' * q 0) := by ring
      _ = 0 := by
        change (t * p1Spinor d.2 w.2 0) * (t' * p1Spinor d'.2 w'.2 1) -
          (t * p1Spinor d.2 w.2 1) * (t' * p1Spinor d'.2 w'.2 0) = 0
        rw [r₁ 0, r₂ 1, r₁ 1, r₂ 0]; ring
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero ht ht')

private lemma ac_ordered_skies_near
    (hlineR : T_4_3_segre_ruling_lines)
    (hmetric : T_4_3_metric_polar_covector)
    (horder : T_4_3_projective_segre_ordered)
    (hbij : T_4_3_segre_projective_bijection)
    (hline : T_4_3_segre_chart_lines)
    (hstay : T_4_3_projective_factors_stay_distinct)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    (B : MPt → (MPt ≃ₗ[ℂ] MPt)) (i j : ι) (d e : Bool × Bool) (u v : MPt → ℂ × ℂ)
    (hi : AtlasInChart C.O (C.Q 0 false false (0, 0)) i)
    (hj : AtlasInChart C.O (C.Q 0 false false (1, 0)) j)
    (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hpol : ∃ a b μ ν : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x, metricPair FixedTangent.metric (a • nullDir d (u 0)) x = μ * skyKod C.phi C.alpha C.Q 0 x false false (0, 0) i) ∧
      (∀ x, metricPair FixedTangent.metric (b • nullDir e (v 0)) x = ν * skyKod C.phi C.alpha C.Q 0 x false false (1, 0) j))
    (hfull : ∀ᶠ x in 𝓝 (0 : MPt), ∀ s z, ∃ d' w', ∃ t : ℂ, t ≠ 0 ∧ B x (nullDir s z) = t • nullDir d' w')
    (hpair : ∀ᶠ x in 𝓝 (0 : MPt),
      (∃ t : ℂ, t ≠ 0 ∧ B x (nullDir (false, false) (0, 0)) = t • nullDir d (u x)) ∧
      (∃ t : ℂ, t ≠ 0 ∧ B x (nullDir (false, false) (1, 0)) = t • nullDir e (v x))) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
      (∀ a b z, ∃ t : ℂ, t ≠ 0 ∧
        B x (nullDir (a, b) z) = t • nullDir ((r₁ a z.1).1, (r₂ b z.2).1) ((r₁ a z.1).2, (r₂ b z.2).2)) ∧
      ∀ (t : Bool × Bool) (w : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
        P1P1Same (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2) t.1 t.2 w := by
  let R := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (d' : Bool × Bool) (w' : ℂ × ℂ) =>
    ∃ t : ℂ, t ≠ 0 ∧ B x (nullDir s z) = t • nullDir d' w'
  obtain ⟨a, b, μ, ν, ha, hb, hp, hq⟩ := hpol
  have hs := ac_marked_polar_second_ruling hlineR hmetric hObj false false false 0 1 0 i j
    d e (u 0) (v 0) a b μ ν hi hj ha hb hp hq
  have hp0 := (hbij (B 0) hfull.self_of_nhds).2 (false, false) (0, 0) d (u 0)
    (false, false) (1, 0) e (v 0) hpair.self_of_nhds.1 hpair.self_of_nhds.2
  have hn : ¬ P1Same d.1 (u 0).1 e.1 (v 0).1 := by
    intro h
    have impossible := (hp0.2 ⟨h, hs⟩).1
    norm_num [P1Same] at impossible
  have near := hstay d.1 e.1 (fun x => (u x).1) (fun x => (v x).1)
    (continuous_fst.continuousAt.comp hu) (continuous_fst.continuousAt.comp hv) hn
  classical
  filter_upwards [near, hfull, hpair] with x hx hall hel
  let A := (Bool × ℂ) × (Bool × ℂ)
  let bi := fun p : A => (p.1.1, p.2.1)
  let co := fun p : A => (p.1.2, p.2.2)
  let p₀ : A := ((false, 0), (false, 0))
  let p₁ : A := ((false, 1), (false, 0))
  let q₀ : A := ((d.1, (u x).1), (d.2, (u x).2))
  let q₁ : A := ((e.1, (v x).1), (e.2, (v x).2))
  have hnot : p₁ ≠ p₀ := by
    intro h
    have eq := congrArg (fun p : A => p.1.2) h
    change (1 : ℂ) = 0 at eq
    exact one_ne_zero eq
  have rel (p : A) : ∃ q : A, R x (bi p) (co p) (bi q) (co q) := by
    obtain ⟨t, w, h⟩ := hall (bi p) (co p)
    exact ⟨((t.1, w.1), (t.2, w.2)), h⟩
  let f : A → A := fun p => if p = p₀ then q₀ else if p = p₁ then q₁ else Classical.choose (rel p)
  have f0 : f p₀ = q₀ := by simp [f]
  have f1 : f p₁ = q₁ := by simp [f, hnot]
  have relF (p : A) : R x (bi p) (co p) (bi (f p)) (co (f p)) := by
    by_cases h0 : p = p₀
    · subst p; rw [f0]; exact hel.1
    · by_cases h1 : p = p₁
      · subst p; rw [f1]; exact hel.2
      · simpa only [f, ite_eq_right h0, ite_eq_right h1] using Classical.choose_spec (rel p)
  have hsep : ¬ P1Same (f p₀).1.1 (f p₀).1.2 (f p₁).1.1 (f p₁).1.2 := by rw [f0, f1]; exact hx
  obtain ⟨r₁, r₂, hr⟩ := horder (B x) f relF (false, 0) (false, 1) (false, 0)
    (by norm_num [P1Same]) hsep
  have forward (a b : Bool) (z : ℂ × ℂ) :
      R x (a, b) z ((r₁ (a, z.1)).1, (r₂ (b, z.2)).1) ((r₁ (a, z.1)).2, (r₂ (b, z.2)).2) := by
    let p : A := ((a, z.1), (b, z.2))
    let q : A := (r₁ p.1, r₂ p.2)
    obtain ⟨s, hs, h⟩ := relF p
    obtain ⟨t, ht, h'⟩ := (hline.1 (bi (f p)) (bi q) (co (f p)) (co q)).mp (hr p.1 p.2)
    refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
    change B x (nullDir (bi p) (co p)) = (s * t) • nullDir (bi q) (co q)
    rw [h, h', smul_smul]
  refine ⟨fun a z => r₁ (a, z), fun b z => r₂ (b, z), forward, ?_⟩
  intro t w
  obtain ⟨sur, uniq⟩ := hbij (B x) hall
  obtain ⟨s, z, hrx⟩ := sur t w
  have hm := forward s.1 s.2 z
  have same : P1P1Same s.1 s.2 z s.1 s.2 z := ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨s.1, s.2, z, (uniq s z _ _ s z t w hm hrx).mp same⟩

/-! ### 4. Main Theorem `S_5_7_affine_canon_contact_v1_v1` -/

theorem S_5_7_affine_canon_contact_v1_v1
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hsky : T_4_3_canonical_family_tractor_data)
    (hfield : T_4_3_incidence_velocity_field)
    (hspin : T_4_3_phase_spin_coordinates)
    (hfi : T_4_3_fiber_velocity_inverse)
    (hinv : T_4_3_fiberwise_inverse_chart)
    (hC : T_holo_contDiffOn)
    (hcut : T_4_3_two_sided_ray_slice)
    (hpolar : T_4_3_incidence_hilbert_polar)
    (hdesc : T_4_3_hilbert_contact_descent)
    (hbox : T_4_3_box_normalized_velocity)
    (hfam : T_4_3_family_flow_in_plaque)
    (hc : T_4_3_family_flow_component)
    (hcuts : T_4_3_two_incidence_cuts)
    (hhit : T_4_3_charted_plaque_hit)
    (hback : T_4_3_plaque_inverse_overlap)
    (hread : T_4_3_incidence_patch_center)
    (hapart : T_4_3_distinct_plaque_centers)
    (hfinite : T_4_3_finite_comparison_cores)
    (hshrink : T_4_3_compact_biholomorphic_patches)
    (hglue : T_4_3_atlas_patch_inverse)
    (hline : T_4_3_segre_chart_lines)
    (hcontact : T_4_3_contact_change_target_chart)
    (hclock : T_4_3_plaque_transverse_time)
    (hMatch : T_4_3_phase_subunit_sky_match)
    (hlineR : T_4_3_segre_ruling_lines)
    (hmetric : T_4_3_metric_polar_covector)
    (horder : T_4_3_projective_segre_ordered)
    (hbij : T_4_3_segre_projective_bijection)
    (hstay : T_4_3_projective_factors_stay_distinct)
    (hPolar : T_4_3_phase_projective_coverage)
    (hContinue : T_4_3_sky_projective_continuation)
    (hNear : T_4_3_whole_sky_atlas_neighbourhood) :
    T_5_7_affine_canon_contact_v1 := by
  intro Λ ι C hObj g hRec κ S' hObj' hCan
  rcases S' with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
  obtain ⟨lab, F, γ, ρ, r, r₁, K, Tm, hr₁, hr₅, hTm, hρ, _, hF, hFlow, hg, hbound, hU, hstayFlow, hQ, ho, hpatch⟩ :=
    ac_ray_canonical_phase_inverse hBridge hsky hfield hspin hfi hinv hC hcut hpolar hdesc hObj hRec hCan
  have hr : 0 < r := by linarith
  have hle : r₁ ≤ r := by linarith
  have hT : 0 < Tm := by linarith
  have hSmall : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ ball 0 r := ball_mem_nhds _ hr
  have hMetric : ∀ᶠ x in 𝓝 (0 : MPt), ‖x‖ < r ∧ (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0 :=
    hSmall.mono fun x hx =>
      ⟨mem_ball_zero_iff.mp hx, (hg x ((mem_ball_zero_iff.mp hx).trans hρ)).2⟩
  let Phase := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (i : ι) (d : Bool × Bool) (w : ℂ × ℂ) =>
    AtlasInChart C.O (C.Q x s.1 s.2 z) i ∧
    ∃ v : MPt, (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g x) v u = ν * skyKod C.phi C.alpha C.Q x u s.1 s.2 z i) ∧
      (∃ t : ℂ, t ≠ 0 ∧ v = t • (F x).mulVec (nullDir d w))
  let Vel := fun (P : RayIncidencePatch ι κ) (s : Bool × Bool) (u : MPt × (ℂ × ℂ)) =>
    deriv (fun t : ℂ => (P.box.symm (atlasCoord C.phi (C.Q u.1 s.1 s.2 u.2) P.sourceChart, t)).1)
      (u.1 (p1Hat (lab P.targetChart).1, p1Hat (lab P.targetChart).2))
  have localPolar {s : Bool × Bool} {z : ℂ × ℂ} {P : RayIncidencePatch ι κ}
      {D : MPt × (ℂ × ℂ) → ℂ × ℂ} (hs : P.sourceSpin = s)
      (hp : IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z)
      (hv : ∀ᶠ u in 𝓝 ((0 : MPt), z),
        (∃ ν : ℂ, ν ≠ 0 ∧ ∀ v, metricPair (g u.1) (Vel P s u) v =
          ν * skyKod C.phi C.alpha C.Q u.1 v s.1 s.2 u.2 P.sourceChart) ∧
        (∃ t : ℂ, t ≠ 0 ∧ Vel P s u = t • (F u.1).mulVec (nullDir (lab P.targetChart) (D u)))) :
      ∀ᶠ u in 𝓝 ((0 : MPt), z), Phase u.1 s u.2 P.sourceChart (lab P.targetChart) (D u) := by
    have hchart : ∀ᶠ u in 𝓝 ((0 : MPt), z), AtlasInChart C.O (C.Q u.1 s.1 s.2 u.2) P.sourceChart := by
      simpa only [hs] using hp.2.2.2.2.1
    filter_upwards [hchart, hv] with u hu h
    exact ⟨hu, Vel P s u, h.1, h.2⟩
  have loc : ∀ (s : Bool × Bool) (z : ℂ × ℂ), ∀ᶠ u in 𝓝 ((0 : MPt), z),
      ∃ i d w, Phase u.1 s u.2 i d w := by
    intro s z
    obtain ⟨P, D, t, hs, hp, _, _, _, _, h⟩ := hpatch s.1 s.2 z
    have hs' : P.sourceSpin = s := hs
    have p := localPolar (D := D) hs' hp (h.mono fun u hu =>
      ⟨hu.2.2.2.2, t u, hu.2.2.1, hu.2.2.2.1⟩)
    exact p.mono fun u hu => ⟨P.sourceChart, lab P.targetChart, D u, hu⟩
  obtain ⟨B, hFull, hWorks⟩ := hPolar ι C.U C.O C.phi C.alpha C.c C.Q g F r hObj.1 hF hMetric loc
  let R := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
    ∃ t : ℂ, t ≠ 0 ∧ B x (nullDir s z) = t • nullDir d w
  have basePolar (a b : Bool) (z : ℂ × ℂ) (i : ι) (hi : AtlasInChart C.O (C.Q 0 a b z) i)
      (d : Bool × Bool) (w : ℂ × ℂ) (v : MPt)
      (hp : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g 0) v u = ν * skyKod C.phi C.alpha C.Q 0 u a b z i)
      (hv : ∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d w) : R 0 (a, b) z d w :=
    hWorks.self_of_nhds (a, b) z i d w ⟨hi, v, hp, by simpa [hF.1] using hv⟩
  obtain ⟨sur, uniq⟩ := hbij (B 0) hFull.self_of_nhds
  have hCompatible := ac_fixed_family_patch_compatibility hBridge hbox hfam hc hcuts hhit hback hread hapart
    hObj hRec hObj' lab F γ ρ r K Tm hr hρ hT hF hFlow
    (fun x hx => ⟨(hg x hx).1, (hg x hx).2.2⟩) hbound hU ho (B 0) basePolar uniq
  have makePatch (s : Bool × Bool) (z : ℂ × ℂ) : ∃ P : RayIncidencePatch ι κ,
      P.sourceSpin = s ∧ IsRayIncidencePatchAt g C.U C.O C.phi C.alpha C.Q U' O' φ' α' Q' F lab P z := by
    obtain ⟨P, _, _, hs, hp, _⟩ := hpatch s.1 s.2 z
    exact ⟨P, hs, hp⟩
  obtain ⟨V, W, f, bk, hV, hW, hf, hbk, hinv', hcontact, hlocal⟩ :=
    ac_fixed_phase_contact_glue hfinite hshrink hglue hread hline hcontact
      hObj g hObj' F lab (B 0) hF.1 basePolar sur uniq makePatch hCompatible
  have hOpen : ∀ i, IsOpen (V i) := fun i => (hV.1 i).1
  have cover := hNear ι C.U C.O C.phi C.alpha C.c C.Q V hObj.1 hV
  have ha := hObj.1.1
  have ha' := hObj'.1.1.1
  obtain ⟨s, z₀, hSeedDir⟩ := sur (false, false) (3 / 4, 0)
  obtain ⟨P, D, t, hs, hP, dD, hD, hn₁, hn₂, hp⟩ := hpatch s.1 s.2 z₀
  have pol := localPolar (D := D) (show P.sourceSpin = s from hs) hP (hp.mono fun u hu =>
    ⟨hu.2.2.2.2, t u, hu.2.2.1, hu.2.2.2.1⟩)
  let d := lab P.targetChart
  have hAt₀ : R 0 s z₀ d (D (0, z₀)) :=
    hWorks.self_of_nhds s z₀ P.sourceChart d _ pol.self_of_nhds
  have spin : P1P1Same d.1 d.2 (D (0, z₀)) false false (3 / 4, 0) :=
    (uniq s z₀ d _ s z₀ (false, false) _ hAt₀ hSeedDir).mp (ac_near_sky_projective_reflexive s z₀)
  have match₀ := ac_phase_patch_sky_seed hBridge hbox hfam hc hclock hMatch hObj hRec lab F γ ρ r r₁ K Tm
    ha' hr₁ hle hρ hT hF hFlow hg hstayFlow hbound hU ho hQ P z₀ D t hP dD
    (by simpa only [hs] using hD) hn₁ hn₂ spin
    (by simpa only [hs] using hp.mono (fun _ h => h.2.2.2.1))
  have atSeed : ∀ᶠ u in 𝓝 ((0 : MPt), z₀),
      R u.1 s u.2 d (D u) ∧ AtlasMapsTo C.O C.phi O' φ' V f (C.Q u.1 s.1 s.2 u.2) (Q' u.1 d.1 d.2 (D u)) := by
    have bw := (continuous_fst.continuousAt (x := ((0 : MPt), z₀))).tendsto.eventually hWorks
    filter_upwards [match₀, hlocal P z₀ hP, pol, bw] with u hu hm hp hb
    refine ⟨hb s u.2 P.sourceChart d (D u) hp, ?_⟩
    obtain ⟨p, hp, hVp, hs'⟩ := hm
    have hall := ac_atlasSame_trans ha' hs' hu
    exact ⟨p, by simpa only [hs] using hp, hVp, hall⟩
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp atSeed
  have seedNear : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ z in 𝓝 z₀,
      ∃ (e : Bool × Bool) (w : ℂ × ℂ), R x s z e w ∧ AtlasMapsTo C.O C.phi O' φ' V f (C.Q x s.1 s.2 z) (Q' x e.1 e.2 w) := by
    filter_upwards [ball_mem_nhds (0 : MPt) hε] with x hx
    filter_upwards [ball_mem_nhds z₀ hε] with z hz
    have hm : (x, z) ∈ ball ((0 : MPt), z₀) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hx, hz⟩
    exact ⟨d, D (x, z), hBall hm⟩
  have allMaps : ∀ᶠ x in 𝓝 (0 : MPt), ∀ s z d w, R x s z d w →
      AtlasMapsTo C.O C.phi O' φ' V f (C.Q x s.1 s.2 z) (Q' x d.1 d.2 w) := by
    filter_upwards [cover, hFull, seedNear, hObj.1.2.2.2, hObj'.1.1.2.2.2,
      ac_nearby_sky_atlas_angle hObj.1, ac_nearby_sky_atlas_angle hObj'.1.1]
      with x hc' hb hseed hs hs' hd hd'
    exact hContinue ι κ C.U V C.O C.phi U' O' φ' ha ha' hOpen f hf (C.Q x) (Q' x) hs.1 hs'.1 hd hd' hc'
      (B x) hb ⟨s, z₀, hseed⟩
  obtain ⟨P₀, D₀, t₀, hs₀, hP₀, dD₀, _, _, _, hp₀⟩ := hpatch false false (0, 0)
  obtain ⟨P₁, D₁, t₁, hs₁, hP₁, dD₁, _, _, _, hp₁⟩ := hpatch false false (1, 0)
  have pol₀ := localPolar (D := D₀) hs₀ hP₀ (hp₀.mono fun u hu =>
    ⟨hu.2.2.2.2, t₀ u, hu.2.2.1, hu.2.2.2.1⟩)
  have pol₁ := localPolar (D := D₁) hs₁ hP₁ (hp₁.mono fun u hu =>
    ⟨hu.2.2.2.2, t₁ u, hu.2.2.1, hu.2.2.2.1⟩)
  let u := fun x : MPt => D₀ (x, (0, 0))
  let v := fun x : MPt => D₁ (x, (1, 0))
  have markCont (z : ℂ × ℂ) : ContinuousAt (fun x : MPt => (x, z)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have atMark (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (z : ℂ × ℂ)
      (hd : ContinuousAt D ((0 : MPt), z)) :
      ContinuousAt (fun x : MPt => D (x, z)) 0 := by
    change Tendsto (fun x : MPt => D (x, z)) (𝓝 (0 : MPt)) (𝓝 (D (0, z)))
    have hm : Tendsto (fun x : MPt => (x, z)) (𝓝 (0 : MPt)) (𝓝 ((0 : MPt), z)) :=
      (markCont z).tendsto
    have h : Tendsto (D ∘ fun x : MPt => (x, z)) (𝓝 (0 : MPt)) (𝓝 (D (0, z))) :=
      hd.tendsto.comp hm
    simpa only [Function.comp_def] using h
  have uCont : ContinuousAt u 0 := atMark D₀ (0, 0) dD₀.continuousAt
  have vCont : ContinuousAt v 0 := atMark D₁ (1, 0) dD₁.continuousAt
  have g₀ : g 0 = FixedTangent.metric := by
    have hb : (0 : MPt) ∈ ball (0 : MPt) r := mem_ball_self hr
    simpa [hF.1] using (hF.2 0 hb).2.1
  have central {z : ℂ × ℂ} {i d w} (h : Phase 0 (false, false) z i d w) :
      ∃ t μ : ℂ, t ≠ 0 ∧ ∀ e, metricPair FixedTangent.metric (t • nullDir d w) e =
        μ * skyKod C.phi C.alpha C.Q 0 e false false z i := by
    obtain ⟨_, k, ⟨μ, _, hpol⟩, t, ht, hvel⟩ := h
    have hv : k = t • nullDir d w := by simpa [hF.1] using hvel
    exact ⟨t, μ, ht, fun e => by simpa only [g₀, hv] using hpol e⟩
  obtain ⟨a, μ, ha₀, hpMark₀⟩ := central pol₀.self_of_nhds
  obtain ⟨b, ν, hb₀, hpMark₁⟩ := central pol₁.self_of_nhds
  have near₀ : ∀ᶠ x in 𝓝 (0 : MPt), Phase x (false, false) (0, 0) P₀.sourceChart (lab P₀.targetChart) (u x) :=
    (markCont (0, 0)).tendsto.eventually pol₀
  have near₁ : ∀ᶠ x in 𝓝 (0 : MPt), Phase x (false, false) (1, 0) P₁.sourceChart (lab P₁.targetChart) (v x) :=
    (markCont (1, 0)).tendsto.eventually pol₁
  have pair : ∀ᶠ x in 𝓝 (0 : MPt), R x (false, false) (0, 0) (lab P₀.targetChart) (u x) ∧
      R x (false, false) (1, 0) (lab P₁.targetChart) (v x) := by
    filter_upwards [hWorks, near₀, near₁] with x hx h₀ h₁
    exact ⟨hx _ _ _ _ _ h₀, hx _ _ _ _ _ h₁⟩
  have order := ac_ordered_skies_near hlineR hmetric horder hbij hline hstay hObj
    B P₀.sourceChart P₁.sourceChart (lab P₀.targetChart) (lab P₁.targetChart) u v
    pol₀.self_of_nhds.1 pol₁.self_of_nhds.1 uCont vCont
    ⟨a, b, μ, ν, ha₀, hb₀, hpMark₀, hpMark₁⟩ hFull pair
  refine ⟨V, W, f, bk, hV, hW, hf, hbk, hinv', hcontact, ?_⟩
  filter_upwards [order, allMaps, hObj'.1.1.2.2.2] with x hx hm hs'
  obtain ⟨r₁, r₂, hdir, hsur⟩ := hx
  refine ⟨r₁, r₂, ?_, ?_⟩
  · intro a b z
    have h := hm (a, b) z _ _ (hdir a b z)
    exact ⟨h, (hinv' _ _).mp h⟩
  · intro d w
    obtain ⟨a, b, z, hs⟩ := hsur d w
    obtain ⟨p, hp, hV, hf⟩ := hm (a, b) z _ _ (hdir a b z)
    have h := ac_atlasSame_trans ha' hf (hs'.1 _ _ _ _ _ _ hs)
    have hw : AtlasMapsTo C.O C.phi O' φ' V f (C.Q x a b z) (Q' x d.1 d.2 w) := ⟨p, hp, hV, h⟩
    exact ⟨a, b, z, hs, hw, (hinv' _ _).mp hw⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
