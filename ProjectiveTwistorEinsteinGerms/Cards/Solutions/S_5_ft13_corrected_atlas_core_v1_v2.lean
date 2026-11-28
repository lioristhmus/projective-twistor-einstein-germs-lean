module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_corrected_atlas_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_guarded_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_scalar_lift_cocycle_of_cut_read
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_repair_coboundary_target_germ
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Constructions

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set FixedTangent MvPolynomial Metric
open scoped Topology NNReal

private class FT13CACHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_contact_bracket_chart_naturality [FT13CACHyp T_5_contact_bracket_chart_naturality] : T_5_contact_bracket_chart_naturality := FT13CACHyp.out (P := T_5_contact_bracket_chart_naturality)
private abbrev C_5_flat_charts_cocycle [FT13CACHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13CACHyp.out (P := T_5_flat_charts_cocycle)
private abbrev C_5_flat_charts_contact [FT13CACHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT13CACHyp.out (P := T_5_flat_charts_contact)
private abbrev C_5_ideal_calculus [FT13CACHyp T_5_ideal_calculus] : T_5_ideal_calculus := FT13CACHyp.out (P := T_5_ideal_calculus)
private abbrev C_5_jet_coeff_basic [FT13CACHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT13CACHyp.out (P := T_5_jet_coeff_basic)
private abbrev C_5_jet_coeff_truncate [FT13CACHyp T_5_jet_coeff_truncate] : T_5_jet_coeff_truncate := FT13CACHyp.out (P := T_5_jet_coeff_truncate)
private abbrev C_5_poly_pderiv_hom [FT13CACHyp T_5_poly_pderiv_hom] : T_5_poly_pderiv_hom := FT13CACHyp.out (P := T_5_poly_pderiv_hom)
private abbrev C_5_trial_ray_derivative [FT13CACHyp T_5_trial_ray_derivative] : T_5_trial_ray_derivative := FT13CACHyp.out (P := T_5_trial_ray_derivative)
private abbrev C_6_jet_multivariate_comp_inner [FT13CACHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := FT13CACHyp.out (P := T_6_jet_multivariate_comp_inner)
private abbrev C_6_jet_trunc_eq_iff_congruent [FT13CACHyp T_6_jet_trunc_eq_iff_congruent] : T_6_jet_trunc_eq_iff_congruent := FT13CACHyp.out (P := T_6_jet_trunc_eq_iff_congruent)
private abbrev C_6_jet_trunc_lift [FT13CACHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := FT13CACHyp.out (P := T_6_jet_trunc_lift)
private abbrev C_6_jet_trunc_residue [FT13CACHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := FT13CACHyp.out (P := T_6_jet_trunc_residue)
private abbrev C_6_jet_trunc_ring_hom [FT13CACHyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := FT13CACHyp.out (P := T_6_jet_trunc_ring_hom)
private abbrev C_6_jet_trunc_truncate [FT13CACHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := FT13CACHyp.out (P := T_6_jet_trunc_truncate)
private abbrev C_c_1_fixed_lift [FT13CACHyp T_c_1_fixed_lift] : T_c_1_fixed_lift := FT13CACHyp.out (P := T_c_1_fixed_lift)
private abbrev C_c_1_local_primitive [FT13CACHyp T_c_1_local_primitive] : T_c_1_local_primitive := FT13CACHyp.out (P := T_c_1_local_primitive)
private abbrev C_c_1_ray_moore_penrose [FT13CACHyp T_c_1_ray_moore_penrose.{0}] : T_c_1_ray_moore_penrose.{0} := FT13CACHyp.out (P := T_c_1_ray_moore_penrose.{0})
private theorem moorePenroseTypeZero.{u} (moorePenrose : T_c_1_ray_moore_penrose.{u}) : T_c_1_ray_moore_penrose.{0} := by
  intro lower
  refine ⟨(moorePenrose lower).1, ?_, (moorePenrose lower).2.2⟩
  intro m X _ k a ka hk b hb e
  have down : Continuous (ULift.down : ULift.{u} X → X) := continuous_uliftDown
  have up : Continuous (ULift.up : X → ULift.{u} X) := continuous_uliftUp
  have lifted := (moorePenrose lower).2.1 m
    (fun q : ULift.{u} X => k q.down) a (fun q => ka q.down)
    (fun i => (hk i).comp down) (fun q => b q.down) (fun j => (hb j).comp down) e
  exact lifted.comp up
private abbrev C_holo_osgood [FT13CACHyp T_holo_osgood] : T_holo_osgood := FT13CACHyp.out (P := T_holo_osgood)
private abbrev C_holo_series_differentiable [FT13CACHyp T_holo_series_differentiable] : T_holo_series_differentiable := FT13CACHyp.out (P := T_holo_series_differentiable)
private abbrev C_holo_series_fderiv [FT13CACHyp T_holo_series_fderiv] : T_holo_series_fderiv := FT13CACHyp.out (P := T_holo_series_fderiv)
private theorem appendixCCechGuardedReadAtOverlap [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] (_ : T_5_flat_charts_cocycle) : T_c_1_cech_guarded_read_at_overlap := FT13CACHyp.out
private theorem appendixCCechReadAtOverlap [FT13CACHyp T_c_1_cech_read_at_overlap] (_ : T_5_flat_charts_cocycle) : T_c_1_cech_read_at_overlap := FT13CACHyp.out
private theorem appendixCScalarLiftCocycleOfCutRead [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read] (_ : T_5_flat_charts_cocycle) (_ : T_5_trial_ray_derivative) : T_c_1_scalar_lift_cocycle_of_cut_read := FT13CACHyp.out
private abbrev C_5_1_repair_coboundary_target_germ [FT13CACHyp T_5_1_repair_coboundary_target_germ] : T_5_1_repair_coboundary_target_germ := FT13CACHyp.out (P := T_5_1_repair_coboundary_target_germ)
private theorem sec5Repair_coboundary_target_germ [FT13CACHyp T_5_1_repair_coboundary_target_germ]
    (_flat : T_5_flat_charts_contact) (_atlas : T_5_flat_charts_cocycle)
    (S : K5Chart → K5Chart → Set P9Pt) (op : ∀ i j, IsOpen (S i j))
    (regular : ∀ i j, S i j ⊆ k5Overlap i j)
    (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (pointLaw : ∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let w := k5Transition i k x
      let y := k5Transition i j x
      b j k w + k5Multiplier j k y * b i j y - b i k w = h i j k w)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ S i j) (ik : x ∈ S i k)
    (jk : k5Transition i j x ∈ S j k) (ki : k5Transition i k x ∈ S k i) :
    (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 (k5Transition i k x)]
      h i j k :=
  C_5_1_repair_coboundary_target_germ S op regular h b pointLaw i j k x ij ik jk ki
private theorem sec5RepairFromCochain_point_shift
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (d : Fin 5) :
    (sec5RepairFromCochain n P C b).point i j x d - C.point i j x d =
      p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n := by
  change C.point i j x d + _ - C.point i j x d = _
  abel
private theorem sec5RepairFromCochain_point_restriction
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (d : Fin 5) :
    restriction n ((sec5RepairFromCochain n P C b).point i j x d) =
      restriction n (C.point i j x d) := by
  change restriction n (C.point i j x d +
    p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n) = _
  rw [map_add, map_smul, highestGenerator, map_pow, restriction_parameter, parameter_pow_succ,
    smul_zero, add_zero]
private theorem contactVector_zero (x : P9Pt) : p81ContactVector (fun _ => 0) x = 0 := by
  funext d
  match d with
  | 0 => simp [p81ContactVector, p9D]
  | 1 => simp [p81ContactVector, p9D]
  | 2 => simp [p81ContactVector, p9D]
  | 3 => simp [p81ContactVector, p9D]
  | 4 => simp [p81ContactVector, p9D]
private theorem contactVector_congr_germ {x : P9Pt} {f g : P9Pt → ℂ} (same : f =ᶠ[𝓝 x] g) :
    p81ContactVector f x = p81ContactVector g x := by
  have value : f x = g x := same.self_of_nhds
  have derivative : fderiv ℂ f x = fderiv ℂ g x := same.fderiv_eq
  simp only [p81ContactVector, p9D, value, derivative]
private theorem sec5RepairFromCochain_log_restriction [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (r : ℕ), r ≤ n →
    (sec5RepairFromCochain n P C b).logCoeff i j r x = C.logCoeff i j r x :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.1
private theorem sec5RepairFromCochain_independent_point [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (_ : T_5_jet_coeff_truncate)
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (i j : K5Chart), P.independent i j → ∀ (x : P9Pt) {U : Set P9Pt},
    IsOpen U → k5Transition i j x ∈ U →
    DifferentiableAt ℂ (C.logCoeff i j (n + 1)) (k5Transition i j x) →
    DifferentiableAt ℂ (b i j) (k5Transition i j x) →
    C.point i j x = generationPointFromLog (n + 1) (C.logCoeff i j) i j x →
    let D := sec5RepairFromCochain n P C b
    D.point i j x = generationPointFromLog (n + 1) (D.logCoeff i j) i j x :=
  fun _ _ => (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.1
private theorem sec5TubeOverlap_open [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  fun _ => (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem sec5RepairFromCochain_glues [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (_ : T_holo_osgood) (_ : T_6_jet_trunc_lift)
    (_ : T_5_flat_charts_cocycle) (_ : T_5_flat_charts_contact)
    (_ : T_5_contact_bracket_chart_naturality)
    (n : ℕ), Sec5HighestPointInputLaw n → Sec5HighestPointOuterLaw n →
    ∀ (P : GenerationPresentation) (C : GenerationStage (n + 1))
      (b : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ), 0 < δ → 1 < R →
    let S := sec5TubeOverlap δ R
    let D := sec5RepairFromCochain n P C b
    (∀ i j d, JetHolomorphicOn (n + 1) (fun x => C.point i j x d) (S i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ d, C.point i i x d = algebraMap ℂ _ (x d)) →
    (∀ i j, ∀ x ∈ S i j, stagePointJetBody (n + 1) (C.point i j x) = k5Transition i j x) →
    (∀ i j, ∀ x ∈ S i j, AnalyticAt ℂ (b i j) (k5Transition i j x)) →
    (∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let y := k5Transition i j x
      let z := k5Transition i k x
      b j k z + k5Multiplier j k y * b i j y - b i k z = sec5TrialTripleHamiltonian n C i j k z) →
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k →
      let z := k5Transition i k x
      let V := sec5TrialTripleDisplacement n C i j k x
      (∀ q, generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q =
        V q • highestGenerator n) ∧
      V = -p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := S } :=
  fun _ _ _ _ _ _ => (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointInputLaw_proof [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_multivariate_comp_inner) (_ : T_6_jet_trunc_lift)
    (_ : T_6_jet_trunc_residue) (_ : T_6_jet_trunc_truncate)
    (_ : T_6_jet_trunc_ring_hom) (_ : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ), Sec5HighestPointInputLaw n :=
  fun _ _ _ _ _ _ _ _ => (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointOuterLaw_proof [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_trunc_lift) (_ : T_6_jet_trunc_residue)
    (_ : T_6_jet_trunc_ring_hom) (n : ℕ), Sec5HighestPointOuterLaw n :=
  fun _ _ _ _ _ => (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem exact_trial_defect [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ft13_repair_gluing_v1] {n : ℕ} (C : GenerationStage (n+1)) (good : IsFiniteContactStage C)
    (δ R : ℝ) (within : ∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ R i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ sec5TubeOverlap δ R i j)
    (ik : x ∈ sec5TubeOverlap δ R i k) (jk : k5Transition i j x ∈ sec5TubeOverlap δ R j k) :
    (sec5TrialTripleDisplacement n C i j k x = 0) ∧
      sec5TrialTripleHamiltonian n C i j k =ᶠ[𝓝 (k5Transition i k x)] 0 := by
  let S := sec5TubeOverlap δ R
  have exactTriple (u v w : K5Chart) (z : P9Pt) (uv : z ∈ S u v) (vw : k5Transition u v z ∈ S v w) :
      ∀ d, generationPointComp (n+1) (C.point v w) (C.point u v) z d = C.point u w z d :=
    (good.2.2.2.2.2.2 u v w z (within _ _ uv) (show stagePointJetBody (n+1) (C.point u v z) ∈ C.overlap v w from (flat u v z uv).symm ▸ within _ _ vw)).2
  have zeroV (u v w : K5Chart) (z : P9Pt) (uv : z ∈ S u v) (vw : k5Transition u v z ∈ S v w) :
      sec5TrialTripleDisplacement n C u v w z = 0 := by
    funext d
    simp [sec5TrialTripleDisplacement,exactTriple u v w z uv vw d,jetCoeff]
  have zeroHam (u v w : K5Chart) (z : P9Pt) (uv : z ∈ S u v) (uw : z ∈ S u w)
      (vw : k5Transition u v z ∈ S v w) :
      sec5TrialTripleHamiltonian n C u v w (k5Transition u w z) = 0 := by
    simp [sec5TrialTripleHamiltonian,(C_5_flat_charts_cocycle.2.1 u w z uw.2.1).2,
      zeroV u v w z uv vw,k5Alpha]
  obtain ⟨ki,back⟩ := C_5_flat_charts_cocycle.2.1 i k x ik.2.1
  have germ := sec5Repair_coboundary_target_germ C_5_flat_charts_contact C_5_flat_charts_cocycle S
    (sec5TubeOverlap_open C_5_flat_charts_contact δ R) (fun _ _ _ h => h.2.1)
    (sec5TrialTripleHamiltonian n C) (fun _ _ _ => 0)
    (fun u v w z uv uw vw => by simp [zeroHam u v w z uv uw vw]) i j k x ij ik jk
    (show k5Transition i k x ∈ S k i from ⟨ik.2.2,ki,back.symm ▸ ik.1⟩)
  exact ⟨zeroV i j k x ij jk,by
    filter_upwards [germ] with w hw
    simpa [contactSectionPush,Pi.zero_apply] using hw.symm⟩

private theorem analytic_optical_contact_update [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_contact_bracket_chart_naturality] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ideal_calculus] [FT13CACHyp T_5_jet_coeff_basic] [FT13CACHyp T_5_jet_coeff_truncate] [FT13CACHyp T_6_jet_multivariate_comp_inner] [FT13CACHyp T_6_jet_trunc_eq_iff_congruent] [FT13CACHyp T_6_jet_trunc_lift] [FT13CACHyp T_6_jet_trunc_residue] [FT13CACHyp T_6_jet_trunc_ring_hom] [FT13CACHyp T_6_jet_trunc_truncate] [FT13CACHyp T_holo_osgood] [FT13CACHyp T_5_ft13_repair_gluing_v1] {n : ℕ} (P : GenerationPresentation) (C : GenerationStage (n+1))
    (H : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ) (positive : 0 < δ) (wide : 1 < R)
    (good : IsFiniteContactStage C) (within : ∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ R i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ R i j,
      C.point i j z = generationPointFromLog (n+1) (C.logCoeff i j) i j z)
    (oldGauge : ∀ i j, P.independent i j → ∀ m, m ≤ n+1 →
      C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ R j i))
    (regular : ∀ i j, AnalyticOnNhd ℂ (H i j) (sec5TubeOverlap δ R j i))
    (closed : IsC1ScalarLiftCocycleOnTube δ R H) :
    OpticalContactUpdateLawsIndependent n P C (addOpticalContactClass n P C H δ R) H := by
  let S := sec5TubeOverlap δ R
  let b := fun i j w => -H i j w
  let D := addOpticalContactClass n P C H δ R
  have op := sec5TubeOverlap_open C_5_flat_charts_contact δ R
  have back {i j : K5Chart} {z : P9Pt} (hz : z ∈ S i j) : k5Transition i j z ∈ S j i := by
    obtain ⟨ji,inv⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
    exact ⟨hz.2.2,ji,inv.symm ▸ hz.1⟩
  have hol {f : P9Pt → ℂ} {i j : K5Chart} (hf : f ∈ k5CubicGauge (S i j)) : AnalyticOnNhd ℂ f (S i j) := by
    obtain ⟨zero,down,_⟩ := C_5_ideal_calculus 5 k5NormalIdx (S i j) (op i j)
    exact (zero f).1 (down 0 f (down 1 f (down 2 f hf)))
  have holB (i j : K5Chart) (x : P9Pt) (hx : x ∈ S i j) : AnalyticAt ℂ (b i j) (k5Transition i j x) :=
    (regular i j _ (back hx)).neg
  have defect := exact_trial_defect C good δ R within flat
  refine ⟨?_,?_,?_,sec5RepairFromCochain_point_restriction n P C b,
    sec5RepairFromCochain_log_restriction n P C b,?_,?_⟩
  · apply sec5RepairFromCochain_glues C_5_jet_coeff_basic C_holo_osgood C_6_jet_trunc_lift
      C_5_flat_charts_cocycle C_5_flat_charts_contact C_5_contact_bracket_chart_naturality n
      (sec5HighestPointInputLaw_proof C_holo_osgood C_5_jet_coeff_basic C_6_jet_multivariate_comp_inner
        C_6_jet_trunc_lift C_6_jet_trunc_residue C_6_jet_trunc_truncate C_6_jet_trunc_ring_hom C_6_jet_trunc_eq_iff_congruent n)
      (sec5HighestPointOuterLaw_proof C_holo_osgood C_5_jet_coeff_basic C_6_jet_trunc_lift
        C_6_jet_trunc_residue C_6_jet_trunc_ring_hom n) P C b δ R positive wide
    · exact fun i j d m => (good.2.2.2.2.1 i j d m).mono (within i j)
    · intro i x hx d
      obtain ⟨pair,idX,_⟩ := C_5_flat_charts_cocycle.1 i x
      exact (good.2.2.1 i).2 x ((good.2.1 i i).2 (within i i ⟨hx,pair,idX.symm ▸ hx⟩)) d
    · exact flat
    · exact holB
    · intro i j k x ij ik jk y z
      have e := closed.2.2 i j k x ij.1 ij.2.1 ij.2.2 jk.2.1 jk.2.2
      have comp := (C_5_flat_charts_cocycle.2.2.1 i j k x ij.2.1 jk.2.1).2.1
      change H i k (k5Transition j k y) = k5Multiplier j k y * H i j y + H j k (k5Transition j k y) at e
      change k5Transition j k y = z at comp
      rw [comp] at e
      have eqzero := (defect i j k x ij ik jk).2.self_of_nhds
      change sec5TrialTripleHamiltonian n C i j k z = (0:ℂ) at eqzero
      change -H j k z + k5Multiplier j k y * (-H i j y) - (-H i k z) = _
      rw [eqzero,e]
      ring
    · intro i j k x ij ik jk z V
      obtain ⟨v,h⟩ := defect i j k x ij ik jk
      have comp := (good.2.2.2.2.2.2 i j k x (within _ _ ij) (show stagePointJetBody (n+1) (C.point i j x) ∈ C.overlap j k from (flat i j x ij).symm ▸ within _ _ jk)).2
      have hvec : p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z = 0 := (contactVector_congr_germ h).trans (contactVector_zero z)
      exact ⟨fun d => by simp [comp d,show V = 0 from v],by rw [hvec,neg_zero]; exact v⟩
  · intro i j ind x hx
    exact sec5RepairFromCochain_independent_point C_5_jet_coeff_basic C_5_jet_coeff_truncate n P C b i j ind x
      (op j i) (back hx) (hol (oldGauge i j ind (n+1) le_rfl) _ (back hx)).differentiableAt
      (holB i j x hx).differentiableAt (points i j ind x hx)
  · intro i j z _ d
    have negV : p81ContactVector (b i j) (k5Transition i j z) = -p81ContactVector (H i j) (k5Transition i j z) := by
      funext s
      fin_cases s <;> simp [b,p81ContactVector,p9D,fderiv_fun_neg] <;> ring
    exact (sec5RepairFromCochain_point_shift n P C b i j z d).trans
      (congrArg (fun v : P9Pt => v d • highestGenerator n) negV)
  · intro i j ind z
    simp [addOpticalContactClass,sec5RepairFromCochain,ind]
  · intro gauge i j ind m hm
    obtain ⟨_,_,add,_,_,_,_,_,_,congr,_,_⟩ := C_5_ideal_calculus 5 k5NormalIdx (S j i) (op j i)
    by_cases changed : P.independent i j ∧ m = n+1
    · refine congr 3 _ _ (add 3 _ _ (oldGauge i j ind m hm) (gauge i j)).1 ?_
      intro w _
      simp [addOpticalContactClass,sec5RepairFromCochain,changed]
    · refine congr 3 _ _ (oldGauge i j ind m hm) ?_
      intro w _
      simp [addOpticalContactClass,sec5RepairFromCochain,changed]

private theorem c1CechUnitPivot (P : GenerationPresentation) (s : P1P1Chart) (q : ℂ × ℂ) :
    appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 := by
  simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]

private theorem c1CechUnitRayContinuous (P : GenerationPresentation) (s : P1P1Chart) (i : Index) :
    Continuous (fun q => appendixCUnitChartRay P s q i) := by
  have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
      Continuous (fun q => p1Spinor b (f q) j) := by
    unfold p1Spinor
    split <;> first | exact continuous_const | exact hf
  exact (spin _ _ _ continuous_fst.neg).mul (spin _ _ _ continuous_snd.neg)

private theorem c1CechClassInputContinuous (P : GenerationPresentation) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (e : Index →₀ ℕ) :
    Continuous (fun q => (appendixCClassRayInput P m c s q).1.coeff e) := by
  let read : D5Poly →ₗ[ℂ] ℂ :=
    (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  change Continuous (fun q => read (appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q))
  simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_)
  exact ((c1CechUnitRayContinuous P s i).mul (c1CechUnitRayContinuous P s j)).mul continuous_const

private theorem c1CechMoorePenroseContinuous (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (P : GenerationPresentation) (lower : C1HomogeneousPartial) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (e : Index →₀ ℕ) :
    Continuous (fun q => (appendixCClassMoorePenrose P lower m c s q).coeff e) := by
  have down : Continuous (ULift.down : ULift.{0} (ℂ × ℂ) → ℂ × ℂ) := continuous_uliftDown
  have up : Continuous (ULift.up : ℂ × ℂ → ULift.{0} (ℂ × ℂ)) := continuous_uliftUp
  have lifted := (moorePenrose lower).2.1 m
    (fun q : ULift.{0} (ℂ × ℂ) => appendixCUnitChartRay P s q.down) (appendixCUnitChartPivot P s)
    (fun q => c1CechUnitPivot P s q.down) (fun i => (c1CechUnitRayContinuous P s i).comp down)
    (fun q => appendixCClassRayInput P m c s q.down)
    (fun j => (c1CechClassInputContinuous P m c s j).comp down) e
  exact lifted.comp up

private theorem c1CechMoorePenroseRight (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (P : GenerationPresentation) (lower : C1HomogeneousPartial) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (q : ℂ × ℂ) :
    wRayD (appendixCUnitChartRay P s q) (appendixCClassMoorePenrose P lower m c s q) =
      ((m : ℂ) + 1) • appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q :=
  (moorePenrose lower).1 m (appendixCUnitChartRay P s q) (appendixCUnitChartPivot P s)
    (c1CechUnitPivot P s q) (appendixCClassRayInput P m c s q)

private theorem appendixCCechComputedPrimitiveRay (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive) (P : GenerationPresentation)
    (lower : C1HomogeneousPartial) (R : ℝ≥0) (hR : 0 < R) (δ : ℝ) (m : ℕ) (c : D5C m) :
    let a := appendixCComputedClassPrimitives P lower R m c
    ∀ i, ∀ z ∈ k5Tube δ R,
      let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2, z 4)) =
        (1 / 2 : ℂ) • wTensorValue (appendixCFischerClassSection m c).1 k := by
  intro a
  exact (localPrimitive.1 P R hR δ m (appendixCFischerClassSection m c)
    (appendixCClassMoorePenrose P lower m c)
    (fun s e => (c1CechMoorePenroseContinuous moorePenrose P lower m c s e).continuousOn)
    (fun s q _ => c1CechMoorePenroseRight moorePenrose P lower m c s q)).2

private theorem appendixCActualFixedLiftScalarCocycle [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] [FT13CACHyp T_c_1_cech_read_at_overlap] [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read]
    (moorePenrose : T_c_1_ray_moore_penrose.{0}) (localPrimitive : T_c_1_local_primitive)
    (cocycle : T_5_flat_charts_cocycle) (ray : T_5_trial_ray_derivative)
    (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (lower : C1HomogeneousPartial) (R : ℝ≥0) (hR : 0 < R) (δ r : ℝ) (nested : r ≤ R)
    (m : ℕ) (c : D5C m) :
    IsC1ScalarLiftCocycleOnTube δ r ((appendixCFischerMoorePenrosePresentation P lower R).liftCorrection m c) ∧
    IsC1ScalarLiftCocycleOnTube δ r ((appendixCGuardedC1Presentation P lower R).liftCorrection m c) := by
  let a := appendixCComputedClassPrimitives P lower R m c
  let H := (appendixCFischerClassSection m c).1
  have nestedTube (z : P9Pt) (hz : z ∈ k5Tube δ r) : z ∈ k5Tube δ R :=
    ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1.trans_le nested, hz.2.2.2.2.trans_le nested⟩
  have readRay (i : K5Chart) (z : P9Pt) (hz : z ∈ k5Tube δ r) :
      let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2, z 4)) = (1 / 2 : ℂ) • wTensorValue H k :=
    appendixCCechComputedPrimitiveRay moorePenrose localPrimitive P lower R hR δ m c i z (nestedTube z hz)
  change IsC1ScalarLiftCocycleOnTube δ r (appendixCReadFixedLift P a) ∧
    IsC1ScalarLiftCocycleOnTube δ r (appendixCGuardedReadFixedLift P R a)
  refine ⟨appendixCScalarLiftCocycleOfCutRead cocycle ray P pres δ r a H readRay _ ?_,
    appendixCScalarLiftCocycleOfCutRead cocycle ray P pres δ r a H readRay _
      (appendixCCechGuardedReadAtOverlap cocycle P R r δ nested a)⟩
  intro i j z _ common _ _ _
  exact appendixCCechReadAtOverlap cocycle P a i j z common

private theorem summed_contact_lifts_closed [FT13CACHyp T_5_flat_charts_cocycle] (δ R : ℝ)
    (L : ℕ → K5Chart → K5Chart → P9Pt → ℂ)
    (laws : ∀ r, IsC1ScalarLiftCocycleOnTube δ R (L r))
    (conv : ∀ i j, ∀ z ∈ sec5TubeOverlap δ R j i, Summable (fun r => L r i j z)) :
    IsC1ScalarLiftCocycleOnTube δ R (fun i j z => ∑' r, L r i j z) := by
  have rev {i j} {z} (hz : z ∈ sec5TubeOverlap δ R i j) :
      k5Transition i j z ∈ sec5TubeOverlap δ R j i := by
    obtain ⟨ok,back⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
    exact ⟨hz.2.2,ok,back.symm ▸ hz.1⟩
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    simp only [fun r => (laws r).1 i z hz,tsum_zero]
  · intro i j z hz ok w hw
    have s := (conv i j w (rev ⟨hz,ok,hw⟩)).hasSum
    have e := (s.mul_left (k5Multiplier j i w)).neg
    have eq (r : ℕ) := (laws r).2.1 i j z hz ok hw
    exact (e.congr_fun (fun r => eq r)).tsum_eq
  · intro i j k z hz ok w hw ok' v hv
    have s := (conv i j w (rev ⟨hz,ok,hw⟩)).hasSum
    have t := (conv j k v (rev ⟨hw,ok',hv⟩)).hasSum
    have eq (r : ℕ) := (laws r).2.2 i j k z hz ok hw ok' hv
    exact (((s.mul_left (k5Multiplier j k w)).add t).congr_fun (fun r => eq r)).tsum_eq

private theorem fixed_optical_correction_closed [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_trial_ray_derivative] [FT13CACHyp T_c_1_local_primitive] [FT13CACHyp T_c_1_ray_moore_penrose.{0}] [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] [FT13CACHyp T_c_1_cech_read_at_overlap] [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read] {k : ℕ} (n : ℕ) (a : GenerationInput k)
    (p : GenerationParam k) (C : GenerationStage (n+1)) (P : GenerationPresentation)
    (pres : IsGenerationPresentation P) (lower : C1HomogeneousPartial) (R : ℝ≥0) (hR : 0 < R)
    (δ r : ℝ) (nested : r ≤ R) :
    let Q := appendixCFischerMoorePenrosePresentation P lower R
    let L := fun m => Q.liftCorrection (m+2) (opticalTrialClass n a p C m)
    (∀ i j, ∀ z ∈ sec5TubeOverlap δ r j i, Summable (fun m => L m i j z)) →
      IsC1ScalarLiftCocycleOnTube δ r (fun i j z => ∑' m, L m i j z) := by
  intro Q L conv
  apply summed_contact_lifts_closed δ r L _ conv
  intro m
  exact (appendixCActualFixedLiftScalarCocycle C_c_1_ray_moore_penrose C_c_1_local_primitive
    C_5_flat_charts_cocycle C_5_trial_ray_derivative P pres lower R hR δ r nested (m+2)
    (opticalTrialClass n a p C m)).1

private theorem fixed_optical_weight_analytic [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_poly_pderiv_hom] [FT13CACHyp T_c_1_fixed_lift] [FT13CACHyp T_5_ft13_repair_gluing_v1] {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n+1)) (P : GenerationPresentation) (R : ℝ≥0) (r δ : ℝ)
    (big : 0 < R) (nested : r ≤ R) (m : ℕ) (i j : K5Chart) :
    AnalyticOnNhd ℂ (fixedOpticalWeight n a p C P R m i j) (sec5TubeOverlap δ r j i) := by
  let c := opticalTrialClass n a p C m
  have guard := (C_c_1_fixed_lift C_5_poly_pderiv_hom).2.2.2.2.1 P R big (m+2) c i j
  have angle {z : P9Pt} (hz : z ∈ k5Tube δ r) : (z 2,z 4) ∈ p1p1ChartDomain (R:ℝ) :=
    ⟨⟨hz.2.2.2.1.trans_le nested,False.elim⟩,⟨hz.2.2.2.2.trans_le nested,False.elim⟩⟩
  have valid (w : P9Pt) (h : w ∈ sec5TubeOverlap δ r j i) : w ∈ appendixCAngularLiftOverlap R i j :=
    ⟨h.2.1,angle h.1,angle h.2.2⟩
  intro w hw
  apply (guard w (valid w hw)).congr
  filter_upwards [(sec5TubeOverlap_open C_5_flat_charts_contact δ r j i).mem_nhds hw] with y hy
  simp [fixedOpticalWeight,appendixCGuardedC1Presentation,appendixCFischerMoorePenrosePresentation,
    appendixCSetConstructedLift,appendixCGuardedReadFixedLift,appendixCComputedClassPrimitives,c,valid y hy]

private theorem contact_field_of_normal_series [FT13CACHyp T_holo_osgood] [FT13CACHyp T_holo_series_differentiable] [FT13CACHyp T_holo_series_fderiv] (U : Set P9Pt) (op : IsOpen U) (f : ℕ → P9Pt → ℂ)
    (hol : ∀ m, AnalyticOnNhd ℂ (f m) U) (bound : LocallyBoundedWeightSum U f) :
    let H := fun z => ∑' m, f m z
    AnalyticOnNhd ℂ H U ∧ ∀ z ∈ U, HasSum (fun m => f m z) (H z) ∧
      ∀ d, HasSum (fun m => p81ContactVector (f m) z d) (p81ContactVector H z d) := by
  intro H
  have diff (m : ℕ) : DifferentiableOn ℂ (f m) U := (hol m).differentiableOn
  have sums := C_holo_series_differentiable P9Pt ℕ U f op diff bound
  have derivs := C_holo_series_fderiv P9Pt ℕ U f op diff bound
  refine ⟨C_holo_osgood P9Pt U H op sums.1,?_⟩
  intro z hz
  have value := sums.2 z hz
  have partialD (j : Fin 5) : HasSum (fun m => p9D j (f m) z) (p9D j H z) := by
    let v : P9Pt := Pi.single j 1
    obtain ⟨e,he,_,u,su,bounded⟩ := derivs.2 v z hz
    have sm : Summable (fun m => fderiv ℂ (f m) z v) :=
      Summable.of_norm_bounded su (fun m => bounded m z (Metric.mem_ball_self he))
    change HasSum (fun m => fderiv ℂ (f m) z v) (fderiv ℂ H z v)
    rw [derivs.1 z hz v]
    exact sm.hasSum
  refine ⟨value,?_⟩
  intro d
  fin_cases d
  · exact (value.sub ((partialD 2).mul_left (z 2))).sub ((partialD 3).mul_left (z 3))
  · exact partialD 2
  · exact ((partialD 0).mul_left (z 2)).sub (partialD 1)
  · exact ((partialD 0).mul_left (z 3)).sub (partialD 4)
  · exact partialD 3

private theorem fixed_optical_weight_sum [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_poly_pderiv_hom] [FT13CACHyp T_5_trial_ray_derivative] [FT13CACHyp T_c_1_fixed_lift] [FT13CACHyp T_c_1_local_primitive] [FT13CACHyp T_c_1_ray_moore_penrose.{0}] [FT13CACHyp T_holo_osgood] [FT13CACHyp T_holo_series_differentiable] [FT13CACHyp T_holo_series_fderiv] [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] [FT13CACHyp T_c_1_cech_read_at_overlap] [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read] [FT13CACHyp T_5_ft13_repair_gluing_v1] {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n+1)) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (R : ℝ≥0) (big : 0 < R) (δ r : ℝ) (nested : r ≤ R) :
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    (∀ i j, LocallyBoundedWeightSum (sec5TubeOverlap δ r j i) (fun m => L m i j)) →
      IsC1ScalarLiftCocycleOnTube δ r H ∧
      ∀ i j, AnalyticOnNhd ℂ (H i j) (sec5TubeOverlap δ r j i) ∧
        ∀ z ∈ sec5TubeOverlap δ r j i, HasSum (fun m => L m i j z) (H i j z) ∧
          ∀ d, HasSum (fun m => p81ContactVector (L m i j) z d) (p81ContactVector (H i j) z d) := by
  intro L H bounds
  have sums (i j : K5Chart) := contact_field_of_normal_series (sec5TubeOverlap δ r j i)
    (sec5TubeOverlap_open C_5_flat_charts_contact δ r j i) (fun m => L m i j)
    (fun m => fixed_optical_weight_analytic n a p C P R r δ big nested m i j) (bounds i j)
  exact ⟨fixed_optical_correction_closed n a p C P pres C_5_poly_pderiv_hom R big δ r nested
    (fun i j z hz => ((sums i j).2 z hz).1.summable),sums⟩

private theorem corrected_contact_from_optical_weights [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_contact_bracket_chart_naturality] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ideal_calculus] [FT13CACHyp T_5_jet_coeff_basic] [FT13CACHyp T_5_jet_coeff_truncate] [FT13CACHyp T_5_poly_pderiv_hom] [FT13CACHyp T_5_trial_ray_derivative] [FT13CACHyp T_6_jet_multivariate_comp_inner] [FT13CACHyp T_6_jet_trunc_eq_iff_congruent] [FT13CACHyp T_6_jet_trunc_lift] [FT13CACHyp T_6_jet_trunc_residue] [FT13CACHyp T_6_jet_trunc_ring_hom] [FT13CACHyp T_6_jet_trunc_truncate] [FT13CACHyp T_c_1_fixed_lift] [FT13CACHyp T_c_1_local_primitive] [FT13CACHyp T_c_1_ray_moore_penrose.{0}] [FT13CACHyp T_holo_osgood] [FT13CACHyp T_holo_series_differentiable] [FT13CACHyp T_holo_series_fderiv] [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] [FT13CACHyp T_c_1_cech_read_at_overlap] [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read] [FT13CACHyp T_5_ft13_repair_gluing_v1] {k : ℕ} (n : ℕ) (a : GenerationInput k)
    (p : GenerationParam k) (C : GenerationStage (n+1)) (P : GenerationPresentation)
    (pres : IsGenerationPresentation P) (R : ℝ≥0) (δ r : ℝ) (pos : 0 < δ) (wide : 1 < r)
    (nested : r ≤ R) (good : IsFiniteContactStage C)
    (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n+1) (C.logCoeff i j) i j z)
    (oldGauge : ∀ i j, P.independent i j → ∀ m, m ≤ n+1 →
      C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) :
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    let D := addOpticalContactClass n P C H δ r
    (∀ i j, LocallyBoundedWeightSum (sec5TubeOverlap δ r j i) (fun m => L m i j)) →
      OpticalContactUpdateLawsIndependent n P C D H ∧
      (∀ i j, P.independent i j → ∀ w ∈ D.overlap j i,
        HasSum (fun m => L m i j w) (D.logCoeff i j (n+1) w - C.logCoeff i j (n+1) w)) ∧
      ∀ i j z, z ∈ D.overlap i j → ∀ d,
        HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n+1) (D.point i j z d - C.point i j z d) (n+1)) := by
  intro L H D bound
  have big : (0:ℝ) < R := (zero_lt_one.trans wide).trans_le nested
  obtain ⟨closed,regular⟩ := fixed_optical_weight_sum n a p C P pres R (by exact_mod_cast big) δ r nested bound
  have update := analytic_optical_contact_update P C H δ r pos wide good within flat points oldGauge
    (fun i j => (regular i j).1) closed
  refine ⟨update,?_,?_⟩
  · intro i j ind w hw
    rw [update.2.2.2.2.2.1 i j ind w,add_sub_cancel_left]
    exact ((regular i j).2 w hw).1
  · intro i j z hz d
    obtain ⟨ji,inv⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
    have dest : k5Transition i j z ∈ sec5TubeOverlap δ r j i := ⟨hz.2.2,ji,inv.symm ▸ hz.1⟩
    have row := ((regular i j).2 _ dest).2 d
    rw [update.2.2.1 i j z hz d]
    have one : jetCoeff (n+1) (highestGenerator n) (n+1) = 1 := by
      simpa [highestGenerator] using (C_5_jet_coeff_basic (n+1)).2.2.2.2.1 (n+1) (n+1) le_rfl
    rw [(C_5_jet_coeff_basic (n+1)).2.1,one,mul_one]
    exact row.neg

private theorem skyNormalScale_apply (t : ℂ) (z : P9Pt) (j : Fin 5) :
    skyNormalScale t z j = if j ∈ k5NormalIdx then t * z j else z j := by
  by_cases mem : j ∈ k5NormalIdx <;> simp [skyNormalScale,skyNormalProjection,mem]
  all_goals ring

private theorem normalProjection_expansion (z : P9Pt) :
    skyNormalProjection z = ∑ i ∈ k5NormalIdx, z i • Pi.single i (1 : ℂ) := by
  funext j
  classical
  by_cases h : j ∈ k5NormalIdx <;> simp [skyNormalProjection,Finset.sum_apply,Pi.single_apply,h]

private theorem normal_euler_on_open {U : Set P9Pt} (op : IsOpen U) (d : ℕ) (f : P9Pt → ℂ)
    (hol : AnalyticOnNhd ℂ f U) (degree : IsSkyNormalHomogeneousOn U d f) (z : P9Pt) (hz : z ∈ U) :
    ∑ i ∈ k5NormalIdx, z i * p9D i f z = (d : ℂ) * f z := by
  have line : HasDerivAt (fun t : ℂ => skyNormalScale t z) (skyNormalProjection z) 1 := by
    have hcoord : ∀ j : Fin 5, HasFDerivAt (fun t : ℂ => skyNormalScale t z j)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (skyNormalProjection z j)) 1 := fun j => by
      by_cases hj : j ∈ k5NormalIdx
      · have hd : HasDerivAt (fun t : ℂ => skyNormalScale t z j) (skyNormalProjection z j) 1 := by
          simpa [skyNormalScale_apply, skyNormalProjection, hj] using (hasDerivAt_id (1 : ℂ)).mul_const (z j)
        exact hd.hasFDerivAt
      · have hd : HasDerivAt (fun t : ℂ => skyNormalScale t z j) (skyNormalProjection z j) 1 := by
          simpa [skyNormalScale_apply, skyNormalProjection, hj] using hasDerivAt_const (1 : ℂ) (z j)
        exact hd.hasFDerivAt
    have hd := (hasFDerivAt_pi.mpr hcoord).hasDerivAt
    convert hd using 1
    ext j
    simp
  have one : skyNormalScale 1 z = z := by simp [skyNormalScale]
  have near := line.continuousAt.tendsto.eventually (op.mem_nhds (one.symm ▸ hz))
  have eq : (fun t : ℂ => f (skyNormalScale t z)) =ᶠ[𝓝 1] (fun t => t^d * f z) := by
    filter_upwards [near,eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with t ht nt
    exact degree t nt z hz ht
  have left := (hol z hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 line one.symm
  have eqD := left.deriv.symm.trans (eq.deriv_eq.trans ((hasDerivAt_pow d (1:ℂ)).mul_const (f z)).deriv)
  simpa [normalProjection_expansion,map_sum,map_smul,p9D] using eqD

private theorem normal_homogeneous_partial {U : Set P9Pt} (op : IsOpen U) (d : ℕ) (f : P9Pt → ℂ)
    (hol : AnalyticOnNhd ℂ f U) (degree : IsSkyNormalHomogeneousOn U (d+1) f)
    (i : Fin 5) (hi : i ∈ k5NormalIdx) : IsSkyNormalHomogeneousOn U d (p9D i f) := by
  intro t ht z hz hz'
  let A := skyNormalScale t
  have eq : (fun w => f (A w)) =ᶠ[𝓝 z] (fun w => t^(d+1) • f w) := by
    filter_upwards [op.mem_nhds hz,A.continuous.continuousAt.tendsto.eventually (op.mem_nhds hz')] with w hw hw'
    exact degree t ht w hw hw'
  have left := (hol _ hz').differentiableAt.hasFDerivAt.comp z A.hasFDerivAt
  have right := (hol _ hz).differentiableAt.hasFDerivAt.const_smul (t^(d+1))
  have acted := congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single i 1))
    (left.fderiv.symm.trans ((eq.fderiv_eq (𝕜 := ℂ)).trans right.fderiv))
  have eigen : A (Pi.single i 1) = t • Pi.single i (1 : ℂ) := by
    funext j
    rw [show A (Pi.single i 1) j = _ from skyNormalScale_apply t _ j]
    by_cases ij : i = j
    · subst j; simp [hi]
    · simp [ij]
  change fderiv ℂ f (A z) (A (Pi.single i 1)) = t^(d+1) * p9D i f z at acted
  rw [eigen,map_smul,smul_eq_mul,pow_succ] at acted
  apply mul_left_cancel₀ ht
  change t * (fderiv ℂ f (A z) (Pi.single i 1)) = _
  rw [acted]
  ring

private theorem normal_weight_series_ideal [FT13CACHyp T_holo_osgood] [FT13CACHyp T_holo_series_differentiable] [FT13CACHyp T_holo_series_fderiv] (U : Set P9Pt) (op : IsOpen U) (k : ℕ)
    (f : ℕ → P9Pt → ℂ) (hol : ∀ m, AnalyticOnNhd ℂ (f m) U)
    (degree : ∀ m, IsSkyNormalHomogeneousOn U (m+k) (f m))
    (bound : LocallyBoundedWeightSum U f) :
    (fun z => ∑' m, f m z) ∈ k5GenIdeal k5NormalIdx U k := by
  induction k generalizing f with
  | zero =>
    exact C_holo_osgood P9Pt U _ op
      (C_holo_series_differentiable P9Pt ℕ U f op (fun m => (hol m).differentiableOn) bound).1
  | succ k ih =>
    let c := fun m : ℕ => ((m+k+1 : ℕ) : ℂ)⁻¹
    let g := fun i m z => c m * p9D i (f m) z
    have normC (m : ℕ) : ‖c m‖ ≤ 1 := by
      simp only [c,norm_inv,Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ m+k+1 by omega))
    have hg (i : Fin 5) (m : ℕ) : AnalyticOnNhd ℂ (g i m) U := by
      intro z hz
      have h : AnalyticAt ℂ (p9D i (f m)) z :=
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1:ℂ) : P9Pt)).analyticAt _).comp (hol m z hz).fderiv
      exact analyticAt_const.mul h
    have bg (i : Fin 5) : LocallyBoundedWeightSum U (g i) := by
      intro z hz
      obtain ⟨e,he,sub,u,su,hs⟩ := (C_holo_series_fderiv P9Pt ℕ U f op
        (fun m => (hol m).differentiableOn) bound).2 (Pi.single i 1) z hz
      refine ⟨e,he,sub,u,su,fun m y hy => ?_⟩
      change ‖c m * p9D i (f m) y‖ ≤ u m
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (normC m)).trans (hs m y hy)
    have dg (i : Fin 5) (hi : i ∈ k5NormalIdx) (m : ℕ) : IsSkyNormalHomogeneousOn U (m+k) (g i m) := by
      intro t ht z hz htz
      have h := normal_homogeneous_partial op (m+k) (f m) (hol m) (degree m) i hi t ht z hz htz
      dsimp [g]
      rw [h]
      ring
    refine ⟨fun i z => ∑' m, g i m z,fun i hi => ih (g i) (hg i) (dg i hi) (bg i),?_⟩
    intro z hz
    have h (i : Fin 5) : HasSum (fun m => z i * g i m z) (z i * ∑' m, g i m z) :=
      ((C_holo_series_differentiable P9Pt ℕ U (g i) op (fun m => (hg i m).differentiableOn) (bg i)).2 z hz).mul_left (z i)
    have euler (m : ℕ) : f m z = ∑ i ∈ k5NormalIdx, z i * g i m z := by
      have e := normal_euler_on_open op (m+k+1) (f m) (hol m) (degree m) z hz
      have nz : ((m+k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m+k+1 ≠ 0 by omega)
      calc
        f m z = c m * (((m+k+1 : ℕ) : ℂ) * f m z) := by rw [← mul_assoc,show c m * ((m+k+1 : ℕ) : ℂ) = 1 from inv_mul_cancel₀ nz,one_mul]
        _ = _ := by rw [← e,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [g]; ring
    exact ((hasSum_sum fun i (_ : i ∈ k5NormalIdx) => h i).congr_fun euler).tsum_eq

private theorem appendixCEvalHomogeneousAtScaledPoint (d : ℕ) (f : D5Poly) (h : f ∈ d5Hom d)
    (t : ℂ) (x : Index → ℂ) : eval (t • x) f = t ^ d * eval x f := by
  classical
  have expand (y : Index → ℂ) : eval y f =
      ∑ e ∈ f.support, eval y (monomial e (f.coeff e)) := by
    rw [← map_sum, ← f.as_sum]
  rw [expand (t • x), expand x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have powDeg : e.prod (fun _ j => t ^ j) = t ^ d := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum,
      ← (show f.IsHomogeneous d from h).degree_eq_sum_deg_support he]
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul, powDeg]
  ring

private theorem normal_scale_transition (t : ℂ) (i j : K5Chart) (z : P9Pt) :
    k5Transition i j (skyNormalScale t z) = skyNormalScale t (k5Transition i j z) := by
  have kap (w : P9Pt) : k5FlipKappa (skyNormalScale t w) = skyNormalScale t (k5FlipKappa w) := by
    funext d
    fin_cases d <;> simp [k5FlipKappa,skyNormalScale_apply,k5NormalIdx]
    all_goals ring
  have pi (w : P9Pt) : k5FlipPi (skyNormalScale t w) = skyNormalScale t (k5FlipPi w) := by
    funext d
    fin_cases d <;> simp [k5FlipPi,skyNormalScale_apply,k5NormalIdx]
    all_goals ring
  unfold k5Transition
  by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [a,b,pi,kap]

private theorem normal_scale_cut (P : GenerationPresentation) (i : K5Chart) (t : ℂ) (z : P9Pt) :
    appendixCCechCut P i (skyNormalScale t z) = t • appendixCCechCut P i z := by
  funext b
  simp only [appendixCCechCut,hitBase,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp [generationFlatToPhysical,skyNormalScale_apply,k5NormalIdx]
  all_goals ring

private theorem fixed_optical_weight_normal_degree [FT13CACHyp T_5_poly_pderiv_hom] [FT13CACHyp T_c_1_local_primitive] [FT13CACHyp T_c_1_ray_moore_penrose.{0}] {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n+1)) (P : GenerationPresentation) (R : ℝ≥0) (hR : 0 < R)
    (δ r : ℝ) (nested : r ≤ R) (m : ℕ) (i j : K5Chart) :
    IsSkyNormalHomogeneousOn (sec5TubeOverlap δ r j i) (m+3) (fixedOpticalWeight n a p C P R m i j) := by
  let c := opticalTrialClass n a p C m
  let h := appendixCFischerClassSection (m+2) c
  let prim := appendixCComputedClassPrimitives P C_5_poly_pderiv_hom R (m+2) c
  have graded : WScalar0 R (m+3) prim :=
    (C_c_1_local_primitive.1 P R hR δ (m+2) h (appendixCClassMoorePenrose P C_5_poly_pderiv_hom (m+2) c)
      (fun s e => (c1CechMoorePenroseContinuous C_c_1_ray_moore_penrose
        P C_5_poly_pderiv_hom (m+2) c s e).continuousOn)
      (fun s q _ => c1CechMoorePenroseRight C_c_1_ray_moore_penrose
        P C_5_poly_pderiv_hom (m+2) c s q)).1
  have angle {z : P9Pt} (hz : z ∈ k5Tube δ r) : (z 2,z 4) ∈ p1p1ChartDomain (R:ℝ) :=
    ⟨⟨hz.2.2.2.1.trans_le nested,False.elim⟩,⟨hz.2.2.2.2.trans_le nested,False.elim⟩⟩
  intro t _ w hw _
  let z := k5Transition j i w
  let cut := appendixCCechCut P i z
  have first := appendixCEvalHomogeneousAtScaledPoint (m+3) _ (graded.2 i.swap (z 2,z 4) (angle hw.2.2)) t cut
  have last := appendixCEvalHomogeneousAtScaledPoint (m+3) _ (graded.2 j.swap (w 2,w 4) (angle hw.1)) t cut
  have read (y : P9Pt) : fixedOpticalWeight n a p C P R m i j y =
      k5Multiplier i j (k5Transition j i y) *
        eval (appendixCCechCut P i (k5Transition j i y)) (prim i.swap ((k5Transition j i y) 2,(k5Transition j i y) 4)) -
        eval (appendixCCechCut P i (k5Transition j i y)) (prim j.swap (y 2,y 4)) := rfl
  rw [read,read,normal_scale_transition,normal_scale_cut]
  change k5Multiplier i j (skyNormalScale t z) * _ - _ = t^(m+3) * (k5Multiplier i j z * _ - _)
  have mul : k5Multiplier i j (skyNormalScale t z) = k5Multiplier i j z := by
    simp [k5Multiplier,skyNormalScale_apply,k5NormalIdx]
  rw [mul]
  have h2 : (2 : Fin 5) ∉ k5NormalIdx := by decide
  have h4 : (4 : Fin 5) ∉ k5NormalIdx := by decide
  simp only [skyNormalScale_apply,h2,h4,↓reduceIte]
  rw [first,last]
  ring

private theorem tube_normal_scale (t : ℂ) (ht : t ≠ 0) {δ r : ℝ} {z : P9Pt} (hz : z ∈ k5Tube δ r) :
    skyNormalScale t z ∈ k5Tube (‖t‖*δ) r := by
  have pos := norm_pos_iff.mpr ht
  simpa [k5Tube,skyNormalScale_apply,k5NormalIdx,norm_mul,pos] using hz

private theorem optical_weights_on_inner_tube [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ft13_repair_gluing_v1] (δ r M B s : ℝ) (positive : 0 < δ) (nonneg : 0 ≤ B)
    (hs : 0 < s) (small : s ≤ 1) (ratio : s*B < 1) (L : ℕ → K5Chart → K5Chart → P9Pt → ℂ)
    (hom : ∀ m i j, IsSkyNormalHomogeneousOn (sec5TubeOverlap δ r j i) (m+3) (L m i j))
    (growth : ∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖L m i j z‖ ≤ M*B^m) :
    (∀ i j, sec5TubeOverlap (s*δ) r i j ⊆ sec5TubeOverlap δ r i j) ∧
    ∀ i j, LocallyBoundedWeightSum (sec5TubeOverlap (s*δ) r j i) (fun m => L m i j) := by
  have radius := mul_le_of_le_one_left positive.le small
  have sub {z : P9Pt} (h : z ∈ k5Tube (s*δ) r) : z ∈ k5Tube δ r :=
    ⟨h.1.trans_le radius,h.2.1.trans_le radius,h.2.2.1.trans_le radius,h.2.2.2⟩
  have pair (i j : K5Chart) : sec5TubeOverlap (s*δ) r i j ⊆ sec5TubeOverlap δ r i j :=
    fun _ h => ⟨sub h.1,h.2.1,sub h.2.2⟩
  refine ⟨pair,?_⟩
  let t : ℂ := s
  have ht : t ≠ 0 := by
    change (s : ℂ) ≠ 0
    exact_mod_cast hs.ne'
  have nt : ‖t‖ = s := by simp [t,Real.norm_eq_abs,abs_of_pos hs]
  have expand {z : P9Pt} (hz : z ∈ k5Tube (s*δ) r) : skyNormalScale t⁻¹ z ∈ k5Tube δ r := by
    have bnd := tube_normal_scale t⁻¹ (inv_ne_zero ht) hz
    simpa [norm_inv,nt,←mul_assoc,hs.ne'] using bnd
  have undo (z : P9Pt) : skyNormalScale t (skyNormalScale t⁻¹ z) = z := by
    funext d
    by_cases h : d ∈ k5NormalIdx <;> simp [skyNormalScale_apply,h,ht]
  intro i j z hz
  obtain ⟨e,he,inside⟩ := Metric.isOpen_iff.mp (sec5TubeOverlap_open C_5_flat_charts_contact _ r j i) z hz
  refine ⟨e,he,inside,fun m => (s^3*M)*(s*B)^m,
    (summable_geometric_of_lt_one (mul_nonneg hs.le nonneg) ratio).mul_left _,?_⟩
  intro m w hw
  have keep := inside hw
  let v := skyNormalScale t⁻¹ w
  have reg : v ∈ k5Overlap j i := by
    simpa [v,k5Overlap,skyNormalScale_apply,k5NormalIdx] using keep.2.1
  have next : k5Transition j i v ∈ k5Tube δ r := by
    change k5Transition j i (skyNormalScale t⁻¹ w) ∈ _
    rw [normal_scale_transition]
    exact expand keep.2.2
  have hv : v ∈ sec5TubeOverlap δ r j i := ⟨expand keep.1,reg,next⟩
  have scaled := hom m i j t ht v hv (show skyNormalScale t v ∈ sec5TubeOverlap δ r j i from (undo w).symm ▸ pair j i keep)
  rw [show skyNormalScale t v = w from undo w] at scaled
  change ‖L m i j w‖ ≤ (s^3*M)*(s*B)^m
  rw [scaled,norm_mul,norm_pow,nt]
  calc
    s^(m+3)*‖L m i j v‖ ≤ s^(m+3)*(M*B^m) := mul_le_mul_of_nonneg_left (growth m i j v hv) (pow_nonneg hs.le _)
    _ = _ := by rw [pow_add,mul_pow]; ring

private theorem fixed_corrected_contact_atlas [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_contact_bracket_chart_naturality] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ideal_calculus] [FT13CACHyp T_5_jet_coeff_basic] [FT13CACHyp T_5_jet_coeff_truncate] [FT13CACHyp T_5_poly_pderiv_hom] [FT13CACHyp T_5_trial_ray_derivative] [FT13CACHyp T_6_jet_multivariate_comp_inner] [FT13CACHyp T_6_jet_trunc_eq_iff_congruent] [FT13CACHyp T_6_jet_trunc_lift] [FT13CACHyp T_6_jet_trunc_residue] [FT13CACHyp T_6_jet_trunc_ring_hom] [FT13CACHyp T_6_jet_trunc_truncate] [FT13CACHyp T_c_1_fixed_lift] [FT13CACHyp T_c_1_local_primitive] [FT13CACHyp T_c_1_ray_moore_penrose.{0}] [FT13CACHyp T_holo_osgood] [FT13CACHyp T_holo_series_differentiable] [FT13CACHyp T_holo_series_fderiv] [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] [FT13CACHyp T_c_1_cech_read_at_overlap] [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read] [FT13CACHyp T_5_ft13_repair_gluing_v1] {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n+1)) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (R : ℝ≥0) (δ r M B : ℝ) (pos : 0 < δ) (wide : 1 < r) (nested : r ≤ R) (nonneg : 0 ≤ B)
    (good : IsFiniteContactStage C) (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n+1) (C.logCoeff i j) i j z)
    (oldGauge : ∀ i j, P.independent i j → ∀ m, m ≤ n+1 →
      C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) :
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    (∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖L m i j z‖ ≤ M*B^m) →
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      let D := addOpticalContactClass n P C H e r
      OpticalContactUpdateLawsIndependent n P C D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, P.independent i j → ∀ m, m ≤ n+1 → D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, P.independent i j → ∀ w ∈ D.overlap j i,
        HasSum (fun m => L m i j w) (D.logCoeff i j (n+1) w - C.logCoeff i j (n+1) w)) ∧
      ∀ i j z, z ∈ D.overlap i j → ∀ d,
        HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n+1) (D.point i j z d - C.point i j z d) (n+1)) := by
  intro L H growth
  let s := (B+2)⁻¹
  have denom : 0 < B+2 := by linarith
  have hs : 0 < s := inv_pos.mpr denom
  have small : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ratio : s*B < 1 := by
    change (B+2)⁻¹*B < 1
    rw [inv_mul_eq_div,div_lt_iff₀ denom,one_mul]
    linarith
  have big : (0:ℝ) < R := (zero_lt_one.trans wide).trans_le nested
  have hR : 0 < R := by exact_mod_cast big
  have deg (δ' : ℝ) (m : ℕ) (i j : K5Chart) := fixed_optical_weight_normal_degree n a p C P R hR δ' r nested m i j
  obtain ⟨incl,bounds⟩ := optical_weights_on_inner_tube δ r M B s pos nonneg hs small ratio L (deg δ) growth
  let e := s*δ
  have he : 0 < e := mul_pos hs pos
  have op := sec5TubeOverlap_open C_5_flat_charts_contact e r
  have cube (i j : K5Chart) : H i j ∈ k5CubicGauge (sec5TubeOverlap e r j i) := by
    have gen := normal_weight_series_ideal _ (op j i) 3 (fun m => L m i j)
      (fun m => fixed_optical_weight_analytic n a p C P R r e hR nested m i j) (fun m => deg e m i j) (bounds i j)
    exact fun w hw => ⟨_,op j i,hw,Subset.rfl,gen⟩
  have old (i j : K5Chart) (ind : P.independent i j) (m : ℕ) (hm : m ≤ n+1) :
      C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap e r j i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,restrict,_⟩ := C_5_ideal_calculus 5 k5NormalIdx _ (sec5TubeOverlap_open C_5_flat_charts_contact δ r j i)
    exact restrict 3 _ _ (op j i) (incl j i) (oldGauge i j ind m hm)
  obtain ⟨laws,logs,displacements⟩ := corrected_contact_from_optical_weights n a p C P pres R e r he wide nested
    good (fun i j => (incl i j).trans (within i j)) (fun i j w hw => flat i j w (incl i j hw))
    (fun i j ind w hw => points i j ind w (incl i j hw)) old bounds
  exact ⟨e,he,mul_le_of_le_one_left pos.le small,laws,cube,laws.2.2.2.2.2.2 cube,logs,displacements⟩

private theorem fixedOpticalWeight_eq_guarded [FT13CACHyp T_5_poly_pderiv_hom] {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n+1)) (P : GenerationPresentation) (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (δ r : ℝ) (nested : r ≤ R) (m : ℕ) (i j : K5Chart) {w : P9Pt}
    (hw : w ∈ sec5TubeOverlap δ r j i) :
    fixedOpticalWeight n a p C P R m i j w =
      P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w := by
  have angle {z : P9Pt} (hz : z ∈ k5Tube δ r) : (z 2, z 4) ∈ p1p1ChartDomain (R : ℝ) :=
    ⟨⟨hz.2.2.2.1.trans_le nested, False.elim⟩, ⟨hz.2.2.2.2.trans_le nested, False.elim⟩⟩
  have valid : w ∈ appendixCAngularLiftOverlap R i j := ⟨hw.2.1, angle hw.1, angle hw.2.2⟩
  rw [hLift]
  simp only [fixedOpticalWeight, appendixCGuardedC1Presentation, appendixCFischerMoorePenrosePresentation,
    appendixCSetConstructedLift, appendixCGuardedReadFixedLift, appendixCComputedClassPrimitives,
    valid, ↓reduceIte]

private theorem fixed_corrected_contact_atlas_guarded [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_contact_bracket_chart_naturality] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ideal_calculus] [FT13CACHyp T_5_jet_coeff_basic] [FT13CACHyp T_5_jet_coeff_truncate] [FT13CACHyp T_5_poly_pderiv_hom] [FT13CACHyp T_5_trial_ray_derivative] [FT13CACHyp T_6_jet_multivariate_comp_inner] [FT13CACHyp T_6_jet_trunc_eq_iff_congruent] [FT13CACHyp T_6_jet_trunc_lift] [FT13CACHyp T_6_jet_trunc_residue] [FT13CACHyp T_6_jet_trunc_ring_hom] [FT13CACHyp T_6_jet_trunc_truncate] [FT13CACHyp T_c_1_fixed_lift] [FT13CACHyp T_c_1_local_primitive] [FT13CACHyp T_c_1_ray_moore_penrose.{0}] [FT13CACHyp T_holo_osgood] [FT13CACHyp T_holo_series_differentiable] [FT13CACHyp T_holo_series_fderiv] [FT13CACHyp T_c_1_cech_guarded_read_at_overlap] [FT13CACHyp T_c_1_cech_read_at_overlap] [FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read] [FT13CACHyp T_5_ft13_repair_gluing_v1] {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n+1)) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (δ r M B : ℝ) (pos : 0 < δ) (wide : 1 < r) (nested : r ≤ R) (nonneg : 0 ≤ B)
    (good : IsFiniteContactStage C) (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n+1) (C.logCoeff i j) i j z)
    (oldAllGauge : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) :
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    (∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖L m i j z‖ ≤ M*B^m) →
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      let D := addOpticalContactClass n P C H e r
      OpticalContactUpdateLawsIndependent n P C D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, P.independent i j → ∀ w ∈ D.overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w)
          (D.logCoeff i j (n+1) w - C.logCoeff i j (n+1) w)) ∧
      ∀ i j z, z ∈ D.overlap i j → ∀ d,
        HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n+1) (D.point i j z d - C.point i j z d) (n+1)) := by
  intro L H growth
  obtain ⟨e, he, hed, laws, hH_cg, _, hsum_L, hdisp⟩ :=
    fixed_corrected_contact_atlas n a p C P pres R δ r M B pos wide nested nonneg good within flat
      points (fun i j _ m _ => oldAllGauge i j m) growth
  refine ⟨e, he, hed, laws, hH_cg, ?_, ?_, hdisp⟩
  · intro i j m
    have hop_e := sec5TubeOverlap_open C_5_flat_charts_contact e r j i
    have hop_δ := sec5TubeOverlap_open C_5_flat_charts_contact δ r j i
    have hsub : sec5TubeOverlap e r j i ⊆ sec5TubeOverlap δ r j i := fun z hz =>
      ⟨⟨hz.1.1.trans_le hed, hz.1.2.1.trans_le hed, hz.1.2.2.1.trans_le hed, hz.1.2.2.2⟩,
       hz.2.1,
       ⟨hz.2.2.1.trans_le hed, hz.2.2.2.1.trans_le hed, hz.2.2.2.2.1.trans_le hed, hz.2.2.2.2.2⟩⟩
    obtain ⟨_,_,add,_,_,_,_,_,_,congr,_,_⟩ := C_5_ideal_calculus 5 k5NormalIdx _ hop_e
    obtain ⟨_,_,_,_,_,_,_,_,_,_,restrict,_⟩ := C_5_ideal_calculus 5 k5NormalIdx _ hop_δ
    have hold : C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap e r j i) :=
      restrict 3 _ _ hop_e hsub (oldAllGauge i j m)
    by_cases hch : P.independent i j ∧ m = n + 1
    · refine congr 3 _ _ (add 3 _ _ hold (hH_cg i j)).1 ?_
      intro w _
      simp [addOpticalContactClass, sec5RepairFromCochain, hch, H, L]
    · refine congr 3 _ _ hold ?_
      intro w _
      simp [addOpticalContactClass, sec5RepairFromCochain, hch]
  · intro i j hij w hw
    exact (hsum_L i j hij w hw).congr_fun fun m =>
      (fixedOpticalWeight_eq_guarded n a p C P R hLift e r nested m i j hw).symm

@[expose] public section

theorem S_5_ft13_corrected_atlas_core_v1_v2
    (h_1 : T_5_contact_bracket_chart_naturality)
    (h_2 : T_5_flat_charts_cocycle)
    (h_3 : T_5_flat_charts_contact)
    (h_4 : T_5_ideal_calculus)
    (h_5 : T_5_jet_coeff_basic)
    (h_6 : T_5_jet_coeff_truncate)
    (h_7 : T_5_poly_pderiv_hom)
    (h_8 : T_5_trial_ray_derivative)
    (h_9 : T_6_jet_multivariate_comp_inner)
    (h_10 : T_6_jet_trunc_eq_iff_congruent)
    (h_11 : T_6_jet_trunc_lift)
    (h_12 : T_6_jet_trunc_residue)
    (h_13 : T_6_jet_trunc_ring_hom)
    (h_14 : T_6_jet_trunc_truncate)
    (h_15 : T_c_1_fixed_lift)
    (h_16 : T_c_1_local_primitive)
    (h_17 : T_c_1_ray_moore_penrose)
    (h_18 : T_holo_osgood)
    (h_19 : T_holo_series_differentiable)
    (h_20 : T_holo_series_fderiv)
    (h_21 : T_c_1_cech_guarded_read_at_overlap)
    (h_22 : T_c_1_cech_read_at_overlap)
    (h_23 : T_c_1_scalar_lift_cocycle_of_cut_read)
    (h_24 : T_5_ft13_repair_gluing_v1)
    (h_25 : T_5_1_repair_coboundary_target_germ) :
    T_5_ft13_corrected_atlas_core_v1 := by
  have : FT13CACHyp T_5_contact_bracket_chart_naturality := ⟨h_1⟩
  have : FT13CACHyp T_5_flat_charts_cocycle := ⟨h_2⟩
  have : FT13CACHyp T_5_flat_charts_contact := ⟨h_3⟩
  have : FT13CACHyp T_5_ideal_calculus := ⟨h_4⟩
  have : FT13CACHyp T_5_jet_coeff_basic := ⟨h_5⟩
  have : FT13CACHyp T_5_jet_coeff_truncate := ⟨h_6⟩
  have : FT13CACHyp T_5_poly_pderiv_hom := ⟨h_7⟩
  have : FT13CACHyp T_5_trial_ray_derivative := ⟨h_8⟩
  have : FT13CACHyp T_6_jet_multivariate_comp_inner := ⟨h_9⟩
  have : FT13CACHyp T_6_jet_trunc_eq_iff_congruent := ⟨h_10⟩
  have : FT13CACHyp T_6_jet_trunc_lift := ⟨h_11⟩
  have : FT13CACHyp T_6_jet_trunc_residue := ⟨h_12⟩
  have : FT13CACHyp T_6_jet_trunc_ring_hom := ⟨h_13⟩
  have : FT13CACHyp T_6_jet_trunc_truncate := ⟨h_14⟩
  have : FT13CACHyp T_c_1_fixed_lift := ⟨h_15⟩
  have : FT13CACHyp T_c_1_local_primitive := ⟨h_16⟩
  have : FT13CACHyp T_c_1_ray_moore_penrose.{0} := ⟨moorePenroseTypeZero h_17⟩
  have : FT13CACHyp T_holo_osgood := ⟨h_18⟩
  have : FT13CACHyp T_holo_series_differentiable := ⟨h_19⟩
  have : FT13CACHyp T_holo_series_fderiv := ⟨h_20⟩
  have : FT13CACHyp T_c_1_cech_guarded_read_at_overlap := ⟨h_21⟩
  have : FT13CACHyp T_c_1_cech_read_at_overlap := ⟨h_22⟩
  have : FT13CACHyp T_c_1_scalar_lift_cocycle_of_cut_read := ⟨h_23⟩
  have : FT13CACHyp T_5_ft13_repair_gluing_v1 := ⟨h_24⟩
  have : FT13CACHyp T_5_1_repair_coboundary_target_germ := ⟨h_25⟩
  refine ⟨fun n a p C P R _ hLift δ r nested m i j _ hw =>
      fixedOpticalWeight_eq_guarded n a p C P R hLift δ r nested m i j hw,
    fun n a p C P pres R _ hLift δ r M B pos wide nested nonneg good within flat points oldAllGauge hbd =>
      fixed_corrected_contact_atlas_guarded n a p C P pres R hLift δ r M B pos wide nested nonneg good within flat points oldAllGauge hbd⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
