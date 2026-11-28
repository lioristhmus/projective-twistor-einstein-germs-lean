module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s1_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_cubic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_first_lift_stage_v1
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Set
open scoped Topology

private class FT14StepS1Hyp (P : Prop) : Prop where
  out : P

private abbrev C_5_contact_bracket_chart_naturality [FT14StepS1Hyp T_5_contact_bracket_chart_naturality] : T_5_contact_bracket_chart_naturality := FT14StepS1Hyp.out (P := T_5_contact_bracket_chart_naturality)
private abbrev C_5_flat_charts_cocycle [FT14StepS1Hyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT14StepS1Hyp.out (P := T_5_flat_charts_cocycle)
private abbrev C_5_flat_charts_contact [FT14StepS1Hyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT14StepS1Hyp.out (P := T_5_flat_charts_contact)
private abbrev C_5_ideal_calculus [FT14StepS1Hyp T_5_ideal_calculus] : T_5_ideal_calculus := FT14StepS1Hyp.out (P := T_5_ideal_calculus)
private abbrev C_5_jet_coeff_basic [FT14StepS1Hyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT14StepS1Hyp.out (P := T_5_jet_coeff_basic)
private abbrev C_5_jet_coeff_truncate [FT14StepS1Hyp T_5_jet_coeff_truncate] : T_5_jet_coeff_truncate := FT14StepS1Hyp.out (P := T_5_jet_coeff_truncate)
private abbrev C_6_jet_multivariate_comp_inner [FT14StepS1Hyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := FT14StepS1Hyp.out (P := T_6_jet_multivariate_comp_inner)
private abbrev C_6_jet_trunc_eq_iff_congruent [FT14StepS1Hyp T_6_jet_trunc_eq_iff_congruent] : T_6_jet_trunc_eq_iff_congruent := FT14StepS1Hyp.out (P := T_6_jet_trunc_eq_iff_congruent)
private abbrev C_6_jet_trunc_lift [FT14StepS1Hyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := FT14StepS1Hyp.out (P := T_6_jet_trunc_lift)
private abbrev C_6_jet_trunc_residue [FT14StepS1Hyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := FT14StepS1Hyp.out (P := T_6_jet_trunc_residue)
private abbrev C_6_jet_trunc_ring_hom [FT14StepS1Hyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := FT14StepS1Hyp.out (P := T_6_jet_trunc_ring_hom)
private abbrev C_6_jet_trunc_truncate [FT14StepS1Hyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := FT14StepS1Hyp.out (P := T_6_jet_trunc_truncate)
private abbrev C_holo_osgood [FT14StepS1Hyp T_holo_osgood] : T_holo_osgood := FT14StepS1Hyp.out (P := T_holo_osgood)
private theorem ft13_succ_k5Transition_coords [FT14StepS1Hyp T_5_ft13_repair_op_v1] :
    ∀ {i j : K5Chart} {z : P9Pt},
    ((k5Transition i j z) 2, (k5Transition i j z) 4) = p1p1Coord i.swap j.swap (z 2, z 4) :=
  (FT14StepS1Hyp.out (P := T_5_ft13_repair_op_v1)).1
private theorem ft13_isOpen_succTripleTube [FT14StepS1Hyp T_5_ft13_repair_op_v1] :
    ∀ (δ R : ℝ) (i j k : K5Chart), IsOpen (ft13SuccTripleTube δ R i j k) :=
  (FT14StepS1Hyp.out (P := T_5_ft13_repair_op_v1)).2.1
private theorem ft13_succOverlapTube_mono [FT14StepS1Hyp T_5_ft13_repair_op_v1] :
    ∀ {δ₁ δ₂ r₁ r₂ : ℝ}, δ₁ ≤ δ₂ → 0 < r₁ → r₁ ≤ r₂ → ∀ (i j : K5Chart),
    ft13SuccOverlapTube δ₁ r₁ i j ⊆ ft13SuccOverlapTube δ₂ r₂ i j :=
  (FT14StepS1Hyp.out (P := T_5_ft13_repair_op_v1)).2.2.1
private theorem ft13_pairedTubeOverlap_subset_succOverlapTube [FT14StepS1Hyp T_5_ft13_repair_op_v1] :
    ∀ {δ r : ℝ}, 1 < r → ∀ (i j : K5Chart),
    {z : P9Pt | z ∈ k5Tube δ r ∧ z ∈ k5Overlap i j ∧ k5Transition i j z ∈ k5Tube δ r} ⊆
      ft13SuccOverlapTube δ r i j :=
  (FT14StepS1Hyp.out (P := T_5_ft13_repair_op_v1)).2.2.2.1
private theorem ft12_cubicGauge_mono [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] :
    ∀ {U V : Set P9Pt}, IsOpen V → V ⊆ U → ∀ {h : P9Pt → ℂ},
    h ∈ k5CubicGauge U → h ∈ k5CubicGauge V :=
  (FT14StepS1Hyp.out (P := T_5_ft14_fixed_presentation_v1)).2.2.1
private theorem ft12_extendRepair_of_mem [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] :
    ∀ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (r : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (hr : r ∈ W),
    ft12ExtendRepair W K r = K ⟨r, hr⟩ :=
  (FT14StepS1Hyp.out (P := T_5_ft14_fixed_presentation_v1)).2.2.2.2.1
private theorem ft12_defectOf_spec [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] :
    ∀ {N : ℕ} (U : GenerationStage (N + 1)) (V : K5Chart → K5Chart → Set P9Pt),
    (∀ i k, V i k ⊆ k5Overlap i k) →
    ∀ i j k, ∀ x ∈ V i j, x ∈ V i k →
      k5Transition i j x ∈ V j k →
      let z := k5Transition i k x
      let displacement := fun q =>
        jetCoeff (N + 1)
          (generationPointComp (N + 1) (U.point j k) (U.point i j) x q -
            U.point i k x q) (N + 1)
      ft12DefectOf U i j k z = -k5Alpha z displacement :=
  (FT14StepS1Hyp.out (P := T_5_ft14_fixed_presentation_v1)).2.2.2.2.2.2.2.2.1
private theorem ft14_mainPresentation_s1_inputs [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] :
    IsGenerationPresentation ft14MainPresentation ∧
    ∃ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
      (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
      FT13RepairOpSpec W K ∧ ft14MainPresentation.repair = ft12ExtendRepair W K :=
  (FT14StepS1Hyp.out (P := T_5_ft14_fixed_presentation_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5RepairFromCochain_log_restriction [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (r : ℕ), r ≤ n →
    (sec5RepairFromCochain n P C b).logCoeff i j r x = C.logCoeff i j r x :=
  (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.1
private theorem sec5RepairFromCochain_independent_point [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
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
  fun _ _ => (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.1
private theorem sec5TubeOverlap_open [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  fun _ => (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem sec5RepairedAtlas_of_paired_triangles [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (_ : T_5_flat_charts_cocycle)
    (N : ℕ) (D : GenerationStage N) (δ R : ℝ), 0 < δ → 1 < R →
    (∀ i j q, JetHolomorphicOn N (fun x => D.point i j x q) (sec5TubeOverlap δ R i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ q, D.point i i x q = algebraMap ℂ _ (x q)) →
    (∀ i j, ∀ x ∈ sec5TubeOverlap δ R i j,
      (fun q => residue N (D.point i j x q)) = k5Transition i j x) →
    (∀ i j k, ∀ x ∈ sec5TubeOverlap δ R i j, x ∈ sec5TubeOverlap δ R i k →
      k5Transition i j x ∈ sec5TubeOverlap δ R j k → ∀ q,
        generationPointComp N (D.point j k) (D.point i j) x q = D.point i k x q) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := sec5TubeOverlap δ R } :=
  fun _ _ => (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.1
private theorem sec5RepairFromCochain_glues [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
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
  fun _ _ _ _ _ _ => (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointInputLaw_proof [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_multivariate_comp_inner) (_ : T_6_jet_trunc_lift)
    (_ : T_6_jet_trunc_residue) (_ : T_6_jet_trunc_truncate)
    (_ : T_6_jet_trunc_ring_hom) (_ : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ), Sec5HighestPointInputLaw n :=
  fun _ _ _ _ _ _ _ _ => (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointOuterLaw_proof [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_trunc_lift) (_ : T_6_jet_trunc_residue)
    (_ : T_6_jet_trunc_ring_hom) (n : ℕ), Sec5HighestPointOuterLaw n :=
  fun _ _ _ _ _ => (FT14StepS1Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_tube_of_finiteContactStage [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] :
    ∀ {N : ℕ} {C : GenerationStage N}, IsFiniteContactStage C →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j) :=
  (FT14StepS1Hyp.out (P := T_5_ft13_zero_lift_base_v1)).1
private theorem ft13_stagePointJetBody_eq [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] :
    ∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {C : GenerationStage N}, IsFiniteContactStage C →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q) →
    ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j) →
    ∀ (i j : K5Chart) {z : P9Pt}, z ∈ sec5TubeOverlap δ R i j →
    stagePointJetBody N (C.point i j z) = k5Transition i j z :=
  (FT14StepS1Hyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.1
private theorem ft13_zeroLift_props [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] :
    ∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {previous : GenerationStage N}, IsFiniteContactStage previous →
    (∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q) →
    (∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) →
    ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) →
    let U := ft13ZeroLift P previous
    let S := sec5TubeOverlap δ R
    (∀ i j q, JetHolomorphicOn (N + 1) (fun z => U.point i j z q) (S i j)) ∧
    (∀ i j, ∀ z ∈ S i j, ∀ q, restriction N (U.point i j z q) = previous.point i j z q) ∧
    (∀ i j, ∀ z ∈ S i j, stagePointJetBody (N + 1) (U.point i j z) = k5Transition i j z) ∧
    (∀ i j, ∀ z ∈ S i j, ∀ q,
      generationPointComp (N + 1) (U.point j i) (U.point i j) z q = algebraMap ℂ _ (z q)) ∧
    (∀ i j, P.independent i j → ∀ z ∈ S i j, ∀ q,
      U.point i j z q = generationPointFromLog (N + 1) (U.logCoeff i j) i j z q) ∧
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k → ∀ q,
      generationPointComp (N + 1) (U.point j k) (U.point i j) x q - U.point i k x q =
        sec5TrialTripleDisplacement N U i j k x q • highestGenerator N) :=
  (FT14StepS1Hyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.2.2.1
private theorem ft13_zeroLift_cocycle [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] :
    ∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {previous : GenerationStage N}, IsFiniteContactStage previous →
    (∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q) →
    (∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) →
    ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) →
    ∀ (i j k l : K5Chart) {x : P9Pt},
    x ∈ sec5TubeOverlap δ R i j → x ∈ sec5TubeOverlap δ R i k →
    x ∈ sec5TubeOverlap δ R i l →
    k5Transition i j x ∈ sec5TubeOverlap δ R j k →
    k5Transition i j x ∈ sec5TubeOverlap δ R j l →
    k5Transition i k x ∈ sec5TubeOverlap δ R k l →
    let U := ft13ZeroLift P previous
    let D := sec5TrialTripleHamiltonian N U
    D j k l (k5Transition i l x) - D i k l (k5Transition i l x) +
      D i j l (k5Transition i l x) -
      k5Multiplier k l (k5Transition i k x) * D i j k (k5Transition i k x) = 0 :=
  (FT14StepS1Hyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.2.2.2
private theorem ft13_zeroLift_contact_hyp [FT14StepS1Hyp T_5_ft13_zero_lift_contact_v1] :
    FT13ZeroLiftContactSpec :=
  (FT14StepS1Hyp.out (P := T_5_ft13_zero_lift_contact_v1))
private theorem ft13_zeroLift_cubic_hyp [FT14StepS1Hyp T_5_ft13_zero_lift_cubic_v1] :
    FT13ZeroLiftCubicSpec :=
  (FT14StepS1Hyp.out (P := T_5_ft13_zero_lift_cubic_v1))
private theorem ft14_firstLiftStage_of_invariant [FT14StepS1Hyp T_5_ft14_first_lift_stage_v1] :
    T_5_ft14_first_lift_stage_v1 :=
  (FT14StepS1Hyp.out (P := T_5_ft14_first_lift_stage_v1))

private theorem ft13_stepRepair_zero [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_flat_charts_contact] [FT14StepS1Hyp T_5_ideal_calculus] [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] {k : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P)
    (hRep0 : P.repair 0 = 0)
    (a : GenerationInput k) (p : GenerationParam k)
    (R_cap : ℝ) (hR_cap : 1 < R_cap)
    (C₀ : GenerationStage 0) (hPrev : IsFiniteContactStage C₀)
    (hFirst : FT13FirstLiftStage P (a.input p) C₀) :
    ∃ (δ r : ℝ) (zeroLift trial : GenerationStage 1),
      0 < δ ∧ 1 < r ∧ r < R_cap ∧
      trial.chart = (fun _ => k5Tube δ r) ∧
      trial.overlap = sec5TubeOverlap δ r ∧
      (∀ i j w, w ∈ sec5TubeOverlap δ r i j →
        stagePointJetBody 1 (trial.point i j w) = k5Transition i j w) ∧
      (∀ i j n, trial.logCoeff i j n ∈ k5CubicGauge (trial.overlap j i)) ∧
      ∀ fields : Sec5StepOutput 0,
        let O : Sec5StepOutput 0 :=
          { fields with
            zeroLift := zeroLift
            trial := trial
            next := { fields.next with
              chart := fun _ => k5Tube δ r
              overlap := sec5TubeOverlap δ r
              trialDefect := 0 } }
        FT12StepRepair P a p C₀ O := by
  obtain ⟨C, hC_stage, hC_unrep, hC_def0, hC_cg⟩ := hFirst
  obtain ⟨δ₀, R₀, hδ₀, hR₀, hchart₀, hov₀⟩ := ft13_tube_of_finiteContactStage hPrev
  obtain ⟨δ₁, R₁, hδ₁, hR₁, hchart₁, hov₁⟩ := ft13_tube_of_finiteContactStage hC_stage
  let R_min := min (min R₀ R₁) R_cap
  have hR_min : 1 < R_min := lt_min (lt_min hR₀ hR₁) hR_cap
  let r := (1 + R_min) / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr_lt_min : r < R_min := by dsimp [r]; linarith
  have hr_lt_R₀ : r < R₀ := hr_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr_lt_R₁ : r < R₁ := hr_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt_cap : r < R_cap := hr_lt_min.trans_le (min_le_right _ _)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le1 : δ ≤ δ₁ := min_le_right _ _
  have htube0 : k5Tube δ r ⊆ k5Tube δ₀ R₀ := fun w hw =>
    ⟨hw.1.trans_le hδ_le0, hw.2.1.trans_le hδ_le0, hw.2.2.1.trans_le hδ_le0,
      hw.2.2.2.1.trans_le hr_lt_R₀.le, hw.2.2.2.2.trans_le hr_lt_R₀.le⟩
  have htube1 : k5Tube δ r ⊆ k5Tube δ₁ R₁ := fun w hw =>
    ⟨hw.1.trans_le hδ_le1, hw.2.1.trans_le hδ_le1, hw.2.2.1.trans_le hδ_le1,
      hw.2.2.2.1.trans_le hr_lt_R₁.le, hw.2.2.2.2.trans_le hr_lt_R₁.le⟩
  have hS_sub0 : ∀ i j, sec5TubeOverlap δ r i j ⊆ C₀.overlap i j := fun i j w hw =>
    hov₀ i j ⟨htube0 hw.1, hw.2.1, htube0 hw.2.2⟩
  have hS_subC : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j := fun i j w hw =>
    hov₁ i j ⟨htube1 hw.1, hw.2.1, htube1 hw.2.2⟩
  have hS_open : ∀ i j, IsOpen (sec5TubeOverlap δ r i j) := fun i j =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ r i j
  have hC_body : ∀ i j w, w ∈ sec5TubeOverlap δ r i j →
      stagePointJetBody 1 (C.point i j w) = k5Transition i j w :=
    fun i j w hw => ft13_stagePointJetBody_eq hP hC_stage
      (fun a b hab z hz q => hC_unrep.2.2.2.1 a b hab z hz q) hS_subC i j hw
  let trial : GenerationStage 1 :=
    { C with
      chart := fun _ => k5Tube δ r
      overlap := sec5TubeOverlap δ r }
  have htrial_stage : IsFiniteContactStage trial := by
    refine sec5RepairedAtlas_of_paired_triangles C_5_flat_charts_contact C_5_flat_charts_cocycle
      1 C δ r hδ hr1 ?_ ?_ ?_ ?_
    · exact fun i j q m => (hC_stage.2.2.2.2.1 i j q m).mono (hS_subC i j)
    · intro i x hx q
      exact (hC_stage.2.2.1 i).2 x (hchart₁ i (htube1 hx)) q
    · exact fun i j x hx => hC_body i j x hx
    · intro i j l x hx_ij _ hx_jl q
      exact (hC_stage.2.2.2.2.2.2 i j l x (hS_subC i j hx_ij)
        (show stagePointJetBody 1 (C.point i j x) ∈ C.overlap j l from
          (hC_body i j x hx_ij).symm ▸ hS_subC j l hx_jl)).2 q
  have htrial_cg : ∀ i j n, trial.logCoeff i j n ∈ k5CubicGauge (trial.overlap j i) := fun i j n =>
    ft12_cubicGauge_mono (hS_open j i) (hS_subC j i) (hC_cg i j n)
  have hzero_cg : ∀ i j, (0 : P9Pt → ℂ) ∈ k5CubicGauge (sec5TubeOverlap δ r j i) := by
    intro i j
    obtain ⟨_, _, hadd, _, _, _, _, _, _, hcongr, _, _⟩ :=
      C_5_ideal_calculus 5 k5NormalIdx (sec5TubeOverlap δ r j i) (hS_open j i)
    exact hcongr 3 _ _ (hadd 3 _ _ (htrial_cg i j 0) (htrial_cg i j 0)).2 fun _ _ => sub_self _
  refine ⟨δ, r, C, trial, hδ, hr1, hr_lt_cap, rfl, rfl, hC_body, htrial_cg, ?_⟩
  intro fields O
  refine ⟨⟨hS_subC, ?_, ?_, ?_, ?_, ?_⟩,
    htrial_stage, fun _ _ => Subset.rfl, ?_, ?_, ?_, ?_,
    fun _ => Subset.rfl, hS_sub0, fun i => htube0.trans (hchart₀ i), ?_⟩
  · intro i j hij z hz
    exact hC_unrep.2.1 i j hij z (hS_subC j i hz)
  · intro _
    exact ⟨fun z hz => (hC_unrep.2.2.1 rfl).1 z (hS_subC _ _ hz),
      fun z hz => (hC_unrep.2.2.1 rfl).2 z (hS_subC _ _ hz)⟩
  · intro i j hij z hz q
    exact hC_unrep.2.2.2.1 i j hij z (hS_subC i j hz) q
  · intro i j z hz q
    exact hC_unrep.2.2.2.2.1 i j z (hS_subC i j hz) q
  · intro i j l x hx_ij hx_il hx_jl
    have h := hC_unrep.2.2.2.2.2 i j l x (hS_subC i j hx_ij) (hS_subC i l hx_il) (hS_subC j l hx_jl)
    simpa only [hC_def0] using h
  · intro i j
    change P.repair 0 i j ∈ k5CubicGauge (sec5TubeOverlap δ r j i)
    rw [hRep0]
    exact hzero_cg i j
  · intro i j l z _ _ _ _ _
    change P.repair 0 j l (k5Transition i l z) +
        k5Multiplier j l (k5Transition i j z) * P.repair 0 i j (k5Transition i j z) -
      P.repair 0 i l (k5Transition i l z) = (0 : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) i j l (k5Transition i l z)
    rw [hRep0]
    simp
  · intro i j hij z hz
    refine ⟨?_, fun t ht => (hC_unrep.2.1 i j hij z (hS_subC j i hz)).2 t ht⟩
    change C.logCoeff i j 1 z = C.logCoeff i j 1 z - P.repair 0 i j z
    rw [hRep0]
    simp
  · intro i j hij z hz q
    exact hC_unrep.2.2.2.1 i j hij z (hS_subC i j hz) q
  · intro _ i j _
    exact htrial_cg i j 1

private def ft13ClosedTripleBox (δ R : ℝ) (i j k : K5Chart) : Set P9Pt :=
  {w : P9Pt | ‖w 0‖ ≤ δ ∧ ‖w 1‖ ≤ δ ∧ ‖w 3‖ ≤ δ ∧ ‖w 2‖ ≤ R ∧ ‖w 4‖ ≤ R ∧
    ((k.2 ≠ j.2 ∨ k.2 ≠ i.2) → R⁻¹ ≤ ‖w 2‖) ∧
    ((k.1 ≠ j.1 ∨ k.1 ≠ i.1) → R⁻¹ ≤ ‖w 4‖)}

private theorem ft13_tripleTube_subset_closedBox {δ R : ℝ} (i j k : K5Chart) :
    ft13SuccTripleTube δ R i j k ⊆ ft13ClosedTripleBox δ R i j k := by
  intro w hw
  refine ⟨hw.1.1.le, hw.1.2.1.le, hw.1.2.2.1.le, hw.1.2.2.2.1.le, hw.1.2.2.2.2.le, ?_, ?_⟩
  · intro h
    exact (hw.2.1.2 h).le
  · intro h
    exact (hw.2.2.2 h).le

private theorem ft13_closedTripleBox_compact {δ R : ℝ} (hδ : 0 < δ) (_ : 1 < R)
    (i j k : K5Chart) : IsCompact (ft13ClosedTripleBox δ R i j k) := by
  have hclosed : IsClosed (ft13ClosedTripleBox δ R i j k) := by
    have h0 : IsClosed {w : P9Pt | ‖w 0‖ ≤ δ} :=
      isClosed_le (continuous_apply 0).norm continuous_const
    have h1 : IsClosed {w : P9Pt | ‖w 1‖ ≤ δ} :=
      isClosed_le (continuous_apply 1).norm continuous_const
    have h3 : IsClosed {w : P9Pt | ‖w 3‖ ≤ δ} :=
      isClosed_le (continuous_apply 3).norm continuous_const
    have h2 : IsClosed {w : P9Pt | ‖w 2‖ ≤ R} :=
      isClosed_le (continuous_apply 2).norm continuous_const
    have h4 : IsClosed {w : P9Pt | ‖w 4‖ ≤ R} :=
      isClosed_le (continuous_apply 4).norm continuous_const
    have hc2 : IsClosed {w : P9Pt | (k.2 ≠ j.2 ∨ k.2 ≠ i.2) → R⁻¹ ≤ ‖w 2‖} := by
      by_cases h : k.2 ≠ j.2 ∨ k.2 ≠ i.2
      · simpa [h] using isClosed_le continuous_const (continuous_apply 2).norm
      · simp [h]
    have hc4 : IsClosed {w : P9Pt | (k.1 ≠ j.1 ∨ k.1 ≠ i.1) → R⁻¹ ≤ ‖w 4‖} := by
      by_cases h : k.1 ≠ j.1 ∨ k.1 ≠ i.1
      · simpa [h] using isClosed_le continuous_const (continuous_apply 4).norm
      · simp [h]
    exact h0.inter (h1.inter (h3.inter (h2.inter (h4.inter (hc2.inter hc4)))))
  have hmax : 0 ≤ max δ R := le_max_of_le_left hδ.le
  have hsub : ft13ClosedTripleBox δ R i j k ⊆ Metric.closedBall (0 : P9Pt) (max δ R) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hmax]
    intro d
    fin_cases d
    · exact hw.1.trans (le_max_left _ _)
    · exact hw.2.1.trans (le_max_left _ _)
    · exact hw.2.2.2.1.trans (le_max_right _ _)
    · exact hw.2.2.1.trans (le_max_left _ _)
    · exact hw.2.2.2.2.1.trans (le_max_right _ _)
  exact (isCompact_closedBall (0 : P9Pt) (max δ R)).of_isClosed_subset hclosed hsub

private theorem k5FlipKappa_box {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) {w : P9Pt}
    (h0 : ‖w 0‖ ≤ δ) (h1 : ‖w 1‖ ≤ δ) (h3 : ‖w 3‖ ≤ δ) (_ : ‖w 2‖ ≤ R) (h4 : ‖w 4‖ ≤ R)
    (hl2 : R⁻¹ ≤ ‖w 2‖) :
    ‖k5FlipKappa w 0‖ ≤ R * δ ∧ ‖k5FlipKappa w 1‖ ≤ R * δ ∧ ‖k5FlipKappa w 3‖ ≤ R * δ ∧
      ‖k5FlipKappa w 2‖ ≤ R ∧ ‖k5FlipKappa w 4‖ ≤ R ∧
      (R⁻¹ ≤ ‖w 4‖ → R⁻¹ ≤ ‖k5FlipKappa w 4‖) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hinv2 : ‖w 2‖⁻¹ ≤ R := inv_le_of_inv_le₀ hR0 hl2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => h⟩
  · change ‖w 1‖ ≤ R * δ
    exact h1.trans (le_mul_of_one_le_left hδ.le hR.le)
  · change ‖w 0‖ ≤ R * δ
    exact h0.trans (le_mul_of_one_le_left hδ.le hR.le)
  · change ‖w 3 / w 2‖ ≤ R * δ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hinv2 h3 (norm_nonneg _) hR0.le
  · change ‖(w 2)⁻¹‖ ≤ R
    rwa [norm_inv]
  · exact h4

private theorem k5FlipPi_box {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) {w : P9Pt}
    (h0 : ‖w 0‖ ≤ δ) (h1 : ‖w 1‖ ≤ δ) (h3 : ‖w 3‖ ≤ δ) (h2 : ‖w 2‖ ≤ R) (h4 : ‖w 4‖ ≤ R)
    (hl4 : R⁻¹ ≤ ‖w 4‖) :
    ‖k5FlipPi w 0‖ ≤ 3 * R * δ ∧ ‖k5FlipPi w 1‖ ≤ 3 * R * δ ∧ ‖k5FlipPi w 3‖ ≤ 3 * R * δ ∧
      ‖k5FlipPi w 2‖ ≤ R ∧ ‖k5FlipPi w 4‖ ≤ R ∧
      (R⁻¹ ≤ ‖w 2‖ → R⁻¹ ≤ ‖k5FlipPi w 2‖) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hinv4 : ‖w 4‖⁻¹ ≤ R := inv_le_of_inv_le₀ hR0 hl4
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => h⟩
  · change ‖w 0 / w 4‖ ≤ 3 * R * δ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    calc ‖w 4‖⁻¹ * ‖w 0‖ ≤ R * δ := mul_le_mul hinv4 h0 (norm_nonneg _) hR0.le
      _ ≤ 3 * R * δ := by nlinarith
  · change ‖w 1 / w 4‖ ≤ 3 * R * δ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    calc ‖w 4‖⁻¹ * ‖w 1‖ ≤ R * δ := mul_le_mul hinv4 h1 (norm_nonneg _) hR0.le
      _ ≤ 3 * R * δ := by nlinarith
  · change ‖-(w 0 + w 2 * w 1 + w 4 * w 3)‖ ≤ 3 * R * δ
    rw [norm_neg]
    have hsum : ‖w 0 + w 2 * w 1 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 2‖ * ‖w 1‖ + ‖w 4‖ * ‖w 3‖ := by
      calc ‖w 0 + w 2 * w 1 + w 4 * w 3‖
          ≤ ‖w 0 + w 2 * w 1‖ + ‖w 4 * w 3‖ := norm_add_le _ _
        _ ≤ (‖w 0‖ + ‖w 2 * w 1‖) + ‖w 4 * w 3‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖w 0‖ + ‖w 2‖ * ‖w 1‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul, norm_mul]
    have h21 : ‖w 2‖ * ‖w 1‖ ≤ R * δ := mul_le_mul h2 h1 (norm_nonneg _) hR0.le
    have h43 : ‖w 4‖ * ‖w 3‖ ≤ R * δ := mul_le_mul h4 h3 (norm_nonneg _) hR0.le
    nlinarith
  · exact h2
  · change ‖(w 4)⁻¹‖ ≤ R
    rwa [norm_inv]

private theorem k5Transition_box {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) {a b : K5Chart} {w : P9Pt}
    (h0 : ‖w 0‖ ≤ δ) (h1 : ‖w 1‖ ≤ δ) (h3 : ‖w 3‖ ≤ δ) (h2 : ‖w 2‖ ≤ R) (h4 : ‖w 4‖ ≤ R)
    (hl2 : a.2 ≠ b.2 → R⁻¹ ≤ ‖w 2‖) (hl4 : a.1 ≠ b.1 → R⁻¹ ≤ ‖w 4‖) :
    w ∈ k5Overlap a b ∧
    ‖k5Transition a b w 0‖ ≤ 3 * R ^ 2 * δ ∧ ‖k5Transition a b w 1‖ ≤ 3 * R ^ 2 * δ ∧
      ‖k5Transition a b w 3‖ ≤ 3 * R ^ 2 * δ ∧
      ‖k5Transition a b w 2‖ ≤ R ∧ ‖k5Transition a b w 4‖ ≤ R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hRR2 : R ≤ R ^ 2 := by nlinarith
  have hov : w ∈ k5Overlap a b :=
    ⟨fun hne => norm_pos_iff.mp ((inv_pos.mpr hR0).trans_le (hl4 hne)),
     fun hne => norm_pos_iff.mp ((inv_pos.mpr hR0).trans_le (hl2 hne))⟩
  refine ⟨hov, ?_⟩
  unfold k5Transition
  by_cases ha1 : a.1 = b.1 <;> by_cases ha2 : a.2 = b.2
  · simp only [ha1, ha2, ↓reduceIte]
    have hle : δ ≤ 3 * R ^ 2 * δ := by nlinarith
    exact ⟨h0.trans hle, h1.trans hle, h3.trans hle, h2, h4⟩
  · simp only [ha1, ha2, ↓reduceIte]
    obtain ⟨k0, k1, k3, k2, k4, _⟩ := k5FlipKappa_box hδ hR h0 h1 h3 h2 h4 (hl2 ha2)
    have hle : R * δ ≤ 3 * R ^ 2 * δ := by nlinarith
    exact ⟨k0.trans hle, k1.trans hle, k3.trans hle, k2, k4⟩
  · simp only [ha1, ha2, ↓reduceIte]
    obtain ⟨p0, p1, p3, p2, p4, _⟩ := k5FlipPi_box hδ hR h0 h1 h3 h2 h4 (hl4 ha1)
    have hle : 3 * R * δ ≤ 3 * R ^ 2 * δ := by nlinarith
    exact ⟨p0.trans hle, p1.trans hle, p3.trans hle, p2, p4⟩
  · simp only [ha1, ha2, ↓reduceIte]
    obtain ⟨k0, k1, k3, k2, k4, kl4⟩ := k5FlipKappa_box hδ hR h0 h1 h3 h2 h4 (hl2 ha2)
    obtain ⟨p0, p1, p3, p2, p4, _⟩ :=
      k5FlipPi_box (mul_pos hR0 hδ) hR k0 k1 k3 k2 k4 (kl4 (hl4 ha1))
    have hrew : 3 * R * (R * δ) = 3 * R ^ 2 * δ := by ring
    rw [hrew] at p0 p1 p3
    exact ⟨p0, p1, p3, p2, p4⟩

private theorem ft13_closedTripleBox_subset_targetTriple [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_ft13_repair_op_v1] {δ₀ R₀ : ℝ} (hδ₀ : 0 < δ₀) (hR₀ : 1 < R₀)
    (i j k : K5Chart) :
    let R₁ : ℝ := (1 + R₀) / 2
    let δ₁ : ℝ := δ₀ / (4 * R₁ ^ 2)
    let S₀ := sec5TubeOverlap δ₀ R₀
    ft13ClosedTripleBox δ₁ R₁ i j k ⊆ S₀ k i ∩ S₀ k j ∩ (k5Transition k i) ⁻¹' (S₀ i j) := by
  intro R₁ δ₁ S₀ w hw
  have hR₁ : 1 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < R₀ := by dsimp [R₁]; linarith
  have hR₁0 : 0 < R₁ := zero_lt_one.trans hR₁
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have h3_lt : 3 * R₁ ^ 2 * δ₁ < δ₀ := by
    dsimp [δ₁]
    have hden : (4 * R₁ ^ 2) ≠ 0 := by positivity
    have heq : 3 * R₁ ^ 2 * (δ₀ / (4 * R₁ ^ 2)) = (3 / 4) * δ₀ := by field_simp [hden]
    linarith
  have hδ₁_lt : δ₁ < δ₀ := by
    have hR₁2 : 1 ≤ R₁ ^ 2 := by nlinarith
    have : δ₁ ≤ 3 * R₁ ^ 2 * δ₁ := by nlinarith
    linarith
  obtain ⟨h0, h1, h3, h2, h4, hl2, hl4⟩ := hw
  have hw_tube : w ∈ k5Tube δ₀ R₀ :=
    ⟨h0.trans_lt hδ₁_lt, h1.trans_lt hδ₁_lt, h3.trans_lt hδ₁_lt, h2.trans_lt hR₁_lt,
      h4.trans_lt hR₁_lt⟩
  obtain ⟨hov_ki, ki0, ki1, ki3, ki2, ki4⟩ :=
    k5Transition_box hδ₁ hR₁ h0 h1 h3 h2 h4 (fun h => hl2 (Or.inr h)) (fun h => hl4 (Or.inr h))
  obtain ⟨hov_kj, kj0, kj1, kj3, kj2, kj4⟩ :=
    k5Transition_box hδ₁ hR₁ h0 h1 h3 h2 h4 (fun h => hl2 (Or.inl h)) (fun h => hl4 (Or.inl h))
  have hki_tube : k5Transition k i w ∈ k5Tube δ₀ R₀ :=
    ⟨ki0.trans_lt h3_lt, ki1.trans_lt h3_lt, ki3.trans_lt h3_lt, ki2.trans_lt hR₁_lt,
      ki4.trans_lt hR₁_lt⟩
  have hkj_tube : k5Transition k j w ∈ k5Tube δ₀ R₀ :=
    ⟨kj0.trans_lt h3_lt, kj1.trans_lt h3_lt, kj3.trans_lt h3_lt, kj2.trans_lt hR₁_lt,
      kj4.trans_lt hR₁_lt⟩
  have hki_ov_ij : k5Transition k i w ∈ k5Overlap i j := by
    have hcoords : ((k5Transition k i w) 2, (k5Transition k i w) 4) =
        p1p1Coord k.swap i.swap (w 2, w 4) := ft13_succ_k5Transition_coords
    have hpos : 0 < R₁⁻¹ := inv_pos.mpr hR₁0
    refine ⟨fun h1ne => ?_, fun h2ne => ?_⟩
    · have h4eq : (k5Transition k i w) 4 = p1FactorCoord k.1 i.1 (w 4) := by
        have h := congrArg Prod.snd hcoords
        simpa [p1p1Coord] using h
      rw [h4eq]
      have hdisj : k.1 ≠ j.1 ∨ k.1 ≠ i.1 := by
        by_cases hki1 : k.1 = i.1
        · exact Or.inl (hki1.symm ▸ h1ne)
        · exact Or.inr hki1
      have hw4_nz : w 4 ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hl4 hdisj))
      by_cases hki1 : k.1 = i.1
      · simp only [p1FactorCoord, hki1, ↓reduceIte]; exact hw4_nz
      · simp only [p1FactorCoord, hki1, ↓reduceIte]; exact inv_ne_zero hw4_nz
    · have h2eq : (k5Transition k i w) 2 = p1FactorCoord k.2 i.2 (w 2) := by
        have h := congrArg Prod.fst hcoords
        simpa [p1p1Coord] using h
      rw [h2eq]
      have hdisj : k.2 ≠ j.2 ∨ k.2 ≠ i.2 := by
        by_cases hki2 : k.2 = i.2
        · exact Or.inl (hki2.symm ▸ h2ne)
        · exact Or.inr hki2
      have hw2_nz : w 2 ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hl2 hdisj))
      by_cases hki2 : k.2 = i.2
      · simp only [p1FactorCoord, hki2, ↓reduceIte]; exact hw2_nz
      · simp only [p1FactorCoord, hki2, ↓reduceIte]; exact inv_ne_zero hw2_nz
  have hcomp : k5Transition i j (k5Transition k i w) = k5Transition k j w :=
    (C_5_flat_charts_cocycle.2.2.1 k i j w hov_ki hki_ov_ij).2.1
  exact ⟨⟨⟨hw_tube, hov_ki, hki_tube⟩, ⟨hw_tube, hov_kj, hkj_tube⟩⟩,
    ⟨hki_tube, hki_ov_ij, hcomp.symm ▸ hkj_tube⟩⟩

private theorem sec5TubeOverlap_swap_succ [FT14StepS1Hyp T_5_flat_charts_cocycle] {δ R : ℝ} {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ sec5TubeOverlap δ R i j) : k5Transition i j z ∈ sec5TubeOverlap δ R j i := by
  obtain ⟨hov, back⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
  exact ⟨hz.2.2, hov, back.symm ▸ hz.1⟩

private theorem ft13_zeroLift_defect_mem_repairSubspace [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_ft13_repair_op_v1] [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1]
    (hCubic : FT13ZeroLiftCubicSpec)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (hOp : FT13RepairOpSpec W K)
    {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ₀ R₀ : ℝ} (hδ₀ : 0 < δ₀) (hR₀ : 1 < R₀)
    (hov₀ : ∀ i j, sec5TubeOverlap δ₀ R₀ i j ⊆ previous.overlap i j) :
    let D := ft12DefectOf (ft13ZeroLift P previous)
    D ∈ W ∧
    ∃ R₁ δ₁ : ℝ, 1 < R₁ ∧ 0 < δ₁ ∧
      ∀ i j k, D i j k ∈ k5CubicGauge (ft13SuccTripleTube δ₁ R₁ i j k) := by
  intro D
  let R₁ : ℝ := (1 + R₀) / 2
  let δ₁ : ℝ := δ₀ / (4 * R₁ ^ 2)
  have hR₁ : 1 < R₁ := by dsimp [R₁]; linarith
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  let S₀ := sec5TubeOverlap δ₀ R₀
  have hbox_sub : ∀ i j k,
      ft13ClosedTripleBox δ₁ R₁ i j k ⊆ S₀ k i ∩ S₀ k j ∩ (k5Transition k i) ⁻¹' (S₀ i j) :=
    fun i j k => ft13_closedTripleBox_subset_targetTriple hδ₀ hR₀ i j k
  have htube_sub : ∀ i j k,
      ft13SuccTripleTube δ₁ R₁ i j k ⊆ S₀ k i ∩ S₀ k j ∩ (k5Transition k i) ⁻¹' (S₀ i j) :=
    fun i j k => (ft13_tripleTube_subset_closedBox i j k).trans (hbox_sub i j k)
  have hD_prop : ∀ i j k,
      D i j k ∈ k5CubicGauge (S₀ k i ∩ S₀ k j ∩ (k5Transition k i) ⁻¹' (S₀ i j)) ∧
      DifferentiableOn ℂ (D i j k) (S₀ k i ∩ S₀ k j ∩ (k5Transition k i) ⁻¹' (S₀ i j)) := fun i j k =>
    hCubic hP hPrev hInd hGauge hov₀ i j k
  have hD_diff : ∀ i j k, DifferentiableOn ℂ (D i j k) (ft13SuccTripleTube δ₁ R₁ i j k) :=
    fun i j k => (hD_prop i j k).2.mono (htube_sub i j k)
  have hD_cg : ∀ i j k, D i j k ∈ k5CubicGauge (ft13SuccTripleTube δ₁ R₁ i j k) :=
    fun i j k => ft12_cubicGauge_mono (ft13_isOpen_succTripleTube δ₁ R₁ i j k) (htube_sub i j k)
      (hD_prop i j k).1
  have hbd_each : ∀ i j k : K5Chart,
      ∃ M : ℝ, ∀ w ∈ ft13ClosedTripleBox δ₁ R₁ i j k, ‖D i j k w‖ ≤ M := fun i j k =>
    (ft13_closedTripleBox_compact hδ₁ hR₁ i j k).exists_bound_of_continuousOn
      ((hD_prop i j k).2.continuousOn.mono (hbox_sub i j k))
  let M_all : ℝ := ∑ i : K5Chart, ∑ j : K5Chart, ∑ k : K5Chart, max 0 (Classical.choose (hbd_each i j k))
  have hM_nonneg : 0 ≤ M_all :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => le_max_left 0 _
  have hD_bd : ∀ i j k, ∀ w ∈ ft13SuccTripleTube δ₁ R₁ i j k, ‖D i j k w‖ ≤ M_all := by
    intro i j k w hw
    have h1 : ‖D i j k w‖ ≤ max 0 (Classical.choose (hbd_each i j k)) :=
      (Classical.choose_spec (hbd_each i j k) w (ft13_tripleTube_subset_closedBox i j k hw)).trans
        (le_max_right 0 _)
    have h2 : max 0 (Classical.choose (hbd_each i j k)) ≤
        ∑ k' : K5Chart, max 0 (Classical.choose (hbd_each i j k')) :=
      Finset.single_le_sum (f := fun k' => max 0 (Classical.choose (hbd_each i j k')))
        (fun _ _ => le_max_left 0 _) (Finset.mem_univ k)
    have h3 : (∑ k' : K5Chart, max 0 (Classical.choose (hbd_each i j k'))) ≤
        ∑ j' : K5Chart, ∑ k' : K5Chart, max 0 (Classical.choose (hbd_each i j' k')) :=
      Finset.single_le_sum
        (f := fun j' => ∑ k' : K5Chart, max 0 (Classical.choose (hbd_each i j' k')))
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left 0 _) (Finset.mem_univ j)
    have h4 : (∑ j' : K5Chart, ∑ k' : K5Chart, max 0 (Classical.choose (hbd_each i j' k'))) ≤
        M_all :=
      Finset.single_le_sum
        (f := fun i' => ∑ j' : K5Chart, ∑ k' : K5Chart, max 0 (Classical.choose (hbd_each i' j' k')))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left 0 _)
        (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans h4))
  have hD_coc : ft13SuccIsK5CocycleOn δ₁ R₁ D := by
    intro i j k l z _ _ hz_il t1 t2 t3 _
    let y := k5Transition i l z
    have hW1 := htube_sub j k l t1
    have hW2 := htube_sub i k l t2
    have hW3 := htube_sub i j l t3
    have hback_il : k5Transition l i y = z := (C_5_flat_charts_cocycle.2.1 i l z hz_il).2
    have hz_Sij : z ∈ S₀ i j := by
      have h : k5Transition l i y ∈ S₀ i j := hW3.2
      rwa [hback_il] at h
    have hz_Sik : z ∈ S₀ i k := by
      have h : k5Transition l i y ∈ S₀ i k := hW2.2
      rwa [hback_il] at h
    have hz_Sil : z ∈ S₀ i l := by
      have h := sec5TubeOverlap_swap_succ hW3.1.1
      rwa [hback_il] at h
    have hlj : k5Transition l j y = k5Transition i j z :=
      (C_5_flat_charts_cocycle.2.2.1 i l j z hz_il hW1.1.1.2.1).2.1
    have hlk : k5Transition l k y = k5Transition i k z :=
      (C_5_flat_charts_cocycle.2.2.1 i l k z hz_il hW2.1.2.2.1).2.1
    have hy_Sjk : k5Transition i j z ∈ S₀ j k := by
      have h : k5Transition l j y ∈ S₀ j k := hW1.2
      rwa [hlj] at h
    have hy_Sjl : k5Transition i j z ∈ S₀ j l := by
      have h := sec5TubeOverlap_swap_succ hW1.1.1
      rwa [hlj] at h
    have hw_Skl : k5Transition i k z ∈ S₀ k l := by
      have h := sec5TubeOverlap_swap_succ hW2.1.2
      rwa [hlk] at h
    exact ft13_zeroLift_cocycle hP hPrev hInd hGauge hov₀ i j k l
      hz_Sij hz_Sik hz_Sil hy_Sjk hy_Sjl hw_Skl
  exact ⟨hOp.1 D ⟨R₁, δ₁, M_all, hR₁, hδ₁, hM_nonneg, hD_diff, hD_bd, hD_coc⟩, R₁, δ₁, hR₁, hδ₁, hD_cg⟩

private theorem ft13_stepRepair_succ [FT14StepS1Hyp T_5_contact_bracket_chart_naturality] [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_flat_charts_contact] [FT14StepS1Hyp T_5_ideal_calculus] [FT14StepS1Hyp T_5_jet_coeff_basic] [FT14StepS1Hyp T_5_jet_coeff_truncate] [FT14StepS1Hyp T_6_jet_multivariate_comp_inner] [FT14StepS1Hyp T_6_jet_trunc_eq_iff_congruent] [FT14StepS1Hyp T_6_jet_trunc_lift] [FT14StepS1Hyp T_6_jet_trunc_residue] [FT14StepS1Hyp T_6_jet_trunc_ring_hom] [FT14StepS1Hyp T_6_jet_trunc_truncate] [FT14StepS1Hyp T_holo_osgood] [FT14StepS1Hyp T_5_ft13_repair_op_v1] [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1]
    (hCubic : FT13ZeroLiftCubicSpec)
    (hContact : FT13ZeroLiftContactSpec)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (hOp : FT13RepairOpSpec W K)
    {k : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P)
    (hRepair : P.repair = ft12ExtendRepair W K)
    (a : GenerationInput k) (p : GenerationParam k) {N : ℕ} (hN : N ≠ 0)
    (R_cap : ℝ) (hR_cap : 1 < R_cap)
    (previous : GenerationStage N) (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) :
    ∃ (δ r : ℝ) (zeroLift trial : GenerationStage (N + 1)),
      0 < δ ∧ 1 < r ∧ r < R_cap ∧
      trial.chart = (fun _ => k5Tube δ r) ∧
      trial.overlap = sec5TubeOverlap δ r ∧
      (∀ i j w, w ∈ sec5TubeOverlap δ r i j →
        stagePointJetBody (N + 1) (trial.point i j w) = k5Transition i j w) ∧
      (∀ i j n, trial.logCoeff i j n ∈ k5CubicGauge (trial.overlap j i)) ∧
      ∀ fields : Sec5StepOutput N,
        let O : Sec5StepOutput N :=
          { fields with
            zeroLift := zeroLift
            trial := trial
            next := { fields.next with
              chart := fun _ => k5Tube δ r
              overlap := sec5TubeOverlap δ r
              trialDefect := ft12DefectOf zeroLift } }
        FT12StepRepair P a p previous O := by
  obtain ⟨δ₀, R₀, hδ₀, hR₀, hchart₀, hov₀⟩ := ft13_tube_of_finiteContactStage hPrev
  let U := ft13ZeroLift P previous
  let D := ft12DefectOf U
  obtain ⟨hDW, hcubic⟩ :=
    ft13_zeroLift_defect_mem_repairSubspace hCubic W K hOp hP hPrev hInd hGauge hδ₀ hR₀ hov₀
  have hcap : 1 < min R₀ R_cap := lt_min hR₀ hR_cap
  obtain ⟨r, δ₂, hr1, hr_cap, hδ₂, _, _, hb_ana, hb_cg, hb_coc⟩ :=
    hOp.2 ⟨D, hDW⟩ hcap hcubic
  have hr_lt_R₀ : r < R₀ := hr_cap.trans_le (min_le_left _ _)
  have hr_lt_Rcap : r < R_cap := hr_cap.trans_le (min_le_right _ _)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let δ := min δ₀ δ₂
  have hδ : 0 < δ := lt_min hδ₀ hδ₂
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le2 : δ ≤ δ₂ := min_le_right _ _
  let b := K ⟨D, hDW⟩
  have hRepD : P.repair D = b := by
    rw [hRepair]
    exact ft12_extendRepair_of_mem W K D hDW
  let trial : GenerationStage (N + 1) :=
    { sec5RepairFromCochain N P U b with
      chart := fun _ => k5Tube δ r
      overlap := sec5TubeOverlap δ r }
  have htube_sub0 : k5Tube δ r ⊆ k5Tube δ₀ R₀ := fun w hw =>
    ⟨hw.1.trans_le hδ_le0, hw.2.1.trans_le hδ_le0, hw.2.2.1.trans_le hδ_le0,
      hw.2.2.2.1.trans_le hr_lt_R₀.le, hw.2.2.2.2.trans_le hr_lt_R₀.le⟩
  have hS_sub0 : ∀ i j, sec5TubeOverlap δ r i j ⊆ sec5TubeOverlap δ₀ R₀ i j := fun i j w hw =>
    ⟨htube_sub0 hw.1, hw.2.1, htube_sub0 hw.2.2⟩
  have hS_sub_prev : ∀ i j, sec5TubeOverlap δ r i j ⊆ previous.overlap i j :=
    fun i j => (hS_sub0 i j).trans (hov₀ i j)
  have hS_sub_ov2 : ∀ i j, sec5TubeOverlap δ r i j ⊆ ft13SuccOverlapTube δ₂ r i j := fun i j =>
    (ft13_pairedTubeOverlap_subset_succOverlapTube hr1 i j).trans
      (ft13_succOverlapTube_mono hδ_le2 hr0 le_rfl i j)
  have hS_open : ∀ i j, IsOpen (sec5TubeOverlap δ r i j) := fun i j =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ r i j
  obtain ⟨hU_hol, _, hU_body, hU_inv, hU_ind, hU_triple⟩ :=
    ft13_zeroLift_props hP hPrev hInd hGauge hov₀
  have htrial_stage : IsFiniteContactStage trial := by
    refine sec5RepairFromCochain_glues C_5_jet_coeff_basic C_holo_osgood C_6_jet_trunc_lift
      C_5_flat_charts_cocycle C_5_flat_charts_contact C_5_contact_bracket_chart_naturality N
      (sec5HighestPointInputLaw_proof C_holo_osgood C_5_jet_coeff_basic
        C_6_jet_multivariate_comp_inner C_6_jet_trunc_lift C_6_jet_trunc_residue
        C_6_jet_trunc_truncate C_6_jet_trunc_ring_hom C_6_jet_trunc_eq_iff_congruent N)
      (sec5HighestPointOuterLaw_proof C_holo_osgood C_5_jet_coeff_basic C_6_jet_trunc_lift
        C_6_jet_trunc_residue C_6_jet_trunc_ring_hom N)
      P U b δ r hδ hr1 ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun i j d m => (hU_hol i j d m).mono (hS_sub0 i j)
    · intro i x _ d
      simp [U, ft13ZeroLift]
    · exact fun i j x hx => hU_body i j x (hS_sub0 i j hx)
    · exact fun i j x hx => hb_ana i j _ (hS_sub_ov2 j i (sec5TubeOverlap_swap_succ hx))
    · intro i j k x hx_ij hx_ik hx_jk _ _
      exact hb_coc i j k x (hS_sub_ov2 i j hx_ij) (hS_sub_ov2 i k hx_ik) (hS_sub_ov2 j k hx_jk)
    · intro i j k x hx_ij hx_ik hx_jk _ _
      exact ⟨hU_triple i j k x (hS_sub0 i j hx_ij) (hS_sub0 i k hx_ik) (hS_sub0 j k hx_jk),
        hContact hP hPrev hInd hGauge hov₀ i j k
          (hS_sub0 i j hx_ij) (hS_sub0 i k hx_ik) (hS_sub0 j k hx_jk)⟩
  have htrial_ind : ∀ i j, P.independent i j → ∀ z ∈ trial.overlap i j, ∀ q,
      trial.point i j z q = generationPointFromLog (N + 1) (trial.logCoeff i j) i j z q := by
    intro i j hij z hz q
    have hlog0 : U.logCoeff i j (N + 1) = fun _ => 0 := by
      funext w; simp [U, ft13ZeroLift, ft13ZeroLog]
    have hpt := sec5RepairFromCochain_independent_point C_5_jet_coeff_basic C_5_jet_coeff_truncate
      N P U b i j hij z (hS_open j i) (sec5TubeOverlap_swap_succ hz)
      (by rw [hlog0]; exact differentiableAt_const 0)
      (hb_ana i j _ (hS_sub_ov2 j i (sec5TubeOverlap_swap_succ hz))).differentiableAt
      (funext fun d => hU_ind i j hij z (hS_sub0 i j hz) d)
    exact congrFun hpt q
  have htrial_body : ∀ i j w, w ∈ sec5TubeOverlap δ r i j →
      stagePointJetBody (N + 1) (trial.point i j w) = k5Transition i j w := by
    intro i j w hw
    funext d
    change residue (N + 1) (U.point i j w d +
      p81ContactVector (b i j) (k5Transition i j w) d • highestGenerator N) = k5Transition i j w d
    rw [map_add, Algebra.smul_def, map_mul, highestGenerator, map_pow, residue_parameter,
      zero_pow (Nat.succ_ne_zero N), mul_zero, add_zero]
    exact congrFun (hU_body i j w (hS_sub0 i j hw)) d
  have hb_cg_S : ∀ i j, b i j ∈ k5CubicGauge (sec5TubeOverlap δ r j i) := fun i j =>
    ft12_cubicGauge_mono (hS_open j i) (hS_sub_ov2 j i) (hb_cg i j)
  have htrial_cg : ∀ i j n, trial.logCoeff i j n ∈ k5CubicGauge (trial.overlap j i) := by
    intro i j n
    obtain ⟨_, _, hadd, _, _, _, _, _, _, hcongr, _, _⟩ :=
      C_5_ideal_calculus 5 k5NormalIdx (sec5TubeOverlap δ r j i) (hS_open j i)
    have hzero_cg : (0 : P9Pt → ℂ) ∈ k5CubicGauge (sec5TubeOverlap δ r j i) :=
      hcongr 3 _ _ (hadd 3 _ _ (hb_cg_S i j) (hb_cg_S i j)).2 fun _ _ => sub_self _
    by_cases hn : n ≤ N
    · have hprev_S : previous.logCoeff i j n ∈ k5CubicGauge (sec5TubeOverlap δ r j i) :=
        ft12_cubicGauge_mono (hS_open j i) (hS_sub_prev j i) (hGauge i j n)
      refine hcongr 3 _ _ hprev_S fun w _ => ?_
      exact (sec5RepairFromCochain_log_restriction N P U b i j w n hn).trans (by
        simp [U, ft13ZeroLift, ft13ZeroLog, hn]) |>.symm
    · by_cases htop : P.independent i j ∧ n = N + 1
      · refine hcongr 3 _ _ (hadd 3 _ _ hzero_cg (hb_cg_S i j)).2 fun w _ => ?_
        simp [trial, sec5RepairFromCochain, htop, U, ft13ZeroLift, ft13ZeroLog]
      · refine hcongr 3 _ _ hzero_cg fun w _ => ?_
        simp [trial, sec5RepairFromCochain, htop, U, ft13ZeroLift, ft13ZeroLog, hn]
  refine ⟨δ, r, U, trial, hδ, hr1, hr_lt_Rcap, rfl, rfl, htrial_body, htrial_cg, ?_⟩
  intro fields O
  refine ⟨⟨hS_sub_prev, ?_, fun h => absurd h hN, ?_, ?_, ?_⟩,
    htrial_stage, fun _ _ => Subset.rfl, ?_, ?_, ?_, htrial_ind,
    fun _ => Subset.rfl, hS_sub_prev, fun i => htube_sub0.trans (hchart₀ i),
    fun h => absurd h hN⟩
  · intro i j _ z _
    refine ⟨fun _ => by simp [O, U, ft13ZeroLift, ft13ZeroLog],
      fun n hn => by simp [O, U, ft13ZeroLift, ft13ZeroLog, hn]⟩
  · intro i j hij z hz q
    exact hU_ind i j hij z (hS_sub0 i j hz) q
  · intro i j z hz q
    exact hU_inv i j z (hS_sub0 i j hz) q
  · intro i j l x hx_ij hx_il hx_jl
    exact ft12_defectOf_spec U (sec5TubeOverlap δ r) (fun _ _ _ h => h.2.1) i j l x hx_ij hx_il hx_jl
  · intro i j
    change P.repair D i j ∈ k5CubicGauge (sec5TubeOverlap δ r j i)
    rw [hRepD]
    exact hb_cg_S i j
  · intro i j l z hz_ij hz_il _ _ hz_jl
    change P.repair D j l (k5Transition i l z) +
        k5Multiplier j l (k5Transition i j z) * P.repair D i j (k5Transition i j z) -
      P.repair D i l (k5Transition i l z) = D i j l (k5Transition i l z)
    rw [hRepD]
    exact hb_coc i j l z (hS_sub_ov2 i j hz_ij) (hS_sub_ov2 i l hz_il) (hS_sub_ov2 j l hz_jl)
  · intro i j hij z _
    refine ⟨?_, fun t ht => ?_⟩
    · dsimp only [O, trial, sec5RepairFromCochain]
      simp only [hij, and_self, ↓reduceIte]
      change U.logCoeff i j (N + 1) z - b i j z = U.logCoeff i j (N + 1) z - P.repair D i j z
      rw [hRepD]
    · exact (sec5RepairFromCochain_log_restriction N P U b i j z t ht).trans (by
        simp [U, ft13ZeroLift, ft13ZeroLog, ht])

private theorem ft14_stepS1Supply_of_repair [FT14StepS1Hyp T_5_contact_bracket_chart_naturality] [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_flat_charts_contact] [FT14StepS1Hyp T_5_ideal_calculus] [FT14StepS1Hyp T_5_jet_coeff_basic] [FT14StepS1Hyp T_5_jet_coeff_truncate] [FT14StepS1Hyp T_6_jet_multivariate_comp_inner] [FT14StepS1Hyp T_6_jet_trunc_eq_iff_congruent] [FT14StepS1Hyp T_6_jet_trunc_lift] [FT14StepS1Hyp T_6_jet_trunc_residue] [FT14StepS1Hyp T_6_jet_trunc_ring_hom] [FT14StepS1Hyp T_6_jet_trunc_truncate] [FT14StepS1Hyp T_holo_osgood] [FT14StepS1Hyp T_5_ft13_repair_op_v1] [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1]
    (hCubic : FT13ZeroLiftCubicSpec)
    (hContact : FT13ZeroLiftContactSpec)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (hOp : FT13RepairOpSpec W K)
    {k : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P)
    (hRepair : P.repair = ft12ExtendRepair W K)
    (R_guard : ℝ) (hR_guard : 1 < R_guard)
    (a : GenerationInput k)
    (hFirst : ∀ p ∈ a.base, ∀ (C₀ : GenerationStage 0) (R₀ : SourceStageReadout),
      IsFT14MoserStageInvariant P a p C₀ R₀ → FT13FirstLiftStage P (a.input p) C₀) :
    FT14StepS1Supply P R_guard a := by
  intro p hp N C R hInv
  cases N with
  | zero =>
    have hRep0 : P.repair 0 = 0 := by
      rw [hRepair]
      exact map_zero (ft12ExtendRepair W K)
    obtain ⟨δ, r, zeroLift, trial, hδ, hr1, hrG, hch, hov, _, hcg, hRep⟩ :=
      ft13_stepRepair_zero hP hRep0 a p R_guard hR_guard C hInv.1.2.1 (hFirst p hp C R hInv)
    refine ⟨δ, r, zeroLift, trial, 0, hδ, hr1, hrG, hch, hov, hcg, fun _ => rfl, ?_⟩
    let O0 : Sec5StepOutput 0 :=
      ⟨{ trial with trialDefect := 0 }, sec5JunkReadout, zeroLift, trial,
        sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩
    have hO := hRep O0
    dsimp only at hO
    have hnext_eq :
        ({ O0.next with
            chart := fun _ => k5Tube δ r
            overlap := sec5TubeOverlap δ r
            trialDefect := 0 } : GenerationStage 1) = O0.next := by
      dsimp only [O0]
      rw [← hch, ← hov]
    have hO_eq :
        ({ O0 with
            zeroLift := zeroLift
            trial := trial
            next := { O0.next with
              chart := fun _ => k5Tube δ r
              overlap := sec5TubeOverlap δ r
              trialDefect := 0 } } : Sec5StepOutput 0) = O0 := by
      rw [hnext_eq]
    rw [hO_eq] at hO
    exact hO
  | succ n =>
    obtain ⟨δ, r, zeroLift, trial, hδ, hr1, hrG, hch, hov, _, hcg, hRep⟩ :=
      ft13_stepRepair_succ hCubic hContact W K hOp hP hRepair a p (Nat.succ_ne_zero n)
        R_guard hR_guard C hInv.1.2.1 hInv.1.2.2.1 hInv.1.2.2.2
    let D_trial := ft12DefectOf zeroLift
    refine ⟨δ, r, zeroLift, trial, D_trial, hδ, hr1, hrG, hch, hov, hcg,
      fun h => absurd h (Nat.succ_ne_zero n), ?_⟩
    let O0 : Sec5StepOutput (n + 1) :=
      ⟨{ trial with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial,
        sec5JunkReadout, sec5JunkStage (n + 2), sec5JunkReadout⟩
    have hO := hRep O0
    dsimp only at hO
    have hnext_eq :
        ({ O0.next with
            chart := fun _ => k5Tube δ r
            overlap := sec5TubeOverlap δ r
            trialDefect := D_trial } : GenerationStage (n + 2)) = O0.next := by
      dsimp only [O0]
      rw [← hch, ← hov]
    have hO_eq :
        ({ O0 with
            zeroLift := zeroLift
            trial := trial
            next := { O0.next with
              chart := fun _ => k5Tube δ r
              overlap := sec5TubeOverlap δ r
              trialDefect := D_trial } } : Sec5StepOutput (n + 1)) = O0 := by
      rw [hnext_eq]
    rw [hO_eq] at hO
    exact hO

private theorem ft14_stepS1Supply_unconditional [FT14StepS1Hyp T_5_contact_bracket_chart_naturality] [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_flat_charts_contact] [FT14StepS1Hyp T_5_ideal_calculus] [FT14StepS1Hyp T_5_jet_coeff_basic] [FT14StepS1Hyp T_5_jet_coeff_truncate] [FT14StepS1Hyp T_6_jet_multivariate_comp_inner] [FT14StepS1Hyp T_6_jet_trunc_eq_iff_congruent] [FT14StepS1Hyp T_6_jet_trunc_lift] [FT14StepS1Hyp T_6_jet_trunc_residue] [FT14StepS1Hyp T_6_jet_trunc_ring_hom] [FT14StepS1Hyp T_6_jet_trunc_truncate] [FT14StepS1Hyp T_holo_osgood] [FT14StepS1Hyp T_5_ft13_repair_op_v1] [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] [FT14StepS1Hyp T_5_ft14_first_lift_stage_v1]
    (hCubic : FT13ZeroLiftCubicSpec)
    (hContact : FT13ZeroLiftContactSpec)
    {k : ℕ} {P : GenerationPresentation}
    (hS1In :
      IsGenerationPresentation P ∧
      ∃ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
        (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
        FT13RepairOpSpec W K ∧ P.repair = ft12ExtendRepair W K)
    (R_guard : ℝ) (hR_guard : 1 < R_guard)
    (a : GenerationInput k) (hIn : IsGenerationInput a) :
    FT14StepS1Supply P R_guard a := by
  obtain ⟨hP, W, K, hOp, hRepair⟩ := hS1In
  exact ft14_stepS1Supply_of_repair hCubic hContact W K hOp hP hRepair R_guard hR_guard a
    (fun _ hp C₀ R₀ hInv => ft14_firstLiftStage_of_invariant hIn hp C₀ R₀ hInv)

private theorem ft14_stepS1Supply_at_three [FT14StepS1Hyp T_5_contact_bracket_chart_naturality] [FT14StepS1Hyp T_5_flat_charts_cocycle] [FT14StepS1Hyp T_5_flat_charts_contact] [FT14StepS1Hyp T_5_ideal_calculus] [FT14StepS1Hyp T_5_jet_coeff_basic] [FT14StepS1Hyp T_5_jet_coeff_truncate] [FT14StepS1Hyp T_6_jet_multivariate_comp_inner] [FT14StepS1Hyp T_6_jet_trunc_eq_iff_congruent] [FT14StepS1Hyp T_6_jet_trunc_lift] [FT14StepS1Hyp T_6_jet_trunc_residue] [FT14StepS1Hyp T_6_jet_trunc_ring_hom] [FT14StepS1Hyp T_6_jet_trunc_truncate] [FT14StepS1Hyp T_holo_osgood] [FT14StepS1Hyp T_5_ft13_repair_op_v1] [FT14StepS1Hyp T_5_ft14_fixed_presentation_v1] [FT14StepS1Hyp T_5_ft13_repair_gluing_v1] [FT14StepS1Hyp T_5_ft13_zero_lift_base_v1] [FT14StepS1Hyp T_5_ft14_first_lift_stage_v1]
    (hCubic : FT13ZeroLiftCubicSpec)
    (hContact : FT13ZeroLiftContactSpec)
    {k : ℕ} {P : GenerationPresentation}
    (hS1In :
      IsGenerationPresentation P ∧
      ∃ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
        (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
        FT13RepairOpSpec W K ∧ P.repair = ft12ExtendRepair W K)
    (a : GenerationInput k) (hIn : IsGenerationInput a) :
    FT14StepS1Supply P 3 a :=
  ft14_stepS1Supply_unconditional hCubic hContact hS1In 3 (by norm_num) a hIn

@[expose] public section

theorem S_5_ft14_step_s1_unconditional_v1_v1
    (h_1 : T_5_contact_bracket_chart_naturality)
    (h_2 : T_5_flat_charts_cocycle)
    (h_3 : T_5_flat_charts_contact)
    (h_4 : T_5_ideal_calculus)
    (h_5 : T_5_jet_coeff_basic)
    (h_6 : T_5_jet_coeff_truncate)
    (h_7 : T_6_jet_multivariate_comp_inner)
    (h_8 : T_6_jet_trunc_eq_iff_congruent)
    (h_9 : T_6_jet_trunc_lift)
    (h_10 : T_6_jet_trunc_residue)
    (h_11 : T_6_jet_trunc_ring_hom)
    (h_12 : T_6_jet_trunc_truncate)
    (h_13 : T_holo_osgood)
    (h_14 : T_5_ft13_repair_op_v1)
    (h_15 : T_5_ft14_fixed_presentation_v1)
    (h_16 : T_5_ft13_repair_gluing_v1)
    (h_17 : T_5_ft13_zero_lift_base_v1)
    (h_18 : T_5_ft13_zero_lift_contact_v1)
    (h_19 : T_5_ft13_zero_lift_cubic_v1)
    (h_20 : T_5_ft14_first_lift_stage_v1) :
    T_5_ft14_step_s1_unconditional_v1 := by
  have : FT14StepS1Hyp T_5_contact_bracket_chart_naturality := ⟨h_1⟩
  have : FT14StepS1Hyp T_5_flat_charts_cocycle := ⟨h_2⟩
  have : FT14StepS1Hyp T_5_flat_charts_contact := ⟨h_3⟩
  have : FT14StepS1Hyp T_5_ideal_calculus := ⟨h_4⟩
  have : FT14StepS1Hyp T_5_jet_coeff_basic := ⟨h_5⟩
  have : FT14StepS1Hyp T_5_jet_coeff_truncate := ⟨h_6⟩
  have : FT14StepS1Hyp T_6_jet_multivariate_comp_inner := ⟨h_7⟩
  have : FT14StepS1Hyp T_6_jet_trunc_eq_iff_congruent := ⟨h_8⟩
  have : FT14StepS1Hyp T_6_jet_trunc_lift := ⟨h_9⟩
  have : FT14StepS1Hyp T_6_jet_trunc_residue := ⟨h_10⟩
  have : FT14StepS1Hyp T_6_jet_trunc_ring_hom := ⟨h_11⟩
  have : FT14StepS1Hyp T_6_jet_trunc_truncate := ⟨h_12⟩
  have : FT14StepS1Hyp T_holo_osgood := ⟨h_13⟩
  have : FT14StepS1Hyp T_5_ft13_repair_op_v1 := ⟨h_14⟩
  have : FT14StepS1Hyp T_5_ft14_fixed_presentation_v1 := ⟨h_15⟩
  have : FT14StepS1Hyp T_5_ft13_repair_gluing_v1 := ⟨h_16⟩
  have : FT14StepS1Hyp T_5_ft13_zero_lift_base_v1 := ⟨h_17⟩
  have : FT14StepS1Hyp T_5_ft13_zero_lift_contact_v1 := ⟨h_18⟩
  have : FT14StepS1Hyp T_5_ft13_zero_lift_cubic_v1 := ⟨h_19⟩
  have : FT14StepS1Hyp T_5_ft14_first_lift_stage_v1 := ⟨h_20⟩
  refine ⟨fun hS1In R_guard hR_guard a hIn =>
      ft14_stepS1Supply_unconditional ft13_zeroLift_cubic_hyp ft13_zeroLift_contact_hyp
        hS1In R_guard hR_guard a hIn,
    fun a hIn =>
      ft14_stepS1Supply_at_three ft13_zeroLift_cubic_hyp ft13_zeroLift_contact_hyp
        ft14_mainPresentation_s1_inputs a hIn⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
