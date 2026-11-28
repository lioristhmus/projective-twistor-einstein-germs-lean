module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_cubic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_cubic_action_raises_normal_order
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_defect_cubic_of_normal_orders
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_base_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

private class FT13ZeroLiftCubicHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_1_contact_cubic_action_raises_normal_order [FT13ZeroLiftCubicHyp T_5_1_contact_cubic_action_raises_normal_order] : T_5_1_contact_cubic_action_raises_normal_order := FT13ZeroLiftCubicHyp.out (P := T_5_1_contact_cubic_action_raises_normal_order)
private abbrev C_5_1_contact_defect_cubic_of_normal_orders [FT13ZeroLiftCubicHyp T_5_1_contact_defect_cubic_of_normal_orders] : T_5_1_contact_defect_cubic_of_normal_orders := FT13ZeroLiftCubicHyp.out (P := T_5_1_contact_defect_cubic_of_normal_orders)
private abbrev C_5_flat_charts_cocycle [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13ZeroLiftCubicHyp.out
private abbrev C_5_flat_charts_contact [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT13ZeroLiftCubicHyp.out
private abbrev C_5_ideal_calculus [FT13ZeroLiftCubicHyp T_5_ideal_calculus] : T_5_ideal_calculus := FT13ZeroLiftCubicHyp.out
private abbrev C_5_jet_coeff_basic [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT13ZeroLiftCubicHyp.out
private abbrev C_5_jet_coeff_truncate [FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate] : T_5_jet_coeff_truncate := FT13ZeroLiftCubicHyp.out
private abbrev C_5_jet_lift [FT13ZeroLiftCubicHyp T_5_jet_lift] : T_5_jet_lift := FT13ZeroLiftCubicHyp.out
private abbrev C_6_amp_coeff_spatial_deriv [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_coeff_trunc_formula [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_multivariate_comp_inner [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_multivariate_comp_vec [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_vec] : T_6_jet_multivariate_comp_vec := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_trunc_eq_iff_congruent [FT13ZeroLiftCubicHyp T_6_jet_trunc_eq_iff_congruent] : T_6_jet_trunc_eq_iff_congruent := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_trunc_lift [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_trunc_residue [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_trunc_ring_hom [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := FT13ZeroLiftCubicHyp.out
private abbrev C_6_jet_trunc_truncate [FT13ZeroLiftCubicHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := FT13ZeroLiftCubicHyp.out
private abbrev C_holo_osgood [FT13ZeroLiftCubicHyp T_holo_osgood] : T_holo_osgood := FT13ZeroLiftCubicHyp.out
private theorem hamiltonianLogSlice_coeff [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N r : ℕ), r ≤ N → ∀ (c : ℕ → ℕ → ℂ),
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r =
        hamiltonianLogSlice N r c :=
  fun _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).1
private theorem sec5TubeOverlap_open [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  fun _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem jetLift_zero_is_residue [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) (a : JetAlgebra N), jetLift N a 0 = residue N a :=
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.1
private theorem finiteProjectionPolynomial_analyticAt [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X}, IsOpen U →
    (∀ j, JetHolomorphicOn N (fun x => D x j) U) → ∀ (x : X), x ∈ U → ∀ (ε : ℂ),
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε, x) :=
  fun _ _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.1
private theorem contactJetLift_constant [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N : ℕ) (c t : ℂ),
    jetLift N (algebraMap ℂ (JetAlgebra N) c) t = c :=
  fun _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.1
private theorem contactPointCurve_analytic [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) (Z : Fin 5 → JetAlgebra N),
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0 :=
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem contactJetTrunc_congr [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) {f g : ℂ → ℂ}, f =ᶠ[𝓝 0] g → jetTrunc N f = jetTrunc N g :=
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem contactJetTrunc_sub [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_6_jet_trunc_ring_hom) (N : ℕ) {f g : ℂ → ℂ},
    AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g :=
  fun _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointInputLaw_proof [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_multivariate_comp_inner) (_ : T_6_jet_trunc_lift)
    (_ : T_6_jet_trunc_residue) (_ : T_6_jet_trunc_truncate)
    (_ : T_6_jet_trunc_ring_hom) (_ : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ), Sec5HighestPointInputLaw n :=
  fun _ _ _ _ _ _ _ _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointOuterLaw_proof [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_trunc_lift) (_ : T_6_jet_trunc_residue)
    (_ : T_6_jet_trunc_ring_hom) (n : ℕ), Sec5HighestPointOuterLaw n :=
  fun _ _ _ _ _ => (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft13_generationPointComp_body [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] :
    ∀ (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M) (z : P9Pt),
    stagePointJetBody M (generationPointComp M f g z) =
      stagePointJetBody M (f (stagePointJetBody M (g z))) :=
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.1
private theorem ft13_generationPointFromLog_body [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] :
    ∀ (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt),
    stagePointJetBody M (generationPointFromLog M h i j z) = k5Transition i j z :=
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.1
private theorem ft13_generationPointComp_hol [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] :
    ∀ (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M) {U V : Set P9Pt},
    IsOpen U → IsOpen V →
    (∀ d, JetHolomorphicOn M (fun z => g z d) U) →
    (∀ d, JetHolomorphicOn M (fun w => f w d) V) →
    (∀ z ∈ U, stagePointJetBody M (g z) ∈ V) → ∀ (q : Fin 5),
    JetHolomorphicOn M (fun z => generationPointComp M f g z q) U :=
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.2.1
private theorem ft13_zeroLift_props [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] :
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
  (FT13ZeroLiftCubicHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.2.2.1

private theorem jetCoeff_eq_residue_cubic [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (a : JetAlgebra M) :
    jetCoeff M a 0 = residue M a := by
  unfold jetCoeff
  rw [← jetLift_zero_is_residue M a, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem jetCoeff_sum_cubic {ι : Type*} (M k : ℕ) (s : Finset ι) (f : ι → JetAlgebra M) :
    jetCoeff M (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff M (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem jetCoeff_sub_cubic (M : ℕ) (a b : JetAlgebra M) (k : ℕ) :
    jetCoeff M (a - b) k = jetCoeff M a k - jetCoeff M b k := by
  simp only [jetCoeff, map_sub, Polynomial.coeff_sub]

private theorem jetCoeff_neg_cubic (M : ℕ) (a : JetAlgebra M) (k : ℕ) :
    jetCoeff M (-a) k = -jetCoeff M a k := by
  simp only [jetCoeff, map_neg, Polynomial.coeff_neg]

private theorem jetCoeff_zero_cubic (M k : ℕ) : jetCoeff M 0 k = 0 := by
  simp only [jetCoeff, map_zero, Polynomial.coeff_zero]

private theorem jetLift_add_cubic (M : ℕ) (a b : JetAlgebra M) (ε : ℂ) :
    jetLift M (a + b) ε = jetLift M a ε + jetLift M b ε := by
  unfold jetLift
  rw [map_add, Polynomial.eval_add]

private theorem parameter_pow_eq_zero_of_gt_cubic (M m : ℕ) (hm : M < m) :
    parameter M ^ m = 0 := by
  have hsum : M + 1 + (m - (M + 1)) = m := by omega
  rw [← hsum, pow_add, parameter_pow_succ, zero_mul]

private theorem jet_eq_sum_coeff_cubic [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) :
    a = ∑ k ∈ Finset.range (M + 1), algebraMap ℂ (JetAlgebra M) (jetCoeff M a k) * parameter M ^ k := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [jetCoeff_sum_cubic]
  symm
  rw [Finset.sum_eq_single r]
  · rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
      (C_5_jet_coeff_basic M).2.2.2.2.1 r r hr]
    simp only [↓reduceIte, mul_one]
  · intro k hk hkr
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
      (C_5_jet_coeff_basic M).2.2.2.2.1 k r hk_le]
    simp only [Ne.symm hkr, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot

private theorem jetLift_eq_sum_cubic [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ k ∈ Finset.range (M + 1), jetCoeff M a k * ε ^ k := by
  have hdeg : (coefficientPolynomial M a).natDegree ≤ M :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) ε

private theorem jetCoeff_mul_cubic [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] (M : ℕ) (a b : JetAlgebra M) {r : ℕ} (hr : r ≤ M) :
    jetCoeff M (a * b) r = ∑ i ∈ Finset.range (r + 1), jetCoeff M a i * jetCoeff M b (r - i) := by
  conv_lhs => rw [jet_eq_sum_coeff_cubic M a, jet_eq_sum_coeff_cubic M b]
  rw [Finset.sum_mul_sum, jetCoeff_sum_cubic]
  have hinner : ∀ i ∈ Finset.range (M + 1),
      jetCoeff M (∑ j ∈ Finset.range (M + 1),
        (algebraMap ℂ (JetAlgebra M) (jetCoeff M a i) * parameter M ^ i) *
        (algebraMap ℂ (JetAlgebra M) (jetCoeff M b j) * parameter M ^ j)) r =
      if i ≤ r then jetCoeff M a i * jetCoeff M b (r - i) else 0 := by
    intro i _
    rw [jetCoeff_sum_cubic]
    have hterm : ∀ j : ℕ,
        jetCoeff M ((algebraMap ℂ (JetAlgebra M) (jetCoeff M a i) * parameter M ^ i) *
          (algebraMap ℂ (JetAlgebra M) (jetCoeff M b j) * parameter M ^ j)) r =
        if r = i + j then jetCoeff M a i * jetCoeff M b j else 0 := by
      intro j
      have hrew : (algebraMap ℂ (JetAlgebra M) (jetCoeff M a i) * parameter M ^ i) *
          (algebraMap ℂ (JetAlgebra M) (jetCoeff M b j) * parameter M ^ j) =
          (jetCoeff M a i * jetCoeff M b j) • (parameter M ^ (i + j)) := by
        rw [Algebra.smul_def, map_mul, pow_add]; ring
      rw [hrew, (C_5_jet_coeff_basic M).2.1]
      by_cases hij : i + j ≤ M
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 (i + j) r hij]
        split_ifs <;> ring
      · have hgt : M < i + j := Nat.lt_of_not_ge hij
        have hne : r ≠ i + j := by omega
        rw [parameter_pow_eq_zero_of_gt_cubic M (i + j) hgt, jetCoeff_zero_cubic, mul_zero]
        simp only [hne, ↓reduceIte]
    simp_rw [hterm]
    by_cases hir : i ≤ r
    · simp only [hir, ↓reduceIte]
      rw [Finset.sum_eq_single (r - i)]
      · have hsum : (r = i + (r - i)) = True := eq_true (by omega)
        simp only [hsum, ↓reduceIte]
      · intro j _ hj
        have hne : r ≠ i + j := by omega
        simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hir, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : r ≠ i + j := by omega
      simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner]
  have hsub : Finset.range (r + 1) ⊆ Finset.range (M + 1) :=
    Finset.range_mono (Nat.succ_le_succ hr)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hir, ↓reduceIte]
  · intro i _ hnot
    have hgt : ¬ i ≤ r := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp only [hgt, ↓reduceIte]

private theorem pow_succ_eq_zero_of_res_zero {M : ℕ} {a : JetAlgebra M}
    (ha : residue M a = 0) : a ^ (M + 1) = 0 := by
  have hmem : a ∈ parameterIdeal M := by rw [← residue_kernel M]; exact ha
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  rw [mul_pow, parameter_pow_succ, zero_mul]

private def ft13CubicJetInv (M : ℕ) (a : JetAlgebra M) : JetAlgebra M :=
  let c : ℂ := (residue M a)⁻¹
  algebraMap ℂ (JetAlgebra M) c *
    ∑ p ∈ Finset.range (M + 1), (1 - algebraMap ℂ (JetAlgebra M) c * a) ^ p

private theorem ft13CubicJetInv_mul {M : ℕ} {a : JetAlgebra M} (ha : residue M a ≠ 0) :
    ft13CubicJetInv M a * a = 1 := by
  let c : ℂ := (residue M a)⁻¹
  let d : JetAlgebra M := 1 - algebraMap ℂ (JetAlgebra M) c * a
  have hd_res : residue M d = 0 := by
    change residue M (1 - algebraMap ℂ (JetAlgebra M) (residue M a)⁻¹ * a) = 0
    rw [map_sub, map_one, map_mul, (residue M).commutes]
    simp [inv_mul_cancel₀ ha]
  have hd_nil : d ^ (M + 1) = 0 := pow_succ_eq_zero_of_res_zero hd_res
  have hgeom : (1 - d) * ∑ p ∈ Finset.range (M + 1), d ^ p = 1 - d ^ (M + 1) := by
    linear_combination -(geom_sum_mul d (M + 1))
  have h1d : 1 - d = algebraMap ℂ (JetAlgebra M) c * a := by
    change 1 - (1 - algebraMap ℂ (JetAlgebra M) c * a) = _
    ring
  calc ft13CubicJetInv M a * a
      = (algebraMap ℂ (JetAlgebra M) c * a) * ∑ p ∈ Finset.range (M + 1), d ^ p := by
        change (algebraMap ℂ (JetAlgebra M) c * ∑ p ∈ Finset.range (M + 1), d ^ p) * a = _
        ring
    _ = (1 - d) * ∑ p ∈ Finset.range (M + 1), d ^ p := by rw [h1d]
    _ = 1 - d ^ (M + 1) := hgeom
    _ = 1 := by rw [hd_nil, sub_zero]

private theorem ft13CubicJetInv_eq_trunc_inv [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {a : JetAlgebra M} (ha : residue M a ≠ 0) :
    jetTrunc M (fun ε => (jetLift M a ε)⁻¹) = ft13CubicJetInv M a := by
  have ha_ana : AnalyticAt ℂ (fun ε => jetLift M a ε) 0 := by
    unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  have ha0 : jetLift M a 0 ≠ 0 := by rwa [jetLift_zero_is_residue M a]
  have hinv_ana : AnalyticAt ℂ (fun ε => (jetLift M a ε)⁻¹) 0 := ha_ana.inv ha0
  have hnear : (fun ε => (jetLift M a ε)⁻¹ * jetLift M a ε) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    have hne : ∀ᶠ ε in 𝓝 0, jetLift M a ε ≠ 0 :=
      ha_ana.continuousAt.eventually_ne ha0
    filter_upwards [hne] with ε hε
    exact inv_mul_cancel₀ hε
  have hmul1 : jetTrunc M (fun ε => (jetLift M a ε)⁻¹) * a = 1 := by
    have hm := (C_6_jet_trunc_ring_hom M (fun ε => (jetLift M a ε)⁻¹) (fun ε => jetLift M a ε)
      hinv_ana ha_ana).2.1
    rw [C_6_jet_trunc_lift M a] at hm
    rw [← hm, contactJetTrunc_congr M hnear]
    simpa only [map_one] using
      (C_6_jet_trunc_ring_hom M (fun _ => 1) (fun _ => 1) analyticAt_const analyticAt_const).2.2 1
  calc jetTrunc M (fun ε => (jetLift M a ε)⁻¹)
      = (ft13CubicJetInv M a * a) * jetTrunc M (fun ε => (jetLift M a ε)⁻¹) := by
        rw [ft13CubicJetInv_mul ha, one_mul]
    _ = ft13CubicJetInv M a * (jetTrunc M (fun ε => (jetLift M a ε)⁻¹) * a) := by ring
    _ = ft13CubicJetInv M a := by rw [hmul1, mul_one]

private theorem residue_truncate [FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {k M : ℕ} (hk : k ≤ M) (a : JetAlgebra M) :
    residue k (truncate hk a) = residue M a := by
  rw [← jetLift_zero_is_residue k, ← jetLift_zero_is_residue M, jetLift, jetLift,
    ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  change jetCoeff k (truncate hk a) 0 = jetCoeff M a 0
  rw [C_5_jet_coeff_truncate k M hk a 0]
  simp

private theorem ft13_generationPointComp_truncate [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_truncate] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {k M : ℕ} (hk : k ≤ M)
    (f g : P9Pt → Fin 5 → JetAlgebra M) {V : Set P9Pt} (hV : IsOpen V)
    (hf : ∀ d, JetHolomorphicOn M (fun w => f w d) V)
    {z : P9Pt} (hzV : stagePointJetBody M (g z) ∈ V) (q : Fin 5) :
    truncate hk (generationPointComp M f g z q) =
      generationPointComp k (fun w d => truncate hk (f w d))
        (fun w d => truncate hk (g w d)) z q := by
  let f' : P9Pt → Fin 5 → JetAlgebra k := fun w d => truncate hk (f w d)
  let g' : P9Pt → Fin 5 → JetAlgebra k := fun w d => truncate hk (g w d)
  have hf'_hol : ∀ d, JetHolomorphicOn k (fun w => f' w d) V := by
    intro d r
    have hrew : (fun w => jetCoeff k (f' w d) r) =
        fun w => if r ≤ k then jetCoeff M (f w d) r else 0 :=
      funext fun w => C_5_jet_coeff_truncate k M hk (f w d) r
    rw [hrew]
    by_cases hr : r ≤ k
    · simp only [hr, ↓reduceIte]; exact hf d r
    · simp only [hr, ↓reduceIte]; exact differentiableOn_const 0
  let X : ℂ → P9Pt := fun ε s => jetLift M (g z s) ε
  let X' : ℂ → P9Pt := fun ε s => jetLift k (g' z s) ε
  let F : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M f
  let F' : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial k f'
  have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M (g z)
  have hX'_ana : AnalyticAt ℂ X' 0 := contactPointCurve_analytic k (g' z)
  have hX0 : X 0 = stagePointJetBody M (g z) := funext fun s => jetLift_zero_is_residue M (g z s)
  have hF_ana : AnalyticAt ℂ F (0, X 0) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M f hV hf
      (X 0) (hX0.symm ▸ hzV) 0
  have hF'_ana : AnalyticAt ℂ F' (0, X 0) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic k f' hV hf'_hol
      (X 0) (hX0.symm ▸ hzV) 0
  have htrunc_lift : ∀ a : JetAlgebra M,
      jetTrunc k (jetLift M a) = jetTrunc k (jetLift k (truncate hk a)) := fun a => by
    rw [← C_6_jet_trunc_truncate k M hk (jetLift M a),
      C_6_jet_trunc_lift M a, C_6_jet_trunc_lift k (truncate hk a)]
  have hF_eq : ∀ᶠ x in 𝓝 (X 0),
      jetTruncVec k (fun ε => F (ε, x)) = jetTruncVec k (fun ε => F' (ε, x)) :=
    Filter.Eventually.of_forall fun x => funext fun d => htrunc_lift (f x d)
  have hX_eq : jetTruncVec k X = jetTruncVec k X' :=
    funext fun s => htrunc_lift (g z s)
  have hvec := congrFun (C_6_jet_multivariate_comp_vec (Fin 5) (Fin 5) k F F' X X'
    hX_ana hX'_ana hF_ana hF'_ana hF_eq hX_eq) q
  change truncate hk (jetTrunc M (fun ε => F (ε, X ε) q)) = jetTrunc k (fun ε => F' (ε, X' ε) q)
  rw [C_6_jet_trunc_truncate k M hk]
  exact hvec

private theorem k5Ideal_zero_iff [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) (f : P9Pt → ℂ) :
    f ∈ k5Ideal U 0 ↔ AnalyticOnNhd ℂ f U :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).1 f

private theorem k5Ideal_mono_deg [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {m n : ℕ} (hmn : m ≤ n)
    {f : P9Pt → ℂ} (hf : f ∈ k5Ideal U n) : f ∈ k5Ideal U m := by
  induction hmn with
  | refl => exact hf
  | step _ ih => exact ih ((C_5_ideal_calculus 5 k5NormalIdx U hU).2.1 _ f hf)

private theorem k5Ideal_add [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {n : ℕ} {f g : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U n) (hg : g ∈ k5Ideal U n) :
    (fun x => f x + g x) ∈ k5Ideal U n :=
  ((C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.1 n f g hf hg).1

private theorem k5Ideal_sub [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {n : ℕ} {f g : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U n) (hg : g ∈ k5Ideal U n) :
    (fun x => f x - g x) ∈ k5Ideal U n :=
  ((C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.1 n f g hf hg).2

private theorem k5Ideal_mul [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {m n : ℕ} {f g : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U m) (hg : g ∈ k5Ideal U n) :
    (fun x => f x * g x) ∈ k5Ideal U (m + n) :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.1 m n f g hf hg

private theorem k5Ideal_coord_one [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {q : Fin 5} (hq : q ∈ k5NormalIdx) :
    (fun x : P9Pt => x q) ∈ k5Ideal U 1 :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.2.1 q hq

private theorem k5Ideal_congr [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {n : ℕ} {f g : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U n) (heq : ∀ x ∈ U, f x = g x) : g ∈ k5Ideal U n :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.1 n f g hf heq

private theorem k5Ideal_mono_set [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {n : ℕ} {f : P9Pt → ℂ} (hf : f ∈ k5Ideal U n) : f ∈ k5Ideal V n :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 n f V hV hVU hf

private theorem k5Ideal_local [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {n : ℕ} {f : P9Pt → ℂ}
    (hloc : ∀ x ∈ U, ∃ W : Set P9Pt, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ f ∈ k5Ideal W n) :
    f ∈ k5Ideal U n :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.2 n f hloc

private theorem k5Ideal_const_zero [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) (c : ℂ) :
    (fun _ : P9Pt => c) ∈ k5Ideal U 0 :=
  (k5Ideal_zero_iff hU _).mpr fun _ _ => analyticAt_const

private theorem k5Ideal_coord_zero [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) (q : Fin 5) :
    (fun x : P9Pt => x q) ∈ k5Ideal U 0 :=
  (k5Ideal_zero_iff hU _).mpr fun _ _ =>
    (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).analyticAt _

private theorem k5Ideal_zero_fun {U : Set P9Pt} (hU : IsOpen U) (n : ℕ) :
    (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal U n := by
  have hgen : ∀ m : ℕ, (fun _ : P9Pt => (0 : ℂ)) ∈ k5GenIdeal k5NormalIdx U m := by
    intro m
    induction m with
    | zero => exact fun _ _ => analyticAt_const
    | succ m ih =>
      refine ⟨fun _ _ => 0, fun _ _ => ih, fun x _ => by simp⟩
  intro x hx
  exact ⟨U, hU, hx, Subset.rfl, hgen n⟩

private theorem k5Ideal_neg [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {n : ℕ} {f : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U n) : (fun x => -f x) ∈ k5Ideal U n :=
  k5Ideal_congr hU (k5Ideal_sub hU (k5Ideal_zero_fun hU n) hf) fun x _ => zero_sub (f x)

private theorem k5Ideal_smul [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {n : ℕ} (c : ℂ) {f : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U n) : (fun x => c * f x) ∈ k5Ideal U n := by
  simpa only [zero_add] using k5Ideal_mul hU (k5Ideal_const_zero hU c) hf

private theorem k5Ideal_sum [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {ι : Type*} {U : Set P9Pt} (hU : IsOpen U) {n : ℕ}
    (s : Finset ι) {f : ι → P9Pt → ℂ} (hf : ∀ i ∈ s, f i ∈ k5Ideal U n) :
    (fun x => ∑ i ∈ s, f i x) ∈ k5Ideal U n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using k5Ideal_zero_fun hU n
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact k5Ideal_congr hU (k5Ideal_add hU h1 h2) fun x _ =>
      (Finset.sum_insert (f := fun i => f i x) ha).symm

private theorem k5GenIdeal_analyticOnNhd_open {U : Set P9Pt} (hU : IsOpen U) :
    ∀ (m : ℕ) {f : P9Pt → ℂ}, f ∈ k5GenIdeal k5NormalIdx U m → AnalyticOnNhd ℂ f U
  | 0, _, hf => hf
  | m + 1, f, hf => by
    obtain ⟨g, hg, heq⟩ := hf
    intro x hx
    have hsum : AnalyticAt ℂ (fun y => ∑ q ∈ k5NormalIdx, y q * g q y) x :=
      Finset.analyticAt_fun_sum k5NormalIdx fun q hq =>
        ((ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).analyticAt x).mul
          (k5GenIdeal_analyticOnNhd_open hU m (hg q hq) x hx)
    have hnear : (fun y => ∑ q ∈ k5NormalIdx, y q * g q y) =ᶠ[𝓝 x] f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (heq hy).symm
    exact hsum.congr hnear

private theorem k5Ideal_comp_normal [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {U V : Set P9Pt} (hU : IsOpen U) (_hV : IsOpen V)
    {φ : P9Pt → P9Pt} (hφ_ana : AnalyticOnNhd ℂ φ U) (hmaps : MapsTo φ U V)
    (hφ_norm : ∀ q ∈ k5NormalIdx, (fun x => φ x q) ∈ k5Ideal U 1)
    {m : ℕ} {g : P9Pt → ℂ} (hg : g ∈ k5Ideal V m) :
    (fun x => g (φ x)) ∈ k5Ideal U m := by
  refine k5Ideal_local hU fun x hx => ?_
  obtain ⟨W_V, hWV_open, hφx, hWV_sub, hg_gen⟩ := hg (φ x) (hmaps hx)
  let W_U : Set P9Pt := U ∩ φ ⁻¹' W_V
  have hWU_open : IsOpen W_U := hφ_ana.continuousOn.isOpen_inter_preimage hU hWV_open
  refine ⟨W_U, hWU_open, ⟨hx, hφx⟩, Set.inter_subset_left, ?_⟩
  have hgen : ∀ (n : ℕ) (f : P9Pt → ℂ), f ∈ k5GenIdeal k5NormalIdx W_V n →
      (fun y => f (φ y)) ∈ k5Ideal W_U n := by
    intro n
    induction n with
    | zero =>
      intro f hf
      refine (k5Ideal_zero_iff hWU_open _).mpr fun y hy => ?_
      exact (hf (φ y) hy.2).comp (hφ_ana y hy.1)
    | succ n ih =>
      intro f hf
      obtain ⟨c, hc, heq⟩ := hf
      have hterm : ∀ q ∈ k5NormalIdx, (fun y => φ y q * c q (φ y)) ∈ k5Ideal W_U (n + 1) := by
        intro q hq
        have h1 : (fun y => φ y q) ∈ k5Ideal W_U 1 :=
          k5Ideal_mono_set hU hWU_open Set.inter_subset_left (hφ_norm q hq)
        have h2 : (fun y => c q (φ y)) ∈ k5Ideal W_U n := ih (c q) (hc q hq)
        simpa only [Nat.add_comm 1 n] using k5Ideal_mul hWU_open h1 h2
      have hsum := k5Ideal_sum hWU_open k5NormalIdx hterm
      exact k5Ideal_congr hWU_open hsum fun y hy => (heq hy.2).symm
  exact hgen m g hg_gen

private theorem k5Transition_normal_mem_one [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_holo_osgood] (i j : K5Chart) {U : Set P9Pt} (hU : IsOpen U)
    (hov : U ⊆ k5Overlap i j) :
    AnalyticOnNhd ℂ (k5Transition i j) U ∧
    ∀ q ∈ k5NormalIdx, (fun x => k5Transition i j x q) ∈ k5Ideal U 1 := by
  have hana : AnalyticOnNhd ℂ (k5Transition i j) U := fun x hx =>
    analyticAt_pi_iff.mpr fun q =>
      C_holo_osgood P9Pt U (fun y => k5Transition i j y q) hU
        (fun y hy => (differentiableAt_pi.mp (C_5_flat_charts_contact.1 i j y (hov hy)).1 q).differentiableWithinAt)
        x hx
  refine ⟨hana, ?_⟩
  have hflipK : ∀ (W : Set P9Pt), IsOpen W → (∀ x ∈ W, x 2 ≠ 0) →
      ∀ q ∈ k5NormalIdx, (fun x => k5FlipKappa x q) ∈ k5Ideal W 1 := by
    intro W hW hne q hq
    have hinv2 : (fun x : P9Pt => (x 2)⁻¹) ∈ k5Ideal W 0 :=
      (k5Ideal_zero_iff hW _).mpr fun x hx =>
        ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).analyticAt x).inv (hne x hx)
    fin_cases q
    · exact k5Ideal_coord_one hW (by decide)
    · exact k5Ideal_coord_one hW (by decide)
    · exact absurd hq (by decide)
    · have h3 := k5Ideal_mul hW (k5Ideal_coord_one hW (q := 3) (by decide)) hinv2
      exact k5Ideal_congr hW h3 fun x _ => (div_eq_mul_inv (x 3) (x 2)).symm
    · exact absurd hq (by decide)
  have hflipP : ∀ (W : Set P9Pt), IsOpen W → (∀ x ∈ W, x 4 ≠ 0) →
      ∀ q ∈ k5NormalIdx, (fun x => k5FlipPi x q) ∈ k5Ideal W 1 := by
    intro W hW hne q hq
    have hinv4 : (fun x : P9Pt => (x 4)⁻¹) ∈ k5Ideal W 0 :=
      (k5Ideal_zero_iff hW _).mpr fun x hx =>
        ((ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ).analyticAt x).inv (hne x hx)
    fin_cases q
    · have h0 := k5Ideal_mul hW (k5Ideal_coord_one hW (q := 0) (by decide)) hinv4
      exact k5Ideal_congr hW h0 fun x _ => (div_eq_mul_inv (x 0) (x 4)).symm
    · have h1 := k5Ideal_mul hW (k5Ideal_coord_one hW (q := 1) (by decide)) hinv4
      exact k5Ideal_congr hW h1 fun x _ => (div_eq_mul_inv (x 1) (x 4)).symm
    · exact absurd hq (by decide)
    · have h0 := k5Ideal_coord_one hW (q := 0) (by decide)
      have h21 : (fun x : P9Pt => x 2 * x 1) ∈ k5Ideal W 1 := by
        simpa only [zero_add] using k5Ideal_mul hW (k5Ideal_coord_zero hW 2)
          (k5Ideal_coord_one hW (q := 1) (by decide))
      have h43 : (fun x : P9Pt => x 4 * x 3) ∈ k5Ideal W 1 := by
        simpa only [zero_add] using k5Ideal_mul hW (k5Ideal_coord_zero hW 4)
          (k5Ideal_coord_one hW (q := 3) (by decide))
      exact k5Ideal_neg hW (k5Ideal_add hW (k5Ideal_add hW h0 h21) h43)
    · exact absurd hq (by decide)
  intro q hq
  by_cases h2 : i.2 = j.2 <;> by_cases h1 : i.1 = j.1
  · have hrew : (fun x => k5Transition i j x q) = fun x => x q := by
      funext x; simp [k5Transition, h1, h2]
    rw [hrew]; exact k5Ideal_coord_one hU hq
  · have hrew : (fun x => k5Transition i j x q) = fun x => k5FlipPi x q := by
      funext x; simp [k5Transition, h1, h2]
    rw [hrew]; exact hflipP U hU (fun x hx => (hov hx).1 h1) q hq
  · have hrew : (fun x => k5Transition i j x q) = fun x => k5FlipKappa x q := by
      funext x; simp [k5Transition, h1, h2]
    rw [hrew]; exact hflipK U hU (fun x hx => (hov hx).2 h2) q hq
  · have hrew : (fun x => k5Transition i j x q) = fun x => k5FlipPi (k5FlipKappa x) q := by
      funext x; simp [k5Transition, h1, h2]
    rw [hrew]
    let V4 : Set P9Pt := {y : P9Pt | y 4 ≠ 0}
    have hV4_open : IsOpen V4 := isOpen_ne.preimage (continuous_apply 4)
    have hK_ana : AnalyticOnNhd ℂ k5FlipKappa U := by
      have hne2 : ∀ x ∈ U, x 2 ≠ 0 := fun x hx => (hov hx).2 h2
      intro x hx
      refine analyticAt_pi_iff.mpr fun d => ?_
      fin_cases d
      · exact (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ).analyticAt x
      · exact (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ).analyticAt x
      · exact ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).analyticAt x).inv (hne2 x hx)
      · exact ((ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).analyticAt x).div
          ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).analyticAt x) (hne2 x hx)
      · exact (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ).analyticAt x
    have hK_maps : MapsTo k5FlipKappa U V4 := fun x hx => (hov hx).1 h1
    exact k5Ideal_comp_normal hU hV4_open hK_ana hK_maps (hflipK U hU fun x hx => (hov hx).2 h2)
      (hflipP V4 hV4_open (fun _ hy => hy) q hq)

private theorem k5Ideal_comp_k5Transition [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_holo_osgood] {i j : K5Chart} {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V) (hov : U ⊆ k5Overlap i j)
    (hmaps : MapsTo (k5Transition i j) U V) {m : ℕ} {g : P9Pt → ℂ} (hg : g ∈ k5Ideal V m) :
    (fun x => g (k5Transition i j x)) ∈ k5Ideal U m := by
  obtain ⟨hana, hnorm⟩ := k5Transition_normal_mem_one i j hU hov
  exact k5Ideal_comp_normal hU hV hana hmaps hnorm hg

private def ft13NormalDeg (q : Fin 5) : ℕ := if q ∈ k5NormalIdx then 3 else 2

private def FT13JetMemIdeal (M : ℕ) (U : Set P9Pt) (m : ℕ) (f : P9Pt → JetAlgebra M) : Prop :=
  ∀ r ≤ M, (fun z => jetCoeff M (f z) r) ∈ k5Ideal U m

private def FT13JetDevMemIdeal (M : ℕ) (U : Set P9Pt) (m : ℕ) (f : P9Pt → JetAlgebra M) : Prop :=
  (∀ z ∈ U, residue M (f z) = 0) ∧ FT13JetMemIdeal M U m f

private theorem ft13JetMemIdeal_mono_deg [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) {f : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m₂ f) :
    FT13JetMemIdeal M U m₁ f :=
  fun r hr => k5Ideal_mono_deg hU hm (hf r hr)

private theorem ft13JetMemIdeal_mono_set [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {f : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) :
    FT13JetMemIdeal M V m f :=
  fun r hr => k5Ideal_mono_set hU hV hVU (hf r hr)

private theorem ft13JetMemIdeal_congr [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {f g : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) (heq : ∀ z ∈ U, f z = g z) :
    FT13JetMemIdeal M U m g :=
  fun r hr => k5Ideal_congr hU (hf r hr) fun z hz => congrArg (fun a => jetCoeff M a r) (heq z hz)

private theorem ft13JetMemIdeal_hol [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {f : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) :
    JetHolomorphicOn M f U := by
  intro r
  by_cases hr : r ≤ M
  · exact ((k5Ideal_zero_iff hU _).mp (k5Ideal_mono_deg hU (Nat.zero_le m) (hf r hr))).differentiableOn
  · have h0 : (fun z => jetCoeff M (f z) r) = fun _ => 0 :=
      funext fun z => (C_5_jet_coeff_basic M).2.2.1 _ r (Nat.lt_of_not_ge hr)
    rw [h0]; exact differentiableOn_const 0

private theorem ft13JetMemIdeal_zero {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) (m : ℕ) :
    FT13JetMemIdeal M U m (fun _ => 0) := fun r _ => by
  have h0 : (fun _ : P9Pt => jetCoeff M 0 r) = fun _ => 0 := funext fun _ => jetCoeff_zero_cubic M r
  rw [h0]; exact k5Ideal_zero_fun hU m

private theorem ft13JetMemIdeal_const [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) (c : JetAlgebra M) :
    FT13JetMemIdeal M U 0 (fun _ => c) := fun r _ => k5Ideal_const_zero hU (jetCoeff M c r)

private theorem ft13JetMemIdeal_algebraMap [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {g : P9Pt → ℂ} (hg : g ∈ k5Ideal U m) :
    FT13JetMemIdeal M U m (fun z => algebraMap ℂ (JetAlgebra M) (g z)) := by
  intro r _
  have hrew : (fun z => jetCoeff M (algebraMap ℂ (JetAlgebra M) (g z)) r) =
      fun z => if r = 0 then g z else 0 :=
    funext fun z => (C_5_jet_coeff_basic M).2.2.2.1 (g z) r
  rw [hrew]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]; exact hg
  · simp only [hr0, ↓reduceIte]; exact k5Ideal_zero_fun hU m

private theorem ft13JetMemIdeal_add [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {f g : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) (hg : FT13JetMemIdeal M U m g) :
    FT13JetMemIdeal M U m (fun z => f z + g z) := fun r hr => by
  have hrew : (fun z => jetCoeff M (f z + g z) r) = fun z => jetCoeff M (f z) r + jetCoeff M (g z) r :=
    funext fun z => (C_5_jet_coeff_basic M).1 (f z) (g z) r
  rw [hrew]; exact k5Ideal_add hU (hf r hr) (hg r hr)

private theorem ft13JetMemIdeal_sub [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {f g : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) (hg : FT13JetMemIdeal M U m g) :
    FT13JetMemIdeal M U m (fun z => f z - g z) := fun r hr => by
  have hrew : (fun z => jetCoeff M (f z - g z) r) = fun z => jetCoeff M (f z) r - jetCoeff M (g z) r :=
    funext fun z => jetCoeff_sub_cubic M (f z) (g z) r
  rw [hrew]; exact k5Ideal_sub hU (hf r hr) (hg r hr)

private theorem ft13JetMemIdeal_neg [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {f : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) :
    FT13JetMemIdeal M U m (fun z => -f z) := fun r hr => by
  have hrew : (fun z => jetCoeff M (-f z) r) = fun z => -jetCoeff M (f z) r :=
    funext fun z => jetCoeff_neg_cubic M (f z) r
  rw [hrew]; exact k5Ideal_neg hU (hf r hr)

private theorem ft13JetMemIdeal_sum [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {ι : Type*} {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    (s : Finset ι) {f : ι → P9Pt → JetAlgebra M} (hf : ∀ i ∈ s, FT13JetMemIdeal M U m (f i)) :
    FT13JetMemIdeal M U m (fun z => ∑ i ∈ s, f i z) := fun r hr => by
  have hrew : (fun z => jetCoeff M (∑ i ∈ s, f i z) r) = fun z => ∑ i ∈ s, jetCoeff M (f i z) r :=
    funext fun z => jetCoeff_sum_cubic M r s (fun i => f i z)
  rw [hrew]; exact k5Ideal_sum hU s fun i hi => hf i hi r hr

private theorem ft13JetMemIdeal_mul [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m n : ℕ}
    {f g : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U m f) (hg : FT13JetMemIdeal M U n g) :
    FT13JetMemIdeal M U (m + n) (fun z => f z * g z) := fun r hr => by
  have hrew : (fun z => jetCoeff M (f z * g z) r) =
      fun z => ∑ i ∈ Finset.range (r + 1), jetCoeff M (f z) i * jetCoeff M (g z) (r - i) :=
    funext fun z => jetCoeff_mul_cubic M (f z) (g z) hr
  rw [hrew]
  refine k5Ideal_sum hU (Finset.range (r + 1)) fun i hi => ?_
  have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact k5Ideal_mul hU (hf i (hi_le.trans hr)) (hg (r - i) (by omega))

private theorem ft13JetMemIdeal_pow_zero [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U)
    {f : P9Pt → JetAlgebra M} (hf : FT13JetMemIdeal M U 0 f) (p : ℕ) :
    FT13JetMemIdeal M U 0 (fun z => f z ^ p) := by
  induction p with
  | zero => simpa only [pow_zero] using ft13JetMemIdeal_const hU (1 : JetAlgebra M)
  | succ p ih => simpa only [pow_succ, zero_add] using ft13JetMemIdeal_mul hU ih hf

private theorem ft13JetDevMemIdeal_inv [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) {m : ℕ}
    {u : P9Pt → JetAlgebra M} {u₀ : P9Pt → ℂ} (hu₀_ana : AnalyticOnNhd ℂ u₀ U)
    (hu₀_ne : ∀ z ∈ U, u₀ z ≠ 0)
    (hdev : FT13JetDevMemIdeal M U m (fun z => u z - algebraMap ℂ (JetAlgebra M) (u₀ z))) :
    FT13JetDevMemIdeal M U m (fun z => ft13CubicJetInv M (u z) - algebraMap ℂ (JetAlgebra M) (u₀ z)⁻¹) := by
  have hres_u : ∀ z ∈ U, residue M (u z) = u₀ z := fun z hz => by
    have h0 := hdev.1 z hz
    rw [map_sub, (residue M).commutes] at h0
    exact sub_eq_zero.mp h0
  let c : P9Pt → ℂ := fun z => (u₀ z)⁻¹
  have hc_0 : c ∈ k5Ideal U 0 :=
    (k5Ideal_zero_iff hU _).mpr fun z hz => (hu₀_ana z hz).inv (hu₀_ne z hz)
  have hc_jet : FT13JetMemIdeal M U 0 (fun z => algebraMap ℂ (JetAlgebra M) (c z)) :=
    ft13JetMemIdeal_algebraMap hU hc_0
  let d : P9Pt → JetAlgebra M := fun z => 1 - algebraMap ℂ (JetAlgebra M) (c z) * u z
  have hd_eq : ∀ z ∈ U, d z = -(algebraMap ℂ (JetAlgebra M) (c z) * (u z - algebraMap ℂ (JetAlgebra M) (u₀ z))) := by
    intro z hz
    change 1 - algebraMap ℂ (JetAlgebra M) (u₀ z)⁻¹ * u z =
      -(algebraMap ℂ (JetAlgebra M) (u₀ z)⁻¹ * (u z - algebraMap ℂ (JetAlgebra M) (u₀ z)))
    have hc1 : algebraMap ℂ (JetAlgebra M) (u₀ z)⁻¹ * algebraMap ℂ (JetAlgebra M) (u₀ z) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (hu₀_ne z hz), map_one]
    linear_combination -hc1
  have hd_res : ∀ z ∈ U, residue M (d z) = 0 := fun z hz => by
    rw [hd_eq z hz, map_neg, map_mul, hdev.1 z hz, mul_zero, neg_zero]
  have hd_mem : FT13JetMemIdeal M U m d := by
    refine ft13JetMemIdeal_congr hU ?_ fun z hz => (hd_eq z hz).symm
    exact ft13JetMemIdeal_neg hU (by simpa only [zero_add] using ft13JetMemIdeal_mul hU hc_jet hdev.2)
  have hd_mem0 : FT13JetMemIdeal M U 0 d := ft13JetMemIdeal_mono_deg hU (Nat.zero_le m) hd_mem
  have hdiff_eq : ∀ z ∈ U,
      ft13CubicJetInv M (u z) - algebraMap ℂ (JetAlgebra M) (u₀ z)⁻¹ =
        algebraMap ℂ (JetAlgebra M) (c z) * ∑ p ∈ Finset.range M, d z * d z ^ p := by
    intro z hz
    change algebraMap ℂ (JetAlgebra M) (residue M (u z))⁻¹ *
        (∑ p ∈ Finset.range (M + 1), (1 - algebraMap ℂ (JetAlgebra M) (residue M (u z))⁻¹ * u z) ^ p) -
        algebraMap ℂ (JetAlgebra M) (u₀ z)⁻¹ = _
    rw [hres_u z hz, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', mul_add, mul_one, add_sub_cancel_right]
    rfl
  refine ⟨fun z hz => ?_, ft13JetMemIdeal_congr hU ?_ fun z hz => (hdiff_eq z hz).symm⟩
  · dsimp only
    rw [hdiff_eq z hz, map_mul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro p _
    rw [map_mul, hd_res z hz, zero_mul]
  · simpa only [zero_add] using ft13JetMemIdeal_mul hU hc_jet
      (ft13JetMemIdeal_sum hU (Finset.range M) fun p _ => by
        simpa only [add_zero] using ft13JetMemIdeal_mul hU hd_mem (ft13JetMemIdeal_pow_zero hU hd_mem0 p))

private theorem ft13_jetComp_mem_ideal [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (_hV : IsOpen V)
    {Φ : P9Pt → Fin 5 → JetAlgebra M}
    (hΦ_hol : ∀ q, JetHolomorphicOn M (fun z => Φ z q) U)
    (hΦ_maps : ∀ z ∈ U, stagePointJetBody M (Φ z) ∈ V)
    (hΦ_norm : ∀ q ∈ k5NormalIdx, FT13JetMemIdeal M U 1 (fun z => Φ z q))
    {m : ℕ} {g : P9Pt → ℂ} (hg : g ∈ k5Ideal V m) :
    FT13JetMemIdeal M U m (fun z => jetTrunc M (fun ε => g (fun s => jetLift M (Φ z s) ε))) := by
  intro r hr
  refine k5Ideal_local hU fun z₀ hz₀ => ?_
  let y₀ := stagePointJetBody M (Φ z₀)
  obtain ⟨W_V, hWV_open, hy₀_WV, hWV_sub, hg_gen⟩ := hg y₀ (hΦ_maps z₀ hz₀)
  have hbody_cont : ContinuousOn (fun z => stagePointJetBody M (Φ z)) U := by
    refine continuousOn_pi.mpr fun q => ?_
    have hrew : (fun z => stagePointJetBody M (Φ z) q) = fun z => jetCoeff M (Φ z q) 0 :=
      funext fun z => (jetCoeff_eq_residue_cubic M (Φ z q)).symm
    rw [hrew]; exact (hΦ_hol q 0).continuousOn
  let W_U : Set P9Pt := U ∩ (fun z => stagePointJetBody M (Φ z)) ⁻¹' W_V
  have hWU_open : IsOpen W_U := hbody_cont.isOpen_inter_preimage hU hWV_open
  refine ⟨W_U, hWU_open, ⟨hz₀, hy₀_WV⟩, Set.inter_subset_left, ?_⟩
  have hgen : ∀ (n : ℕ) (f : P9Pt → ℂ), f ∈ k5GenIdeal k5NormalIdx W_V n →
      FT13JetMemIdeal M W_U n (fun z => jetTrunc M (fun ε => f (fun s => jetLift M (Φ z s) ε))) := by
    intro n
    induction n with
    | zero =>
      intro f hf d hd
      refine (k5Ideal_zero_iff hWU_open _).mpr fun z hz => ?_
      let F : ℂ × P9Pt → ℂ := fun p => f (finiteProjectionPolynomial M Φ p)
      have hΦ_ana : AnalyticAt ℂ (finiteProjectionPolynomial M Φ) (0, z) :=
        finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M Φ hWU_open
          (fun q k => (hΦ_hol q k).mono Set.inter_subset_left) z hz 0
      have hΦ0 : finiteProjectionPolynomial M Φ (0, z) = stagePointJetBody M (Φ z) :=
        funext fun s => jetLift_zero_is_residue M (Φ z s)
      have hF_ana : AnalyticAt ℂ F (0, z) := (hf _ hz.2).comp_of_eq hΦ_ana hΦ0
      have hev := hF_ana.eventually_analyticAt
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨p1, hp1, p2, hp2, hprod⟩ := hev
      obtain ⟨r₀, hr₀, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hp1
      obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.eventually_nhds_iff_ball.mp hp2
      have hF_on : AnalyticOnNhd ℂ F (Metric.ball 0 r₀ ×ˢ Metric.ball z ρ) := fun p hp =>
        hprod (hball_r p.1 hp.1) (hball_ρ p.2 hp.2)
      have hcoeff_ana := (C_6_amp_coeff_spatial_deriv P9Pt (Metric.ball z ρ) r₀ F
        Metric.isOpen_ball hr₀ hF_on).1 d z (Metric.mem_ball_self hρ)
      have hrew : (fun w => jetCoeff M (jetTrunc M (fun ε => f (fun s => jetLift M (Φ w s) ε))) d) =
          fun w => ampTaylorCoeff (fun ε => F (ε, w)) d := by
        funext w
        rw [C_6_jet_coeff_trunc_formula M _ d]
        simp only [hd, ↓reduceIte]
        rfl
      rw [hrew]
      exact hcoeff_ana
    | succ n ih =>
      intro f hf
      obtain ⟨c, hc, heq⟩ := hf
      have hsplit : ∀ z ∈ W_U,
          jetTrunc M (fun ε => f (fun s => jetLift M (Φ z s) ε)) =
            ∑ q ∈ k5NormalIdx, Φ z q * jetTrunc M (fun ε => c q (fun s => jetLift M (Φ z s) ε)) := by
        intro z hz
        let X : ℂ → P9Pt := fun ε s => jetLift M (Φ z s) ε
        have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M (Φ z)
        have hX0 : X 0 = stagePointJetBody M (Φ z) := funext fun s => jetLift_zero_is_residue M (Φ z s)
        have hnear : ∀ᶠ ε : ℂ in 𝓝 0, X ε ∈ W_V :=
          hX_ana.continuousAt.tendsto.eventually (hWV_open.mem_nhds (hX0.symm ▸ hz.2))
        have hf_near : (fun ε => f (X ε)) =ᶠ[𝓝 0] fun ε => ∑ q ∈ k5NormalIdx, X ε q * c q (X ε) := by
          filter_upwards [hnear] with ε hε
          exact heq hε
        have hterm_ana : ∀ q ∈ k5NormalIdx, AnalyticAt ℂ (fun ε => X ε q) 0 ∧
            AnalyticAt ℂ (fun ε => c q (X ε)) 0 := fun q hq =>
          ⟨(analyticAt_pi_iff.mp hX_ana) q,
            (k5GenIdeal_analyticOnNhd_open hWV_open n (hc q hq) _ hz.2).comp_of_eq hX_ana hX0⟩
        have hsum_trunc : ∀ (t_s : Finset (Fin 5)), t_s ⊆ k5NormalIdx →
            jetTrunc M (fun ε => ∑ q ∈ t_s, X ε q * c q (X ε)) =
              ∑ q ∈ t_s, jetTrunc M (fun ε => X ε q * c q (X ε)) := by
          intro t_s
          classical
          induction t_s using Finset.induction_on with
          | empty =>
            intro _
            simp only [Finset.sum_empty]
            simpa only [map_zero] using (C_6_jet_trunc_ring_hom M (fun _ => 0) (fun _ => 0)
              analyticAt_const analyticAt_const).2.2 0
          | @insert a t_s ha iht =>
            intro hsub
            have ha_in : a ∈ k5NormalIdx := hsub (Finset.mem_insert_self a t_s)
            have h1 : AnalyticAt ℂ (fun ε => X ε a * c a (X ε)) 0 :=
              (hterm_ana a ha_in).1.mul (hterm_ana a ha_in).2
            have h2 : AnalyticAt ℂ (fun ε => ∑ q ∈ t_s, X ε q * c q (X ε)) 0 :=
              Finset.analyticAt_fun_sum t_s fun q hq =>
                (hterm_ana q (hsub (Finset.mem_insert_of_mem hq))).1.mul
                  (hterm_ana q (hsub (Finset.mem_insert_of_mem hq))).2
            have hrew : (fun ε => ∑ q ∈ insert a t_s, X ε q * c q (X ε)) =
                fun ε => X ε a * c a (X ε) + ∑ q ∈ t_s, X ε q * c q (X ε) :=
              funext fun ε => Finset.sum_insert ha
            rw [hrew, (C_6_jet_trunc_ring_hom M _ _ h1 h2).1,
              iht (fun q hq => hsub (Finset.mem_insert_of_mem hq)), Finset.sum_insert ha]
        rw [contactJetTrunc_congr M hf_near, hsum_trunc k5NormalIdx (Finset.Subset.refl _)]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [(C_6_jet_trunc_ring_hom M _ _ (hterm_ana q hq).1 (hterm_ana q hq).2).2.1,
          C_6_jet_trunc_lift M (Φ z q)]
      refine ft13JetMemIdeal_congr hWU_open ?_ fun z hz => (hsplit z hz).symm
      refine ft13JetMemIdeal_sum hWU_open k5NormalIdx fun q hq => ?_
      have h1 := ft13JetMemIdeal_mono_set hU hWU_open Set.inter_subset_left (hΦ_norm q hq)
      have h2 := ih (c q) (hc q hq)
      simpa only [Nat.add_comm 1 n] using ft13JetMemIdeal_mul hWU_open h1 h2
  exact hgen m g hg_gen r hr

private theorem ft13_jetComp_dev_mem_ideal [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    {Φ : P9Pt → Fin 5 → JetAlgebra M}
    (hΦ_hol : ∀ q, JetHolomorphicOn M (fun z => Φ z q) U)
    (hΦ_maps : ∀ z ∈ U, stagePointJetBody M (Φ z) ∈ V)
    (hΦ_norm : ∀ q ∈ k5NormalIdx, FT13JetMemIdeal M U 1 (fun z => Φ z q))
    {m : ℕ} {D : P9Pt → JetAlgebra M} (hD : FT13JetDevMemIdeal M V m D) :
    FT13JetDevMemIdeal M U m
      (fun z => jetTrunc M (fun ε => jetLift M (D (fun s => jetLift M (Φ z s) ε)) ε)) := by
  have hD_hol : JetHolomorphicOn M D V := ft13JetMemIdeal_hol hV hD.2
  have hsplit : ∀ z ∈ U,
      jetTrunc M (fun ε => jetLift M (D (fun s => jetLift M (Φ z s) ε)) ε) =
        ∑ r ∈ Finset.range (M + 1),
          jetTrunc M (fun ε => jetCoeff M (D (fun s => jetLift M (Φ z s) ε)) r) * parameter M ^ r := by
    intro z hz
    let X : ℂ → P9Pt := fun ε s => jetLift M (Φ z s) ε
    have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M (Φ z)
    have hX0 : X 0 = stagePointJetBody M (Φ z) := funext fun s => jetLift_zero_is_residue M (Φ z s)
    have hcoeff_ana : ∀ r ∈ Finset.range (M + 1),
        AnalyticAt ℂ (fun ε => jetCoeff M (D (X ε)) r) 0 := fun r _ =>
      (C_holo_osgood P9Pt V _ hV (hD_hol r) _ (hΦ_maps z hz)).comp_of_eq hX_ana hX0
    have hrew : (fun ε => jetLift M (D (X ε)) ε) =
        fun ε => ∑ r ∈ Finset.range (M + 1), jetCoeff M (D (X ε)) r * ε ^ r :=
      funext fun ε => jetLift_eq_sum_cubic M (D (X ε)) ε
    rw [hrew]
    have hsum_trunc : ∀ (t_s : Finset ℕ), (∀ r ∈ t_s, r ≤ M) →
        jetTrunc M (fun ε => ∑ r ∈ t_s, jetCoeff M (D (X ε)) r * ε ^ r) =
          ∑ r ∈ t_s, jetTrunc M (fun ε => jetCoeff M (D (X ε)) r * ε ^ r) := by
      intro t_s
      classical
      induction t_s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty]
        simpa only [map_zero] using (C_6_jet_trunc_ring_hom M (fun _ => 0) (fun _ => 0)
          analyticAt_const analyticAt_const).2.2 0
      | @insert a t_s ha iht =>
        intro hle
        have ha_in : a ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hle a (Finset.mem_insert_self a t_s)))
        have h1 : AnalyticAt ℂ (fun ε => jetCoeff M (D (X ε)) a * ε ^ a) 0 :=
          (hcoeff_ana a ha_in).mul (analyticAt_id.pow a)
        have h2 : AnalyticAt ℂ (fun ε => ∑ r ∈ t_s, jetCoeff M (D (X ε)) r * ε ^ r) 0 :=
          Finset.analyticAt_fun_sum t_s fun r hr =>
            (hcoeff_ana r (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle r (Finset.mem_insert_of_mem hr))))).mul
              (analyticAt_id.pow r)
        have hrew2 : (fun ε => ∑ r ∈ insert a t_s, jetCoeff M (D (X ε)) r * ε ^ r) =
            fun ε => jetCoeff M (D (X ε)) a * ε ^ a + ∑ r ∈ t_s, jetCoeff M (D (X ε)) r * ε ^ r :=
          funext fun ε => Finset.sum_insert ha
        rw [hrew2, (C_6_jet_trunc_ring_hom M _ _ h1 h2).1,
          iht (fun r hr => hle r (Finset.mem_insert_of_mem hr)), Finset.sum_insert ha]
    rw [hsum_trunc (Finset.range (M + 1)) fun r hr => Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow_ana : AnalyticAt ℂ (fun ε : ℂ => ε ^ r) 0 := analyticAt_id.pow r
    rw [(C_6_jet_trunc_ring_hom M _ _ (hcoeff_ana r hr) hpow_ana).2.1]
    congr 1
    have hpow_lift : jetLift M (parameter M ^ r) = fun ε => ε ^ r := by
      funext ε
      rw [jetLift_eq_sum_cubic, Finset.sum_eq_single r]
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 r r hr_le]
        simp only [↓reduceIte, one_mul]
      · intro l _ hne; rw [(C_5_jet_coeff_basic M).2.2.2.2.1 r l hr_le]; simp only [hne, ↓reduceIte, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)) hnot
    rw [← hpow_lift, C_6_jet_trunc_lift]
  refine ⟨fun z hz => ?_, ft13JetMemIdeal_congr hU ?_ fun z hz => (hsplit z hz).symm⟩
  · dsimp only
    rw [C_6_jet_trunc_residue, jetLift_zero_is_residue]
    have hbd : (fun s => jetLift M (Φ z s) 0) = stagePointJetBody M (Φ z) :=
      funext fun s => jetLift_zero_is_residue M (Φ z s)
    rw [hbd]
    exact hD.1 _ (hΦ_maps z hz)
  · refine ft13JetMemIdeal_sum hU (Finset.range (M + 1)) fun r hr => ?_
    have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simpa only [add_zero] using ft13JetMemIdeal_mul hU
      (ft13_jetComp_mem_ideal hU hV hΦ_hol hΦ_maps hΦ_norm (hD.2 r hr_le))
      (ft13JetMemIdeal_const hU (parameter M ^ r))

private def FT13HasNormalCubicDeviation (M : ℕ) (Φ : P9Pt → Fin 5 → JetAlgebra M)
    (i j : K5Chart) (U : Set P9Pt) : Prop :=
  (∀ z ∈ U, stagePointJetBody M (Φ z) = k5Transition i j z) ∧
  ∀ q : Fin 5, FT13JetDevMemIdeal M U (ft13NormalDeg q)
    (fun z => Φ z q - algebraMap ℂ (JetAlgebra M) (k5Transition i j z q))

private theorem ft13_normalCubic_congr [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {Φ Ψ : P9Pt → Fin 5 → JetAlgebra M}
    {i j : K5Chart} {U : Set P9Pt} (hU : IsOpen U)
    (hΦ : FT13HasNormalCubicDeviation M Φ i j U) (heq : ∀ z ∈ U, ∀ q, Φ z q = Ψ z q) :
    FT13HasNormalCubicDeviation M Ψ i j U := by
  refine ⟨fun z hz => ?_, fun q => ⟨fun z hz => ?_, ?_⟩⟩
  · have h : Ψ z = Φ z := funext fun q => (heq z hz q).symm
    rw [h]; exact hΦ.1 z hz
  · dsimp only; rw [← heq z hz q]; exact (hΦ.2 q).1 z hz
  · exact ft13JetMemIdeal_congr hU (hΦ.2 q).2 fun z hz => by rw [heq z hz q]

private theorem ft13_normalCubic_mono [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {M : ℕ} {Φ : P9Pt → Fin 5 → JetAlgebra M}
    {i j : K5Chart} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hΦ : FT13HasNormalCubicDeviation M Φ i j U) :
    FT13HasNormalCubicDeviation M Φ i j V :=
  ⟨fun z hz => hΦ.1 z (hVU hz),
   fun q => ⟨fun z hz => (hΦ.2 q).1 z (hVU hz),
     ft13JetMemIdeal_mono_set hU hV hVU (hΦ.2 q).2⟩⟩

private theorem ft13_normalCubic_hol_and_norm [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_holo_osgood] {M : ℕ} {Φ : P9Pt → Fin 5 → JetAlgebra M}
    {i j : K5Chart} {U : Set P9Pt} (hU : IsOpen U) (hov : U ⊆ k5Overlap i j)
    (hΦ : FT13HasNormalCubicDeviation M Φ i j U) :
    (∀ q, JetHolomorphicOn M (fun z => Φ z q) U) ∧
    (∀ q ∈ k5NormalIdx, FT13JetMemIdeal M U 1 (fun z => Φ z q)) := by
  obtain ⟨htr_ana, htr_norm⟩ := k5Transition_normal_mem_one i j hU hov
  have hrew : ∀ q z, Φ z q = algebraMap ℂ (JetAlgebra M) (k5Transition i j z q) +
      (Φ z q - algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)) := fun q z => by ring
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · have htr0 : FT13JetMemIdeal M U 0 (fun z => algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)) :=
      ft13JetMemIdeal_algebraMap hU ((k5Ideal_zero_iff hU _).mpr fun z hz => (analyticAt_pi_iff.mp (htr_ana z hz)) q)
    have hdev0 := ft13JetMemIdeal_mono_deg hU (Nat.zero_le _) (hΦ.2 q).2
    exact ft13JetMemIdeal_hol hU (ft13JetMemIdeal_congr hU (ft13JetMemIdeal_add hU htr0 hdev0)
      fun z _ => (hrew q z).symm)
  · have htr1 : FT13JetMemIdeal M U 1 (fun z => algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)) :=
      ft13JetMemIdeal_algebraMap hU (htr_norm q hq)
    have hdeg1 : 1 ≤ ft13NormalDeg q := by simp [ft13NormalDeg, hq]
    have hdev1 := ft13JetMemIdeal_mono_deg hU hdeg1 (hΦ.2 q).2
    exact ft13JetMemIdeal_congr hU (ft13JetMemIdeal_add hU htr1 hdev1) fun z _ => (hrew q z).symm

private theorem ft13_normalCubic_fromLog [FT13ZeroLiftCubicHyp T_5_1_contact_cubic_action_raises_normal_order] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V) (hov : U ⊆ k5Overlap i j) (hmaps : MapsTo (k5Transition i j) U V)
    (hh : ∀ k, 1 ≤ k → k ≤ M → h k ∈ k5CubicGauge V) :
    FT13HasNormalCubicDeviation M (generationPointFromLog M h i j) i j U := by
  have hact_raise : ∀ (m : ℕ) (f : P9Pt → JetAlgebra M),
      FT13JetMemIdeal M V m f → FT13JetMemIdeal M V (m + 2) (generationLogAction M h f) := by
    intro m f hf r hr
    have hrew : (fun z => jetCoeff M (generationLogAction M h f z) r) =
        fun z => ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M + 1),
          if r = a + 1 + b then p9ContactField (h (a + 1)) (fun w => jetCoeff M (f w) b) z else 0 :=
      funext fun z => hamiltonianLogSlice_coeff C_5_jet_coeff_basic M r hr _
    rw [hrew]
    refine k5Ideal_sum hV (Finset.range M) fun a ha =>
      k5Ideal_sum hV (Finset.range (M + 1)) fun b hb => ?_
    by_cases hdeg : r = a + 1 + b
    · simp only [hdeg, ↓reduceIte]
      have ha_lt : a < M := Finset.mem_range.mp ha
      have hb_le : b ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact C_5_1_contact_cubic_action_raises_normal_order hV m (h (a + 1))
        (fun w => jetCoeff M (f w) b) (hh (a + 1) (by omega) (by omega)) (hf b hb_le)
    · simp only [hdeg, ↓reduceIte]
      exact k5Ideal_zero_fun hV (m + 2)
  have hiter_deg : ∀ (q : Fin 5) (n : ℕ),
      FT13JetMemIdeal M V (ft13NormalDeg q)
        (((generationLogAction M h)^[n + 1]) (fun w => algebraMap ℂ (JetAlgebra M) (w q))) := by
    intro q n
    induction n with
    | zero =>
      simp only [zero_add, Function.iterate_one]
      by_cases hq : q ∈ k5NormalIdx
      · have hbase : FT13JetMemIdeal M V 1 (fun w : P9Pt => algebraMap ℂ (JetAlgebra M) (w q)) :=
          ft13JetMemIdeal_algebraMap hV (k5Ideal_coord_one hV hq)
        have hdeg : ft13NormalDeg q = 1 + 2 := by simp [ft13NormalDeg, hq]
        rw [hdeg]
        exact hact_raise 1 _ hbase
      · have hbase : FT13JetMemIdeal M V 0 (fun w : P9Pt => algebraMap ℂ (JetAlgebra M) (w q)) :=
          ft13JetMemIdeal_algebraMap hV (k5Ideal_coord_zero hV q)
        have hdeg : ft13NormalDeg q = 0 + 2 := by simp [ft13NormalDeg, hq]
        rw [hdeg]
        exact hact_raise 0 _ hbase
    | succ n ih =>
      rw [Function.iterate_succ_apply' (generationLogAction M h) (n + 1)]
      exact ft13JetMemIdeal_mono_deg hV (by omega) (hact_raise (ft13NormalDeg q) _ ih)
  refine ⟨fun z _ => ft13_generationPointFromLog_body M h i j z, fun q => ?_⟩
  have hbody : ∀ z ∈ U, residue M (generationPointFromLog M h i j z q -
      algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)) = 0 := fun z _ => by
    rw [map_sub, (residue M).commutes]
    have hb := congrFun (ft13_generationPointFromLog_body M h i j z) q
    change residue M (generationPointFromLog M h i j z q) = k5Transition i j z q at hb
    rw [hb]
    simp
  refine ⟨hbody, fun r hr => ?_⟩
  let G : P9Pt → JetAlgebra M := fun y =>
    ∑ m ∈ Finset.range M,
      algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ (m + 1)) / ((m + 1).factorial : ℂ)) *
        ((generationLogAction M h)^[m + 1]) (fun w => algebraMap ℂ (JetAlgebra M) (w q)) y
  have hG_mem : FT13JetMemIdeal M V (ft13NormalDeg q) G :=
    ft13JetMemIdeal_sum hV (Finset.range M) fun m _ => by
      simpa only [zero_add] using ft13JetMemIdeal_mul hV
        (ft13JetMemIdeal_const hV _) (hiter_deg q m)
  have hdiff_eq : ∀ z : P9Pt,
      generationPointFromLog M h i j z q - algebraMap ℂ (JetAlgebra M) (k5Transition i j z q) =
        G (k5Transition i j z) := fun z => by
    unfold generationPointFromLog G
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero_apply,
      map_one, one_mul, add_sub_cancel_right]
  have hrew : (fun z => jetCoeff M (generationPointFromLog M h i j z q -
      algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)) r) =
      fun z => jetCoeff M (G (k5Transition i j z)) r := funext fun z => by rw [hdiff_eq z]
  rw [hrew]
  exact k5Ideal_comp_k5Transition hU hV hov hmaps (hG_mem r hr)

private def ft13JetFlipKappa (M : ℕ) (Y : Fin 5 → JetAlgebra M) : Fin 5 → JetAlgebra M :=
  ![Y 1, Y 0, ft13CubicJetInv M (Y 2), Y 3 * ft13CubicJetInv M (Y 2), Y 4]

private def ft13JetFlipPi (M : ℕ) (Y : Fin 5 → JetAlgebra M) : Fin 5 → JetAlgebra M :=
  ![Y 0 * ft13CubicJetInv M (Y 4), Y 1 * ft13CubicJetInv M (Y 4), Y 2,
    -(Y 0 + Y 2 * Y 1 + Y 4 * Y 3), ft13CubicJetInv M (Y 4)]

private theorem jetTrunc_flipKappa [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {Y : Fin 5 → JetAlgebra M} (h2 : residue M (Y 2) ≠ 0)
    (q : Fin 5) :
    jetTrunc M (fun ε => k5FlipKappa (fun s => jetLift M (Y s) ε) q) = ft13JetFlipKappa M Y q := by
  have ha : ∀ s : Fin 5, AnalyticAt ℂ (fun ε => jetLift M (Y s) ε) 0 := fun s => by
    unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  have h20 : jetLift M (Y 2) 0 ≠ 0 := by rwa [jetLift_zero_is_residue]
  have h2inv_ana : AnalyticAt ℂ (fun ε => (jetLift M (Y 2) ε)⁻¹) 0 := (ha 2).inv h20
  fin_cases q
  · exact C_6_jet_trunc_lift M (Y 1)
  · exact C_6_jet_trunc_lift M (Y 0)
  · exact ft13CubicJetInv_eq_trunc_inv h2
  · change jetTrunc M (fun ε => jetLift M (Y 3) ε / jetLift M (Y 2) ε) = Y 3 * ft13CubicJetInv M (Y 2)
    have hrew : (fun ε => jetLift M (Y 3) ε / jetLift M (Y 2) ε) =
        fun ε => jetLift M (Y 3) ε * (jetLift M (Y 2) ε)⁻¹ := funext fun ε => div_eq_mul_inv _ _
    rw [hrew, (C_6_jet_trunc_ring_hom M _ _ (ha 3) h2inv_ana).2.1,
      C_6_jet_trunc_lift M (Y 3), ft13CubicJetInv_eq_trunc_inv h2]
  · exact C_6_jet_trunc_lift M (Y 4)

private theorem jetTrunc_flipPi [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {Y : Fin 5 → JetAlgebra M} (h4 : residue M (Y 4) ≠ 0)
    (q : Fin 5) :
    jetTrunc M (fun ε => k5FlipPi (fun s => jetLift M (Y s) ε) q) = ft13JetFlipPi M Y q := by
  have ha : ∀ s : Fin 5, AnalyticAt ℂ (fun ε => jetLift M (Y s) ε) 0 := fun s => by
    unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  have h40 : jetLift M (Y 4) 0 ≠ 0 := by rwa [jetLift_zero_is_residue]
  have h4inv_ana : AnalyticAt ℂ (fun ε => (jetLift M (Y 4) ε)⁻¹) 0 := (ha 4).inv h40
  fin_cases q
  · change jetTrunc M (fun ε => jetLift M (Y 0) ε / jetLift M (Y 4) ε) = Y 0 * ft13CubicJetInv M (Y 4)
    have hrew : (fun ε => jetLift M (Y 0) ε / jetLift M (Y 4) ε) =
        fun ε => jetLift M (Y 0) ε * (jetLift M (Y 4) ε)⁻¹ := funext fun ε => div_eq_mul_inv _ _
    rw [hrew, (C_6_jet_trunc_ring_hom M _ _ (ha 0) h4inv_ana).2.1,
      C_6_jet_trunc_lift M (Y 0), ft13CubicJetInv_eq_trunc_inv h4]
  · change jetTrunc M (fun ε => jetLift M (Y 1) ε / jetLift M (Y 4) ε) = Y 1 * ft13CubicJetInv M (Y 4)
    have hrew : (fun ε => jetLift M (Y 1) ε / jetLift M (Y 4) ε) =
        fun ε => jetLift M (Y 1) ε * (jetLift M (Y 4) ε)⁻¹ := funext fun ε => div_eq_mul_inv _ _
    rw [hrew, (C_6_jet_trunc_ring_hom M _ _ (ha 1) h4inv_ana).2.1,
      C_6_jet_trunc_lift M (Y 1), ft13CubicJetInv_eq_trunc_inv h4]
  · exact C_6_jet_trunc_lift M (Y 2)
  · change jetTrunc M (fun ε => -(jetLift M (Y 0) ε + jetLift M (Y 2) ε * jetLift M (Y 1) ε +
        jetLift M (Y 4) ε * jetLift M (Y 3) ε)) = -(Y 0 + Y 2 * Y 1 + Y 4 * Y 3)
    have h21_ana : AnalyticAt ℂ (fun ε => jetLift M (Y 2) ε * jetLift M (Y 1) ε) 0 :=
      (ha 2).mul (ha 1)
    have h43_ana : AnalyticAt ℂ (fun ε => jetLift M (Y 4) ε * jetLift M (Y 3) ε) 0 :=
      (ha 4).mul (ha 3)
    have h021_ana : AnalyticAt ℂ (fun ε => jetLift M (Y 0) ε + jetLift M (Y 2) ε * jetLift M (Y 1) ε) 0 :=
      (ha 0).add h21_ana
    have hsum_ana : AnalyticAt ℂ (fun ε => jetLift M (Y 0) ε + jetLift M (Y 2) ε * jetLift M (Y 1) ε +
        jetLift M (Y 4) ε * jetLift M (Y 3) ε) 0 :=
      h021_ana.add h43_ana
    have hsub := contactJetTrunc_sub C_6_jet_trunc_ring_hom M (analyticAt_const (v := (0 : ℂ))) hsum_ana
    have h0 : jetTrunc M (fun _ => (0 : ℂ)) = 0 := by
      simpa only [map_zero] using (C_6_jet_trunc_ring_hom M (fun _ => 0) (fun _ => 0)
        analyticAt_const analyticAt_const).2.2 0
    have hneg : jetTrunc M (fun ε => -(jetLift M (Y 0) ε + jetLift M (Y 2) ε * jetLift M (Y 1) ε +
        jetLift M (Y 4) ε * jetLift M (Y 3) ε)) =
        -jetTrunc M (fun ε => jetLift M (Y 0) ε + jetLift M (Y 2) ε * jetLift M (Y 1) ε +
          jetLift M (Y 4) ε * jetLift M (Y 3) ε) := by
      simpa only [zero_sub, h0] using hsub
    rw [hneg,
      (C_6_jet_trunc_ring_hom M _ _ h021_ana h43_ana).1,
      (C_6_jet_trunc_ring_hom M _ _ (ha 0) h21_ana).1,
      (C_6_jet_trunc_ring_hom M _ _ (ha 2) (ha 1)).2.1,
      (C_6_jet_trunc_ring_hom M _ _ (ha 4) (ha 3)).2.1,
      C_6_jet_trunc_lift, C_6_jet_trunc_lift, C_6_jet_trunc_lift, C_6_jet_trunc_lift,
      C_6_jet_trunc_lift]
  · exact ft13CubicJetInv_eq_trunc_inv h4

private theorem ft13JetFlipKappa_preserves_dev [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U)
    {Y : P9Pt → Fin 5 → JetAlgebra M} {y₀ : P9Pt → P9Pt}
    (hy₀_ana : AnalyticOnNhd ℂ y₀ U) (hy₀_norm : ∀ q ∈ k5NormalIdx, (fun z => y₀ z q) ∈ k5Ideal U 1)
    (hy₀_2 : ∀ z ∈ U, y₀ z 2 ≠ 0)
    (hY : ∀ q : Fin 5, FT13JetDevMemIdeal M U (ft13NormalDeg q)
      (fun z => Y z q - algebraMap ℂ (JetAlgebra M) (y₀ z q))) :
    AnalyticOnNhd ℂ (fun z => k5FlipKappa (y₀ z)) U ∧
    (∀ q ∈ k5NormalIdx, (fun z => k5FlipKappa (y₀ z) q) ∈ k5Ideal U 1) ∧
    ∀ q : Fin 5, FT13JetDevMemIdeal M U (ft13NormalDeg q)
      (fun z => ft13JetFlipKappa M (Y z) q - algebraMap ℂ (JetAlgebra M) (k5FlipKappa (y₀ z) q)) := by
  have hy_q : ∀ q : Fin 5, AnalyticOnNhd ℂ (fun z => y₀ z q) U := fun q z hz =>
    (analyticAt_pi_iff.mp (hy₀_ana z hz)) q
  have hη₂ : FT13JetDevMemIdeal M U 2
      (fun z => ft13CubicJetInv M (Y z 2) - algebraMap ℂ (JetAlgebra M) (y₀ z 2)⁻¹) :=
    ft13JetDevMemIdeal_inv hU (hy_q 2) hy₀_2 (by simpa [ft13NormalDeg, k5NormalIdx] using hY 2)
  have hinv2_0 : FT13JetMemIdeal M U 0 (fun z => ft13CubicJetInv M (Y z 2)) := by
    have hbase : FT13JetMemIdeal M U 0 (fun z => algebraMap ℂ (JetAlgebra M) (y₀ z 2)⁻¹) :=
      ft13JetMemIdeal_algebraMap hU ((k5Ideal_zero_iff hU _).mpr fun z hz => (hy_q 2 z hz).inv (hy₀_2 z hz))
    have hrew : ∀ z, ft13CubicJetInv M (Y z 2) = algebraMap ℂ (JetAlgebra M) (y₀ z 2)⁻¹ +
        (ft13CubicJetInv M (Y z 2) - algebraMap ℂ (JetAlgebra M) (y₀ z 2)⁻¹) := fun z => by ring
    exact ft13JetMemIdeal_congr hU (ft13JetMemIdeal_add hU hbase (ft13JetMemIdeal_mono_deg hU (by omega) hη₂.2))
      fun z _ => (hrew z).symm
  refine ⟨fun z hz => analyticAt_pi_iff.mpr fun q => ?_, fun q hq => ?_, fun q => ?_⟩
  · fin_cases q
    · exact hy_q 1 z hz
    · exact hy_q 0 z hz
    · exact (hy_q 2 z hz).inv (hy₀_2 z hz)
    · exact (hy_q 3 z hz).div (hy_q 2 z hz) (hy₀_2 z hz)
    · exact hy_q 4 z hz
  · fin_cases q
    · exact hy₀_norm 1 (by decide)
    · exact hy₀_norm 0 (by decide)
    · exact absurd hq (by decide)
    · have hinv0 : (fun z => (y₀ z 2)⁻¹) ∈ k5Ideal U 0 :=
        (k5Ideal_zero_iff hU _).mpr fun z hz => (hy_q 2 z hz).inv (hy₀_2 z hz)
      exact k5Ideal_congr hU (k5Ideal_mul hU (hy₀_norm 3 (by decide)) hinv0)
        fun z _ => (div_eq_mul_inv (y₀ z 3) (y₀ z 2)).symm
    · exact absurd hq (by decide)
  · fin_cases q
    · simpa [ft13JetFlipKappa, k5FlipKappa, ft13NormalDeg, k5NormalIdx] using hY 1
    · simpa [ft13JetFlipKappa, k5FlipKappa, ft13NormalDeg, k5NormalIdx] using hY 0
    · simpa [ft13JetFlipKappa, k5FlipKappa, ft13NormalDeg, k5NormalIdx] using hη₂
    · have h3 : FT13JetDevMemIdeal M U 3 (fun z => Y z 3 - algebraMap ℂ (JetAlgebra M) (y₀ z 3)) := by
        simpa [ft13NormalDeg, k5NormalIdx] using hY 3
      have hsplit : ∀ z, Y z 3 * ft13CubicJetInv M (Y z 2) -
          algebraMap ℂ (JetAlgebra M) (y₀ z 3 / y₀ z 2) =
          (Y z 3 - algebraMap ℂ (JetAlgebra M) (y₀ z 3)) * ft13CubicJetInv M (Y z 2) +
          algebraMap ℂ (JetAlgebra M) (y₀ z 3) *
            (ft13CubicJetInv M (Y z 2) - algebraMap ℂ (JetAlgebra M) (y₀ z 2)⁻¹) := fun z => by
        rw [div_eq_mul_inv, map_mul]; ring
      change FT13JetDevMemIdeal M U 3
        (fun z => Y z 3 * ft13CubicJetInv M (Y z 2) - algebraMap ℂ (JetAlgebra M) (y₀ z 3 / y₀ z 2))
      refine ⟨fun z hz => by
          dsimp only
          rw [hsplit z, map_add, map_mul, map_mul, h3.1 z hz, hη₂.1 z hz, zero_mul, mul_zero, add_zero],
        ft13JetMemIdeal_congr hU ?_ fun z _ => (hsplit z).symm⟩
      have hA : FT13JetMemIdeal M U 3
          (fun z => (Y z 3 - algebraMap ℂ (JetAlgebra M) (y₀ z 3)) * ft13CubicJetInv M (Y z 2)) := by
        simpa only [add_zero] using ft13JetMemIdeal_mul hU h3.2 hinv2_0
      have hB : FT13JetMemIdeal M U 3
          (fun z => algebraMap ℂ (JetAlgebra M) (y₀ z 3) *
            (ft13CubicJetInv M (Y z 2) - algebraMap ℂ (JetAlgebra M) (y₀ z 2)⁻¹)) :=
        ft13JetMemIdeal_mul hU (ft13JetMemIdeal_algebraMap hU (hy₀_norm 3 (by decide))) hη₂.2
      exact ft13JetMemIdeal_add hU hA hB
    · simpa [ft13JetFlipKappa, k5FlipKappa, ft13NormalDeg, k5NormalIdx] using hY 4

private theorem ft13JetFlipPi_preserves_dev [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] {M : ℕ} {U : Set P9Pt} (hU : IsOpen U)
    {Y : P9Pt → Fin 5 → JetAlgebra M} {y₀ : P9Pt → P9Pt}
    (hy₀_ana : AnalyticOnNhd ℂ y₀ U) (hy₀_norm : ∀ q ∈ k5NormalIdx, (fun z => y₀ z q) ∈ k5Ideal U 1)
    (hy₀_4 : ∀ z ∈ U, y₀ z 4 ≠ 0)
    (hY : ∀ q : Fin 5, FT13JetDevMemIdeal M U (ft13NormalDeg q)
      (fun z => Y z q - algebraMap ℂ (JetAlgebra M) (y₀ z q))) :
    AnalyticOnNhd ℂ (fun z => k5FlipPi (y₀ z)) U ∧
    (∀ q ∈ k5NormalIdx, (fun z => k5FlipPi (y₀ z) q) ∈ k5Ideal U 1) ∧
    ∀ q : Fin 5, FT13JetDevMemIdeal M U (ft13NormalDeg q)
      (fun z => ft13JetFlipPi M (Y z) q - algebraMap ℂ (JetAlgebra M) (k5FlipPi (y₀ z) q)) := by
  have hy_q : ∀ q : Fin 5, AnalyticOnNhd ℂ (fun z => y₀ z q) U := fun q z hz =>
    (analyticAt_pi_iff.mp (hy₀_ana z hz)) q
  have hη₄ : FT13JetDevMemIdeal M U 2
      (fun z => ft13CubicJetInv M (Y z 4) - algebraMap ℂ (JetAlgebra M) (y₀ z 4)⁻¹) :=
    ft13JetDevMemIdeal_inv hU (hy_q 4) hy₀_4 (by simpa [ft13NormalDeg, k5NormalIdx] using hY 4)
  have hinv4_0 : FT13JetMemIdeal M U 0 (fun z => ft13CubicJetInv M (Y z 4)) := by
    have hbase : FT13JetMemIdeal M U 0 (fun z => algebraMap ℂ (JetAlgebra M) (y₀ z 4)⁻¹) :=
      ft13JetMemIdeal_algebraMap hU ((k5Ideal_zero_iff hU _).mpr fun z hz => (hy_q 4 z hz).inv (hy₀_4 z hz))
    have hrew : ∀ z, ft13CubicJetInv M (Y z 4) = algebraMap ℂ (JetAlgebra M) (y₀ z 4)⁻¹ +
        (ft13CubicJetInv M (Y z 4) - algebraMap ℂ (JetAlgebra M) (y₀ z 4)⁻¹) := fun z => by ring
    exact ft13JetMemIdeal_congr hU (ft13JetMemIdeal_add hU hbase (ft13JetMemIdeal_mono_deg hU (by omega) hη₄.2))
      fun z _ => (hrew z).symm
  have hY_0 : ∀ q : Fin 5, FT13JetMemIdeal M U 0 (fun z => Y z q) := fun q => by
    have hbase : FT13JetMemIdeal M U 0 (fun z => algebraMap ℂ (JetAlgebra M) (y₀ z q)) :=
      ft13JetMemIdeal_algebraMap hU ((k5Ideal_zero_iff hU _).mpr (hy_q q))
    have hrew : ∀ z, Y z q = algebraMap ℂ (JetAlgebra M) (y₀ z q) +
        (Y z q - algebraMap ℂ (JetAlgebra M) (y₀ z q)) := fun z => by ring
    exact ft13JetMemIdeal_congr hU
      (ft13JetMemIdeal_add hU hbase (ft13JetMemIdeal_mono_deg hU (Nat.zero_le _) (hY q).2))
      fun z _ => (hrew z).symm
  have hquot : ∀ q : Fin 5, q ∈ k5NormalIdx →
      FT13JetDevMemIdeal M U 3
        (fun z => Y z q * ft13CubicJetInv M (Y z 4) - algebraMap ℂ (JetAlgebra M) (y₀ z q / y₀ z 4)) := by
    intro q hq
    have hq3 : FT13JetDevMemIdeal M U 3 (fun z => Y z q - algebraMap ℂ (JetAlgebra M) (y₀ z q)) := by
      simpa [ft13NormalDeg, hq] using hY q
    have hsplit : ∀ z, Y z q * ft13CubicJetInv M (Y z 4) -
        algebraMap ℂ (JetAlgebra M) (y₀ z q / y₀ z 4) =
        (Y z q - algebraMap ℂ (JetAlgebra M) (y₀ z q)) * ft13CubicJetInv M (Y z 4) +
        algebraMap ℂ (JetAlgebra M) (y₀ z q) *
          (ft13CubicJetInv M (Y z 4) - algebraMap ℂ (JetAlgebra M) (y₀ z 4)⁻¹) := fun z => by
      rw [div_eq_mul_inv, map_mul]; ring
    refine ⟨fun z hz => by
        dsimp only
        rw [hsplit z, map_add, map_mul, map_mul, hq3.1 z hz, hη₄.1 z hz, zero_mul, mul_zero, add_zero],
      ft13JetMemIdeal_congr hU ?_ fun z _ => (hsplit z).symm⟩
    have hA : FT13JetMemIdeal M U 3
        (fun z => (Y z q - algebraMap ℂ (JetAlgebra M) (y₀ z q)) * ft13CubicJetInv M (Y z 4)) := by
      simpa only [add_zero] using ft13JetMemIdeal_mul hU hq3.2 hinv4_0
    have hB : FT13JetMemIdeal M U 3
        (fun z => algebraMap ℂ (JetAlgebra M) (y₀ z q) *
          (ft13CubicJetInv M (Y z 4) - algebraMap ℂ (JetAlgebra M) (y₀ z 4)⁻¹)) :=
      ft13JetMemIdeal_mul hU (ft13JetMemIdeal_algebraMap hU (hy₀_norm q hq)) hη₄.2
    exact ft13JetMemIdeal_add hU hA hB
  refine ⟨fun z hz => analyticAt_pi_iff.mpr fun q => ?_, fun q hq => ?_, fun q => ?_⟩
  · fin_cases q
    · exact (hy_q 0 z hz).div (hy_q 4 z hz) (hy₀_4 z hz)
    · exact (hy_q 1 z hz).div (hy_q 4 z hz) (hy₀_4 z hz)
    · exact hy_q 2 z hz
    · exact (((hy_q 0 z hz).add ((hy_q 2 z hz).mul (hy_q 1 z hz))).add
        ((hy_q 4 z hz).mul (hy_q 3 z hz))).neg
    · exact (hy_q 4 z hz).inv (hy₀_4 z hz)
  · have hinv0 : (fun z => (y₀ z 4)⁻¹) ∈ k5Ideal U 0 :=
      (k5Ideal_zero_iff hU _).mpr fun z hz => (hy_q 4 z hz).inv (hy₀_4 z hz)
    fin_cases q
    · exact k5Ideal_congr hU (k5Ideal_mul hU (hy₀_norm 0 (by decide)) hinv0)
        fun z _ => (div_eq_mul_inv (y₀ z 0) (y₀ z 4)).symm
    · exact k5Ideal_congr hU (k5Ideal_mul hU (hy₀_norm 1 (by decide)) hinv0)
        fun z _ => (div_eq_mul_inv (y₀ z 1) (y₀ z 4)).symm
    · exact absurd hq (by decide)
    · have h21 : (fun z => y₀ z 2 * y₀ z 1) ∈ k5Ideal U 1 := by
        simpa only [zero_add] using k5Ideal_mul hU ((k5Ideal_zero_iff hU _).mpr (hy_q 2)) (hy₀_norm 1 (by decide))
      have h43 : (fun z => y₀ z 4 * y₀ z 3) ∈ k5Ideal U 1 := by
        simpa only [zero_add] using k5Ideal_mul hU ((k5Ideal_zero_iff hU _).mpr (hy_q 4)) (hy₀_norm 3 (by decide))
      exact k5Ideal_neg hU (k5Ideal_add hU (k5Ideal_add hU (hy₀_norm 0 (by decide)) h21) h43)
    · exact absurd hq (by decide)
  · fin_cases q
    · simpa [ft13JetFlipPi, k5FlipPi, ft13NormalDeg, k5NormalIdx] using hquot 0 (by decide)
    · simpa [ft13JetFlipPi, k5FlipPi, ft13NormalDeg, k5NormalIdx] using hquot 1 (by decide)
    · simpa [ft13JetFlipPi, k5FlipPi, ft13NormalDeg, k5NormalIdx] using hY 2
    · change FT13JetDevMemIdeal M U 3
        (fun z => -(Y z 0 + Y z 2 * Y z 1 + Y z 4 * Y z 3) -
          algebraMap ℂ (JetAlgebra M) (-(y₀ z 0 + y₀ z 2 * y₀ z 1 + y₀ z 4 * y₀ z 3)))
      have h0 : FT13JetDevMemIdeal M U 3 (fun z => Y z 0 - algebraMap ℂ (JetAlgebra M) (y₀ z 0)) := by
        simpa [ft13NormalDeg, k5NormalIdx] using hY 0
      have h1 : FT13JetDevMemIdeal M U 3 (fun z => Y z 1 - algebraMap ℂ (JetAlgebra M) (y₀ z 1)) := by
        simpa [ft13NormalDeg, k5NormalIdx] using hY 1
      have h2 : FT13JetDevMemIdeal M U 2 (fun z => Y z 2 - algebraMap ℂ (JetAlgebra M) (y₀ z 2)) := by
        simpa [ft13NormalDeg, k5NormalIdx] using hY 2
      have h3 : FT13JetDevMemIdeal M U 3 (fun z => Y z 3 - algebraMap ℂ (JetAlgebra M) (y₀ z 3)) := by
        simpa [ft13NormalDeg, k5NormalIdx] using hY 3
      have h4 : FT13JetDevMemIdeal M U 2 (fun z => Y z 4 - algebraMap ℂ (JetAlgebra M) (y₀ z 4)) := by
        simpa [ft13NormalDeg, k5NormalIdx] using hY 4
      have hsplit : ∀ z,
          -(Y z 0 + Y z 2 * Y z 1 + Y z 4 * Y z 3) -
            algebraMap ℂ (JetAlgebra M) (-(y₀ z 0 + y₀ z 2 * y₀ z 1 + y₀ z 4 * y₀ z 3)) =
          -((Y z 0 - algebraMap ℂ (JetAlgebra M) (y₀ z 0)) +
            Y z 2 * (Y z 1 - algebraMap ℂ (JetAlgebra M) (y₀ z 1)) +
            (Y z 2 - algebraMap ℂ (JetAlgebra M) (y₀ z 2)) * algebraMap ℂ (JetAlgebra M) (y₀ z 1) +
            Y z 4 * (Y z 3 - algebraMap ℂ (JetAlgebra M) (y₀ z 3)) +
            (Y z 4 - algebraMap ℂ (JetAlgebra M) (y₀ z 4)) * algebraMap ℂ (JetAlgebra M) (y₀ z 3)) := fun z => by
        simp only [map_neg, map_add, map_mul]; ring
      refine ⟨fun z hz => by
          dsimp only
          rw [hsplit z, map_neg, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
            h0.1 z hz, h1.1 z hz, h2.1 z hz, h3.1 z hz, h4.1 z hz]
          simp,
        ft13JetMemIdeal_congr hU ?_ fun z _ => (hsplit z).symm⟩
      have t1 : FT13JetMemIdeal M U 3 (fun z => Y z 2 * (Y z 1 - algebraMap ℂ (JetAlgebra M) (y₀ z 1))) := by
        simpa only [zero_add] using ft13JetMemIdeal_mul hU (hY_0 2) h1.2
      have t2 : FT13JetMemIdeal M U 3
          (fun z => (Y z 2 - algebraMap ℂ (JetAlgebra M) (y₀ z 2)) * algebraMap ℂ (JetAlgebra M) (y₀ z 1)) :=
        ft13JetMemIdeal_mul hU h2.2 (ft13JetMemIdeal_algebraMap hU (hy₀_norm 1 (by decide)))
      have t3 : FT13JetMemIdeal M U 3 (fun z => Y z 4 * (Y z 3 - algebraMap ℂ (JetAlgebra M) (y₀ z 3))) := by
        simpa only [zero_add] using ft13JetMemIdeal_mul hU (hY_0 4) h3.2
      have t4 : FT13JetMemIdeal M U 3
          (fun z => (Y z 4 - algebraMap ℂ (JetAlgebra M) (y₀ z 4)) * algebraMap ℂ (JetAlgebra M) (y₀ z 3)) :=
        ft13JetMemIdeal_mul hU h4.2 (ft13JetMemIdeal_algebraMap hU (hy₀_norm 3 (by decide)))
      exact ft13JetMemIdeal_neg hU
        (ft13JetMemIdeal_add hU
          (ft13JetMemIdeal_add hU
            (ft13JetMemIdeal_add hU (ft13JetMemIdeal_add hU h0.2 t1) t2) t3) t4)
    · simpa [ft13JetFlipPi, k5FlipPi, ft13NormalDeg, k5NormalIdx] using hη₄

private theorem ft13_normalCubic_comp_flat [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {i j k : K5Chart} {U V : Set P9Pt}
    (hU : IsOpen U) (hov₁ : V ⊆ k5Overlap j k) (hov₂ : U ⊆ k5Overlap i j)
    (hmaps : MapsTo (k5Transition i j) U V)
    {Ψ₂ : P9Pt → Fin 5 → JetAlgebra M}
    (hΨ₂ : FT13HasNormalCubicDeviation M Ψ₂ i j U) :
    ∀ q : Fin 5, FT13JetDevMemIdeal M U (ft13NormalDeg q)
      (fun z => jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q) -
        algebraMap ℂ (JetAlgebra M) (k5Transition i k z q)) := by
  obtain ⟨htr_ana, htr_norm⟩ := k5Transition_normal_mem_one i j hU hov₂
  have hcoc_eq : ∀ z ∈ U, k5Transition j k (k5Transition i j z) = k5Transition i k z := fun z hz =>
    (C_5_flat_charts_cocycle.2.2.1 i j k z (hov₂ hz) (hov₁ (hmaps hz))).2.1
  by_cases h2 : j.2 = k.2 <;> by_cases h1 : j.1 = k.1
  · intro q
    have heq : ∀ z ∈ U,
        jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q) -
          algebraMap ℂ (JetAlgebra M) (k5Transition i k z q) =
        Ψ₂ z q - algebraMap ℂ (JetAlgebra M) (k5Transition i j z q) := fun z hz => by
      have htr_id : ∀ x : P9Pt, k5Transition j k x = x := fun x => by simp [k5Transition, h1, h2]
      have htr_z : k5Transition i k z = k5Transition i j z := by rw [← hcoc_eq z hz, htr_id]
      simp_rw [htr_id]
      rw [C_6_jet_trunc_lift M (Ψ₂ z q), htr_z]
    exact ⟨fun z hz => by dsimp only; rw [heq z hz]; exact (hΨ₂.2 q).1 z hz,
      ft13JetMemIdeal_congr hU (hΨ₂.2 q).2 fun z hz => (heq z hz).symm⟩
  · have hne4 : ∀ z ∈ U, k5Transition i j z 4 ≠ 0 := fun z hz => (hov₁ (hmaps hz)).1 h1
    have hres4 : ∀ z ∈ U, residue M (Ψ₂ z 4) ≠ 0 := fun z hz => by
      have hb := congrFun (hΨ₂.1 z hz) 4
      change residue M (Ψ₂ z 4) = k5Transition i j z 4 at hb
      rw [hb]; exact hne4 z hz
    obtain ⟨_, _, hPi⟩ := ft13JetFlipPi_preserves_dev hU htr_ana htr_norm hne4 hΨ₂.2
    intro q
    have heq : ∀ z ∈ U,
        jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q) -
          algebraMap ℂ (JetAlgebra M) (k5Transition i k z q) =
        ft13JetFlipPi M (Ψ₂ z) q - algebraMap ℂ (JetAlgebra M) (k5FlipPi (k5Transition i j z) q) := fun z hz => by
      have htr_eq : ∀ x : P9Pt, k5Transition j k x = k5FlipPi x := fun x => by simp [k5Transition, h1, h2]
      have htr_z : k5Transition i k z = k5FlipPi (k5Transition i j z) := by rw [← hcoc_eq z hz, htr_eq]
      simp_rw [htr_eq]
      rw [jetTrunc_flipPi (hres4 z hz) q, htr_z]
    exact ⟨fun z hz => by dsimp only; rw [heq z hz]; exact (hPi q).1 z hz,
      ft13JetMemIdeal_congr hU (hPi q).2 fun z hz => (heq z hz).symm⟩
  · have hne2 : ∀ z ∈ U, k5Transition i j z 2 ≠ 0 := fun z hz => (hov₁ (hmaps hz)).2 h2
    have hres2 : ∀ z ∈ U, residue M (Ψ₂ z 2) ≠ 0 := fun z hz => by
      have hb := congrFun (hΨ₂.1 z hz) 2
      change residue M (Ψ₂ z 2) = k5Transition i j z 2 at hb
      rw [hb]; exact hne2 z hz
    obtain ⟨_, _, hK⟩ := ft13JetFlipKappa_preserves_dev hU htr_ana htr_norm hne2 hΨ₂.2
    intro q
    have heq : ∀ z ∈ U,
        jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q) -
          algebraMap ℂ (JetAlgebra M) (k5Transition i k z q) =
        ft13JetFlipKappa M (Ψ₂ z) q - algebraMap ℂ (JetAlgebra M) (k5FlipKappa (k5Transition i j z) q) := fun z hz => by
      have htr_eq : ∀ x : P9Pt, k5Transition j k x = k5FlipKappa x := fun x => by simp [k5Transition, h1, h2]
      have htr_z : k5Transition i k z = k5FlipKappa (k5Transition i j z) := by rw [← hcoc_eq z hz, htr_eq]
      simp_rw [htr_eq]
      rw [jetTrunc_flipKappa (hres2 z hz) q, htr_z]
    exact ⟨fun z hz => by dsimp only; rw [heq z hz]; exact (hK q).1 z hz,
      ft13JetMemIdeal_congr hU (hK q).2 fun z hz => (heq z hz).symm⟩
  · have hne2 : ∀ z ∈ U, k5Transition i j z 2 ≠ 0 := fun z hz => (hov₁ (hmaps hz)).2 h2
    have hne4 : ∀ z ∈ U, k5FlipKappa (k5Transition i j z) 4 ≠ 0 := fun z hz => (hov₁ (hmaps hz)).1 h1
    have hres2 : ∀ z ∈ U, residue M (Ψ₂ z 2) ≠ 0 := fun z hz => by
      have hb := congrFun (hΨ₂.1 z hz) 2
      change residue M (Ψ₂ z 2) = k5Transition i j z 2 at hb
      rw [hb]; exact hne2 z hz
    obtain ⟨hK_ana, hK_norm, hK⟩ := ft13JetFlipKappa_preserves_dev hU htr_ana htr_norm hne2 hΨ₂.2
    have hres4 : ∀ z ∈ U, residue M (ft13JetFlipKappa M (Ψ₂ z) 4) ≠ 0 := fun z hz => by
      have hb := (hK 4).1 z hz
      rw [map_sub, (residue M).commutes] at hb
      rw [sub_eq_zero.mp hb]; exact hne4 z hz
    obtain ⟨_, _, hPiK⟩ := ft13JetFlipPi_preserves_dev hU hK_ana hK_norm hne4 hK
    intro q
    have heq : ∀ z ∈ U,
        jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q) -
          algebraMap ℂ (JetAlgebra M) (k5Transition i k z q) =
        ft13JetFlipPi M (ft13JetFlipKappa M (Ψ₂ z)) q -
          algebraMap ℂ (JetAlgebra M) (k5FlipPi (k5FlipKappa (k5Transition i j z)) q) := fun z hz => by
      have htr_eq : ∀ x : P9Pt, k5Transition j k x = k5FlipPi (k5FlipKappa x) := fun x => by
        simp [k5Transition, h1, h2]
      have htr_z : k5Transition i k z = k5FlipPi (k5FlipKappa (k5Transition i j z)) := by
        rw [← hcoc_eq z hz, htr_eq]
      simp_rw [htr_eq]
      let X : ℂ → P9Pt := fun ε s => jetLift M (Ψ₂ z s) ε
      let Y : ℂ → P9Pt := fun ε => k5FlipKappa (X ε)
      let Y' : ℂ → P9Pt := fun ε s => jetLift M (ft13JetFlipKappa M (Ψ₂ z) s) ε
      have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M (Ψ₂ z)
      have hX0 : X 0 = k5Transition i j z := (funext fun s => jetLift_zero_is_residue M (Ψ₂ z s)).trans (hΨ₂.1 z hz)
      have hY_ana : AnalyticAt ℂ Y 0 := by
        refine analyticAt_pi_iff.mpr fun d => ?_
        have hq_ana : ∀ s, AnalyticAt ℂ (fun ε => X ε s) 0 := fun s => (analyticAt_pi_iff.mp hX_ana) s
        have h20 : X 0 2 ≠ 0 := by rw [hX0]; exact hne2 z hz
        fin_cases d
        · exact hq_ana 1
        · exact hq_ana 0
        · exact (hq_ana 2).inv h20
        · exact (hq_ana 3).div (hq_ana 2) h20
        · exact hq_ana 4
      have hY'_ana : AnalyticAt ℂ Y' 0 := contactPointCurve_analytic M (ft13JetFlipKappa M (Ψ₂ z))
      have htrunc_Y : jetTruncVec M Y = jetTruncVec M Y' := by
        funext s
        change jetTrunc M (fun ε => k5FlipKappa (X ε) s) = jetTrunc M (jetLift M (ft13JetFlipKappa M (Ψ₂ z) s))
        rw [jetTrunc_flipKappa (hres2 z hz) s, C_6_jet_trunc_lift]
      have hY0 : Y 0 = k5FlipKappa (k5Transition i j z) := by rw [← hX0]
      have hPi_ana : AnalyticAt ℂ (fun p : ℂ × P9Pt => k5FlipPi p.2 q) (0, Y 0) := by
        have h40 : Y 0 4 ≠ 0 := by rw [hY0]; exact hne4 z hz
        have hp : ∀ s : Fin 5, AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2 s) (0, Y 0) := fun s =>
          ((ContinuousLinearMap.proj s : P9Pt →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ ℂ P9Pt)).analyticAt (0, Y 0)
        fin_cases q
        · exact (hp 0).div (hp 4) h40
        · exact (hp 1).div (hp 4) h40
        · exact hp 2
        · exact (((hp 0).add ((hp 2).mul (hp 1))).add ((hp 4).mul (hp 3))).neg
        · exact (hp 4).inv h40
      have hinner := C_6_jet_multivariate_comp_inner (Fin 5) M (fun p : ℂ × P9Pt => k5FlipPi p.2 q)
        Y Y' hY_ana hY'_ana hPi_ana htrunc_Y
      rw [hinner, jetTrunc_flipPi (hres4 z hz) q, htr_z]
    exact ⟨fun z hz => by dsimp only; rw [heq z hz]; exact (hPiK q).1 z hz,
      ft13JetMemIdeal_congr hU (hPiK q).2 fun z hz => (heq z hz).symm⟩

private theorem ft13_normalCubic_comp_split_pt [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {j k : K5Chart} {V : Set P9Pt}
    (hV : IsOpen V) (hov₁ : V ⊆ k5Overlap j k)
    (Ψ₁ D₁ : P9Pt → Fin 5 → JetAlgebra M)
    (hD₁_hol : ∀ d, JetHolomorphicOn M (fun y => D₁ y d) V)
    (q : Fin 5)
    (hD₁_eq : ∀ y, Ψ₁ y q = algebraMap ℂ (JetAlgebra M) (k5Transition j k y q) + D₁ y q)
    (y : Fin 5 → JetAlgebra M) (hyV : stagePointJetBody M y ∈ V) :
    stagePointJetEval M Ψ₁ y q =
      jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (y s) ε) q) +
      jetTrunc M (fun ε => jetLift M (D₁ (fun s => jetLift M (y s) ε) q) ε) := by
  let X : ℂ → P9Pt := fun ε s => jetLift M (y s) ε
  have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M y
  have hX0 : X 0 = stagePointJetBody M y := funext fun s => jetLift_zero_is_residue M (y s)
  have hflat_ana : AnalyticAt ℂ (fun ε => k5Transition j k (X ε) q) 0 := by
    have htr_V := (k5Transition_normal_mem_one j k hV hov₁).1
    exact ((analyticAt_pi_iff.mp (htr_V _ hyV)) q).comp_of_eq hX_ana hX0
  have hD₁_ana : AnalyticAt ℂ (fun ε => jetLift M (D₁ (X ε) q) ε) 0 := by
    have hfp := finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M D₁ hV
      hD₁_hol _ hyV 0
    exact ((analyticAt_pi_iff.mp hfp) q).comp_of_eq (analyticAt_id.prod hX_ana) (Prod.ext rfl hX0)
  have hfun : (fun ε => jetLift M (Ψ₁ (X ε) q) ε) =
      fun ε => k5Transition j k (X ε) q + jetLift M (D₁ (X ε) q) ε := by
    funext ε
    rw [hD₁_eq (X ε), jetLift_add_cubic, contactJetLift_constant C_5_jet_coeff_basic]
  change jetTrunc M (fun ε => jetLift M (Ψ₁ (X ε) q) ε) = _
  rw [hfun, (C_6_jet_trunc_ring_hom M _ _ hflat_ana hD₁_ana).1]

private theorem ft13_normalCubic_comp_coord [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {i j k : K5Chart} {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V) (hov₁ : V ⊆ k5Overlap j k) (hov₂ : U ⊆ k5Overlap i j)
    (hmaps : MapsTo (k5Transition i j) U V)
    {Ψ₁ Ψ₂ : P9Pt → Fin 5 → JetAlgebra M}
    (hΨ₁ : FT13HasNormalCubicDeviation M Ψ₁ j k V)
    (hΨ₂ : FT13HasNormalCubicDeviation M Ψ₂ i j U) (q : Fin 5) :
    FT13JetDevMemIdeal M U (ft13NormalDeg q)
      (fun z => generationPointComp M Ψ₁ Ψ₂ z q -
        algebraMap ℂ (JetAlgebra M) (k5Transition i k z q)) := by
  obtain ⟨hΨ₂_hol, hΨ₂_norm⟩ := ft13_normalCubic_hol_and_norm hU hov₂ hΨ₂
  have hΨ₂_maps : ∀ z ∈ U, stagePointJetBody M (Ψ₂ z) ∈ V := fun z hz => by
    rw [hΨ₂.1 z hz]; exact hmaps hz
  have hflat_q := ft13_normalCubic_comp_flat hU hov₁ hov₂ hmaps hΨ₂ q
  have hB_q := ft13_jetComp_dev_mem_ideal hU hV hΨ₂_hol hΨ₂_maps hΨ₂_norm (hΨ₁.2 q)
  have hD₁_hol : ∀ d, JetHolomorphicOn M
      (fun y => Ψ₁ y d - algebraMap ℂ (JetAlgebra M) (k5Transition j k y d)) V := fun d =>
    ft13JetMemIdeal_hol hV (hΨ₁.2 d).2
  have heq : ∀ z ∈ U,
      generationPointComp M Ψ₁ Ψ₂ z q - algebraMap ℂ (JetAlgebra M) (k5Transition i k z q) =
        (jetTrunc M (fun ε => k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q) -
          algebraMap ℂ (JetAlgebra M) (k5Transition i k z q)) +
        jetTrunc M (fun ε => jetLift M
          (Ψ₁ (fun s => jetLift M (Ψ₂ z s) ε) q -
            algebraMap ℂ (JetAlgebra M) (k5Transition j k (fun s => jetLift M (Ψ₂ z s) ε) q)) ε) := by
    intro z hz
    have hsp := ft13_normalCubic_comp_split_pt hV hov₁ Ψ₁
      (fun y d => Ψ₁ y d - algebraMap ℂ (JetAlgebra M) (k5Transition j k y d))
      hD₁_hol q (fun y => by rw [add_comm, sub_add_cancel]) (Ψ₂ z) (hΨ₂_maps z hz)
    change stagePointJetEval M Ψ₁ (Ψ₂ z) q - _ = _
    rw [hsp]
    ring
  exact ⟨fun z hz => by dsimp only; rw [heq z hz, map_add, hflat_q.1 z hz, hB_q.1 z hz, add_zero],
    ft13JetMemIdeal_congr hU (ft13JetMemIdeal_add hU hflat_q.2 hB_q.2)
      fun z hz => (heq z hz).symm⟩

private theorem ft13_normalCubic_comp [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] {M : ℕ} {i j k : K5Chart} {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V) (hov₁ : V ⊆ k5Overlap j k) (hov₂ : U ⊆ k5Overlap i j)
    (hmaps : MapsTo (k5Transition i j) U V)
    {Ψ₁ Ψ₂ : P9Pt → Fin 5 → JetAlgebra M}
    (hΨ₁ : FT13HasNormalCubicDeviation M Ψ₁ j k V)
    (hΨ₂ : FT13HasNormalCubicDeviation M Ψ₂ i j U) :
    FT13HasNormalCubicDeviation M (generationPointComp M Ψ₁ Ψ₂) i k U :=
  ⟨fun z hz => by
    rw [ft13_generationPointComp_body, hΨ₂.1 z hz, hΨ₁.1 _ (hmaps hz)]
    exact (C_5_flat_charts_cocycle.2.2.1 i j k z (hov₂ hz) (hov₁ (hmaps hz))).2.1,
   fun q => ft13_normalCubic_comp_coord hU hV hov₁ hov₂ hmaps hΨ₁ hΨ₂ q⟩

private theorem fderiv_k5FlipKappa_apply {y : P9Pt} (hy2 : y 2 ≠ 0) (u : P9Pt) :
    fderiv ℂ k5FlipKappa y u =
      ![u 1, u 0, -(y 2 ^ 2)⁻¹ * u 2, (y 2)⁻¹ * u 3 - y 3 * (y 2 ^ 2)⁻¹ * u 2, u 4] := by
  have hp : ∀ q : Fin 5, HasFDerivAt (fun x : P9Pt => x q) (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) y :=
    fun q => (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have h2inv : HasFDerivAt (fun x : P9Pt => (x 2)⁻¹)
      (-(y 2 ^ 2)⁻¹ • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ)) y := by
    have h1 := (hasDerivAt_inv hy2).hasFDerivAt.comp y (hp 2)
    have hdiff : DifferentiableAt ℂ (fun x : P9Pt => (x 2)⁻¹) y := h1.differentiableAt
    have hfd : fderiv ℂ (fun x : P9Pt => (x 2)⁻¹) y =
        -(y 2 ^ 2)⁻¹ • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) := by
      change fderiv ℂ (Inv.inv ∘ fun x : P9Pt => x 2) y = _
      rw [h1.fderiv]
      ext v
      simp
      ring
    rw [← hfd]
    exact hdiff.hasFDerivAt
  have h32 : HasFDerivAt (fun x : P9Pt => x 3 / x 2)
      (y 3 • (-(y 2 ^ 2)⁻¹ • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ)) +
        (y 2)⁻¹ • (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ)) y := by
    have hrew : (fun x : P9Pt => x 3 / x 2) = fun x => x 3 * (x 2)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [hrew]
    exact (hp 3).mul h2inv
  let L : Fin 5 → P9Pt →L[ℂ] ℂ :=
    ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0,
      -(y 2 ^ 2)⁻¹ • ContinuousLinearMap.proj 2,
      y 3 • (-(y 2 ^ 2)⁻¹ • ContinuousLinearMap.proj 2) + (y 2)⁻¹ • ContinuousLinearMap.proj 3,
      ContinuousLinearMap.proj 4]
  have hfd : HasFDerivAt k5FlipKappa (ContinuousLinearMap.pi L) y := by
    refine hasFDerivAt_pi.mpr fun q => ?_
    fin_cases q
    · exact hp 1
    · exact hp 0
    · exact h2inv
    · exact h32
    · exact hp 4
  rw [hfd.fderiv]
  funext q
  fin_cases q
  · simp [L, ContinuousLinearMap.pi_apply]
  · simp [L, ContinuousLinearMap.pi_apply]
  · simp [L, ContinuousLinearMap.pi_apply]
  · simp [L, ContinuousLinearMap.pi_apply]; ring
  · simp [L, ContinuousLinearMap.pi_apply]

private theorem fderiv_k5FlipPi_apply {y : P9Pt} (hy4 : y 4 ≠ 0) (u : P9Pt) :
    fderiv ℂ k5FlipPi y u =
      ![(y 4)⁻¹ * u 0 - y 0 * (y 4 ^ 2)⁻¹ * u 4,
        (y 4)⁻¹ * u 1 - y 1 * (y 4 ^ 2)⁻¹ * u 4,
        u 2,
        -(u 0 + y 2 * u 1 + y 1 * u 2 + y 4 * u 3 + y 3 * u 4),
        -(y 4 ^ 2)⁻¹ * u 4] := by
  have hp : ∀ q : Fin 5, HasFDerivAt (fun x : P9Pt => x q) (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) y :=
    fun q => (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have h4inv : HasFDerivAt (fun x : P9Pt => (x 4)⁻¹)
      (-(y 4 ^ 2)⁻¹ • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) y := by
    have h1 := (hasDerivAt_inv hy4).hasFDerivAt.comp y (hp 4)
    have hdiff : DifferentiableAt ℂ (fun x : P9Pt => (x 4)⁻¹) y := h1.differentiableAt
    have hfd : fderiv ℂ (fun x : P9Pt => (x 4)⁻¹) y =
        -(y 4 ^ 2)⁻¹ • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) := by
      change fderiv ℂ (Inv.inv ∘ fun x : P9Pt => x 4) y = _
      rw [h1.fderiv]
      ext v
      simp
      ring
    rw [← hfd]
    exact hdiff.hasFDerivAt
  have h04 : HasFDerivAt (fun x : P9Pt => x 0 / x 4)
      (y 0 • (-(y 4 ^ 2)⁻¹ • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) +
        (y 4)⁻¹ • (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ)) y := by
    have hrew : (fun x : P9Pt => x 0 / x 4) = fun x => x 0 * (x 4)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [hrew]; exact (hp 0).mul h4inv
  have h14 : HasFDerivAt (fun x : P9Pt => x 1 / x 4)
      (y 1 • (-(y 4 ^ 2)⁻¹ • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) +
        (y 4)⁻¹ • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)) y := by
    have hrew : (fun x : P9Pt => x 1 / x 4) = fun x => x 1 * (x 4)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [hrew]; exact (hp 1).mul h4inv
  have h3p : HasFDerivAt (fun x : P9Pt => -(x 0 + x 2 * x 1 + x 4 * x 3))
      (-((ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) +
        (y 2 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) + y 1 • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ)) +
        (y 4 • (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) + y 3 • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)))) y :=
    (((hp 0).add ((hp 2).mul (hp 1))).add ((hp 4).mul (hp 3))).neg
  let L : Fin 5 → P9Pt →L[ℂ] ℂ :=
    ![y 0 • (-(y 4 ^ 2)⁻¹ • ContinuousLinearMap.proj 4) + (y 4)⁻¹ • ContinuousLinearMap.proj 0,
      y 1 • (-(y 4 ^ 2)⁻¹ • ContinuousLinearMap.proj 4) + (y 4)⁻¹ • ContinuousLinearMap.proj 1,
      ContinuousLinearMap.proj 2,
      -(ContinuousLinearMap.proj 0 +
        (y 2 • ContinuousLinearMap.proj 1 + y 1 • ContinuousLinearMap.proj 2) +
        (y 4 • ContinuousLinearMap.proj 3 + y 3 • ContinuousLinearMap.proj 4)),
      -(y 4 ^ 2)⁻¹ • ContinuousLinearMap.proj 4]
  have hfd : HasFDerivAt k5FlipPi (ContinuousLinearMap.pi L) y := by
    refine hasFDerivAt_pi.mpr fun q => ?_
    fin_cases q
    · exact h04
    · exact h14
    · exact hp 2
    · exact h3p
    · exact h4inv
  rw [hfd.fderiv]
  funext q
  fin_cases q
  · simp [L, ContinuousLinearMap.pi_apply]; ring
  · simp [L, ContinuousLinearMap.pi_apply]; ring
  · simp [L, ContinuousLinearMap.pi_apply]
  · simp [L, ContinuousLinearMap.pi_apply]; ring
  · simp [L, ContinuousLinearMap.pi_apply]

private theorem fderiv_k5Transition_preserves_normalDeg [FT13ZeroLiftCubicHyp T_5_ideal_calculus] {j i : K5Chart} {V : Set P9Pt}
    (hV : IsOpen V) (hov : V ⊆ k5Overlap j i) {u : P9Pt → P9Pt}
    (hu : ∀ q : Fin 5, (fun w => u w q) ∈ k5Ideal V (ft13NormalDeg q)) :
    ∀ q : Fin 5, (fun w => fderiv ℂ (k5Transition j i) w (u w) q) ∈ k5Ideal V (ft13NormalDeg q) := by
  have hK : ∀ (y v : P9Pt → P9Pt), AnalyticOnNhd ℂ y V →
      (∀ q ∈ k5NormalIdx, (fun w => y w q) ∈ k5Ideal V 1) → (∀ w ∈ V, y w 2 ≠ 0) →
      (∀ q : Fin 5, (fun w => v w q) ∈ k5Ideal V (ft13NormalDeg q)) →
      ∀ q : Fin 5, (fun w => fderiv ℂ k5FlipKappa (y w) (v w) q) ∈ k5Ideal V (ft13NormalDeg q) := by
    intro y v hy_ana hy_norm hy2 hv q
    have hy_q : ∀ s, AnalyticOnNhd ℂ (fun w => y w s) V := fun s w hw => (analyticAt_pi_iff.mp (hy_ana w hw)) s
    have hinv2 : (fun w => (y w 2)⁻¹) ∈ k5Ideal V 0 :=
      (k5Ideal_zero_iff hV _).mpr fun w hw => (hy_q 2 w hw).inv (hy2 w hw)
    have hinv2sq : (fun w => (y w 2 ^ 2)⁻¹) ∈ k5Ideal V 0 :=
      (k5Ideal_zero_iff hV _).mpr fun w hw => ((hy_q 2 w hw).pow 2).inv (pow_ne_zero 2 (hy2 w hw))
    have hrew : ∀ w ∈ V, fderiv ℂ k5FlipKappa (y w) (v w) q =
        ![v w 1, v w 0, -(y w 2 ^ 2)⁻¹ * v w 2,
          (y w 2)⁻¹ * v w 3 - y w 3 * (y w 2 ^ 2)⁻¹ * v w 2, v w 4] q :=
      fun w hw => congrFun (fderiv_k5FlipKappa_apply (hy2 w hw) (v w)) q
    refine k5Ideal_congr hV ?_ fun w hw => (hrew w hw).symm
    fin_cases q
    · simpa [ft13NormalDeg, k5NormalIdx] using hv 1
    · simpa [ft13NormalDeg, k5NormalIdx] using hv 0
    · change (fun w => -(y w 2 ^ 2)⁻¹ * v w 2) ∈ k5Ideal V 2
      have h2 : (fun w => v w 2) ∈ k5Ideal V 2 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 2
      simpa only [zero_add] using k5Ideal_mul hV (k5Ideal_neg hV hinv2sq) h2
    · change (fun w => (y w 2)⁻¹ * v w 3 - y w 3 * (y w 2 ^ 2)⁻¹ * v w 2) ∈ k5Ideal V 3
      have h3 : (fun w => v w 3) ∈ k5Ideal V 3 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 3
      have h2 : (fun w => v w 2) ∈ k5Ideal V 2 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 2
      have t1 : (fun w => (y w 2)⁻¹ * v w 3) ∈ k5Ideal V 3 := by
        simpa only [zero_add] using k5Ideal_mul hV hinv2 h3
      have t2a : (fun w => y w 3 * (y w 2 ^ 2)⁻¹) ∈ k5Ideal V 1 := by
        simpa only [add_zero] using k5Ideal_mul hV (hy_norm 3 (by decide)) hinv2sq
      have t2 : (fun w => y w 3 * (y w 2 ^ 2)⁻¹ * v w 2) ∈ k5Ideal V 3 :=
        k5Ideal_mul hV t2a h2
      exact k5Ideal_sub hV t1 t2
    · simpa [ft13NormalDeg, k5NormalIdx] using hv 4
  have hP : ∀ (y v : P9Pt → P9Pt), AnalyticOnNhd ℂ y V →
      (∀ q ∈ k5NormalIdx, (fun w => y w q) ∈ k5Ideal V 1) → (∀ w ∈ V, y w 4 ≠ 0) →
      (∀ q : Fin 5, (fun w => v w q) ∈ k5Ideal V (ft13NormalDeg q)) →
      ∀ q : Fin 5, (fun w => fderiv ℂ k5FlipPi (y w) (v w) q) ∈ k5Ideal V (ft13NormalDeg q) := by
    intro y v hy_ana hy_norm hy4 hv q
    have hy_q : ∀ s, AnalyticOnNhd ℂ (fun w => y w s) V := fun s w hw => (analyticAt_pi_iff.mp (hy_ana w hw)) s
    have hinv4 : (fun w => (y w 4)⁻¹) ∈ k5Ideal V 0 :=
      (k5Ideal_zero_iff hV _).mpr fun w hw => (hy_q 4 w hw).inv (hy4 w hw)
    have hinv4sq : (fun w => (y w 4 ^ 2)⁻¹) ∈ k5Ideal V 0 :=
      (k5Ideal_zero_iff hV _).mpr fun w hw => ((hy_q 4 w hw).pow 2).inv (pow_ne_zero 2 (hy4 w hw))
    have hrew : ∀ w ∈ V, fderiv ℂ k5FlipPi (y w) (v w) q =
        ![(y w 4)⁻¹ * v w 0 - y w 0 * (y w 4 ^ 2)⁻¹ * v w 4,
          (y w 4)⁻¹ * v w 1 - y w 1 * (y w 4 ^ 2)⁻¹ * v w 4,
          v w 2,
          -(v w 0 + y w 2 * v w 1 + y w 1 * v w 2 + y w 4 * v w 3 + y w 3 * v w 4),
          -(y w 4 ^ 2)⁻¹ * v w 4] q :=
      fun w hw => congrFun (fderiv_k5FlipPi_apply (hy4 w hw) (v w)) q
    refine k5Ideal_congr hV ?_ fun w hw => (hrew w hw).symm
    have hv0 : (fun w => v w 0) ∈ k5Ideal V 3 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 0
    have hv1 : (fun w => v w 1) ∈ k5Ideal V 3 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 1
    have hv2 : (fun w => v w 2) ∈ k5Ideal V 2 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 2
    have hv3 : (fun w => v w 3) ∈ k5Ideal V 3 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 3
    have hv4 : (fun w => v w 4) ∈ k5Ideal V 2 := by simpa [ft13NormalDeg, k5NormalIdx] using hv 4
    fin_cases q
    · change (fun w => (y w 4)⁻¹ * v w 0 - y w 0 * (y w 4 ^ 2)⁻¹ * v w 4) ∈ k5Ideal V 3
      have t1 : (fun w => (y w 4)⁻¹ * v w 0) ∈ k5Ideal V 3 := by
        simpa only [zero_add] using k5Ideal_mul hV hinv4 hv0
      have t2a : (fun w => y w 0 * (y w 4 ^ 2)⁻¹) ∈ k5Ideal V 1 := by
        simpa only [add_zero] using k5Ideal_mul hV (hy_norm 0 (by decide)) hinv4sq
      exact k5Ideal_sub hV t1 (k5Ideal_mul hV t2a hv4)
    · change (fun w => (y w 4)⁻¹ * v w 1 - y w 1 * (y w 4 ^ 2)⁻¹ * v w 4) ∈ k5Ideal V 3
      have t1 : (fun w => (y w 4)⁻¹ * v w 1) ∈ k5Ideal V 3 := by
        simpa only [zero_add] using k5Ideal_mul hV hinv4 hv1
      have t2a : (fun w => y w 1 * (y w 4 ^ 2)⁻¹) ∈ k5Ideal V 1 := by
        simpa only [add_zero] using k5Ideal_mul hV (hy_norm 1 (by decide)) hinv4sq
      exact k5Ideal_sub hV t1 (k5Ideal_mul hV t2a hv4)
    · simpa [ft13NormalDeg, k5NormalIdx] using hv2
    · change (fun w => -(v w 0 + y w 2 * v w 1 + y w 1 * v w 2 + y w 4 * v w 3 + y w 3 * v w 4)) ∈ k5Ideal V 3
      have t1 : (fun w => y w 2 * v w 1) ∈ k5Ideal V 3 := by
        simpa only [zero_add] using k5Ideal_mul hV ((k5Ideal_zero_iff hV _).mpr (hy_q 2)) hv1
      have t2 : (fun w => y w 1 * v w 2) ∈ k5Ideal V 3 :=
        k5Ideal_mul hV (hy_norm 1 (by decide)) hv2
      have t3 : (fun w => y w 4 * v w 3) ∈ k5Ideal V 3 := by
        simpa only [zero_add] using k5Ideal_mul hV ((k5Ideal_zero_iff hV _).mpr (hy_q 4)) hv3
      have t4 : (fun w => y w 3 * v w 4) ∈ k5Ideal V 3 :=
        k5Ideal_mul hV (hy_norm 3 (by decide)) hv4
      exact k5Ideal_neg hV
        (k5Ideal_add hV (k5Ideal_add hV (k5Ideal_add hV (k5Ideal_add hV hv0 t1) t2) t3) t4)
    · change (fun w => -(y w 4 ^ 2)⁻¹ * v w 4) ∈ k5Ideal V 2
      simpa only [zero_add] using k5Ideal_mul hV (k5Ideal_neg hV hinv4sq) hv4
  have hid_ana : AnalyticOnNhd ℂ (fun w : P9Pt => w) V := fun _ _ => analyticAt_id
  have hid_norm : ∀ q ∈ k5NormalIdx, (fun w : P9Pt => w q) ∈ k5Ideal V 1 := fun q hq =>
    k5Ideal_coord_one hV hq
  intro q
  by_cases h2 : j.2 = i.2 <;> by_cases h1 : j.1 = i.1
  · have htr : k5Transition j i = fun w => w := funext fun w => by simp [k5Transition, h1, h2]
    rw [htr]
    exact k5Ideal_congr hV (hu q) fun w _ => by rw [fderiv_fun_id]; rfl
  · have htr : k5Transition j i = k5FlipPi := funext fun w => by simp [k5Transition, h1, h2]
    rw [htr]
    exact hP (fun w => w) u hid_ana hid_norm (fun w hw => (hov hw).1 h1) hu q
  · have htr : k5Transition j i = k5FlipKappa := funext fun w => by simp [k5Transition, h1, h2]
    rw [htr]
    exact hK (fun w => w) u hid_ana hid_norm (fun w hw => (hov hw).2 h2) hu q
  · have htr : k5Transition j i = k5FlipPi ∘ k5FlipKappa := funext fun w => by simp [k5Transition, h1, h2]
    have hK_ana : AnalyticOnNhd ℂ k5FlipKappa V := fun w hw => by
      refine analyticAt_pi_iff.mpr fun d => ?_
      have hne2 := (hov hw).2 h2
      fin_cases d
      · exact (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ).analyticAt w
      · exact (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ).analyticAt w
      · exact ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).analyticAt w).inv hne2
      · exact ((ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).analyticAt w).div
          ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).analyticAt w) hne2
      · exact (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ).analyticAt w
    have hK_norm : ∀ s ∈ k5NormalIdx, (fun w => k5FlipKappa w s) ∈ k5Ideal V 1 := by
      have hinv2 : (fun w : P9Pt => (w 2)⁻¹) ∈ k5Ideal V 0 :=
        (k5Ideal_zero_iff hV _).mpr fun w hw =>
          ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).analyticAt w).inv ((hov hw).2 h2)
      intro s hs
      fin_cases s
      · exact k5Ideal_coord_one hV (by decide)
      · exact k5Ideal_coord_one hV (by decide)
      · exact absurd hs (by decide)
      · exact k5Ideal_congr hV (k5Ideal_mul hV (k5Ideal_coord_one hV (q := 3) (by decide)) hinv2)
          fun w _ => (div_eq_mul_inv (w 3) (w 2)).symm
      · exact absurd hs (by decide)
    have hKu : ∀ s : Fin 5, (fun w => fderiv ℂ k5FlipKappa w (u w) s) ∈ k5Ideal V (ft13NormalDeg s) :=
      hK (fun w => w) u hid_ana hid_norm (fun w hw => (hov hw).2 h2) hu
    have hchain : ∀ w ∈ V, fderiv ℂ (k5Transition j i) w (u w) q =
        fderiv ℂ k5FlipPi (k5FlipKappa w) (fderiv ℂ k5FlipKappa w (u w)) q := by
      intro w hw
      have hdK : DifferentiableAt ℂ k5FlipKappa w := (hK_ana w hw).differentiableAt
      have hdP : DifferentiableAt ℂ k5FlipPi (k5FlipKappa w) := by
        have hne4 : k5FlipKappa w 4 ≠ 0 := (hov hw).1 h1
        have hp : ∀ s : Fin 5, AnalyticAt ℂ (fun x : P9Pt => x s) (k5FlipKappa w) := fun s =>
          (ContinuousLinearMap.proj s : P9Pt →L[ℂ] ℂ).analyticAt (k5FlipKappa w)
        refine differentiableAt_pi.mpr fun d => ?_
        fin_cases d
        · exact ((hp 0).div (hp 4) hne4).differentiableAt
        · exact ((hp 1).div (hp 4) hne4).differentiableAt
        · exact (hp 2).differentiableAt
        · exact ((((hp 0).add ((hp 2).mul (hp 1))).add ((hp 4).mul (hp 3))).neg).differentiableAt
        · exact ((hp 4).inv hne4).differentiableAt
      rw [htr, (hdP.hasFDerivAt.comp w hdK.hasFDerivAt).fderiv]
      rfl
    exact k5Ideal_congr hV
      (hP k5FlipKappa (fun w => fderiv ℂ k5FlipKappa w (u w)) hK_ana hK_norm
        (fun w hw => (hov hw).1 h1) hKu q)
      fun w hw => (hchain w hw).symm

private theorem ft13_normalCubic_inv [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate] [FT13ZeroLiftCubicHyp T_5_jet_lift] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftCubicHyp T_6_jet_trunc_eq_iff_congruent] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_6_jet_trunc_truncate] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] {M : ℕ} {i j : K5Chart} {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V) (hov_ij : U ⊆ k5Overlap i j) (hov_ji : V ⊆ k5Overlap j i)
    (_hmaps_ij : MapsTo (k5Transition i j) U V) (hmaps_ji : MapsTo (k5Transition j i) V U)
    {Φ Ψ : P9Pt → Fin 5 → JetAlgebra M}
    (hΦ : FT13HasNormalCubicDeviation M Φ i j U)
    (_hΨ_hol : ∀ q, JetHolomorphicOn M (fun w => Ψ w q) V)
    (hΨ_body : ∀ w ∈ V, stagePointJetBody M (Ψ w) = k5Transition j i w)
    (hinv : ∀ w ∈ V, ∀ q, generationPointComp M Φ Ψ w q = algebraMap ℂ (JetAlgebra M) (w q)) :
    FT13HasNormalCubicDeviation M Ψ j i V := by
  have hΨ_res : ∀ q, ∀ w ∈ V, residue M (Ψ w q - algebraMap ℂ (JetAlgebra M) (k5Transition j i w q)) = 0 := by
    intro q w hw
    rw [map_sub, (residue M).commutes]
    have hb := congrFun (hΨ_body w hw) q
    change residue M (Ψ w q) = k5Transition j i w q at hb
    rw [hb]
    simp
  have hind : ∀ k : ℕ, k ≤ M → ∀ r ≤ k, ∀ q : Fin 5,
      (fun w => jetCoeff M (Ψ w q - algebraMap ℂ (JetAlgebra M) (k5Transition j i w q)) r) ∈
        k5Ideal V (ft13NormalDeg q) := by
    intro k
    induction k with
    | zero =>
      intro _ r hr q
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      refine k5Ideal_congr hV (k5Ideal_zero_fun hV (ft13NormalDeg q)) fun w hw => ?_
      rw [jetCoeff_eq_residue_cubic, hΨ_res q w hw]
    | succ k ih =>
      intro hk1 r hr q
      by_cases hrk : r ≤ k
      · exact ih (Nat.le_of_succ_le hk1) r hrk q
      · have hr_eq : r = k + 1 := by omega
        subst hr_eq
        let Φ' : P9Pt → Fin 5 → JetAlgebra (k + 1) := fun z d => truncate hk1 (Φ z d)
        let Ψ' : P9Pt → Fin 5 → JetAlgebra (k + 1) := fun w d => truncate hk1 (Ψ w d)
        let Ψ_lo : P9Pt → Fin 5 → JetAlgebra (k + 1) := fun w d => jetCoeffLift k (restriction k (Ψ' w d))
        have hΦ'_nc : FT13HasNormalCubicDeviation (k + 1) Φ' i j U := by
          refine ⟨fun z hz => funext fun d => ?_, fun d => ⟨fun z hz => ?_, fun s hs => ?_⟩⟩
          · change residue (k + 1) (truncate hk1 (Φ z d)) = k5Transition i j z d
            rw [residue_truncate hk1]
            exact congrFun (hΦ.1 z hz) d
          · dsimp only
            rw [map_sub, residue_truncate hk1, (residue (k + 1)).commutes]
            have h0 := (hΦ.2 d).1 z hz
            rwa [map_sub, (residue M).commutes] at h0
          · have hrew : (fun z => jetCoeff (k + 1) (Φ' z d - algebraMap ℂ _ (k5Transition i j z d)) s) =
                fun z => jetCoeff M (Φ z d - algebraMap ℂ _ (k5Transition i j z d)) s := by
              funext z
              rw [jetCoeff_sub_cubic, jetCoeff_sub_cubic, C_5_jet_coeff_truncate (k + 1) M hk1 _ s,
                (C_5_jet_coeff_basic (k + 1)).2.2.2.1, (C_5_jet_coeff_basic M).2.2.2.1]
              simp only [hs, ↓reduceIte]
            rw [hrew]
            exact (hΦ.2 d).2 s (hs.trans hk1)
        have hΨlo_nc : FT13HasNormalCubicDeviation (k + 1) Ψ_lo j i V := by
          refine ⟨fun w hw => funext fun d => ?_, fun d => ⟨fun w hw => ?_, fun s hs => ?_⟩⟩
          · change residue (k + 1) (jetCoeffLift k (restriction k (Ψ' w d))) = k5Transition j i w d
            rw [← jetCoeff_eq_residue_cubic, (C_5_jet_lift k).2.1, jetCoeff_eq_residue_cubic,
              residue_truncate (Nat.le_succ k), residue_truncate hk1]
            exact congrFun (hΨ_body w hw) d
          · dsimp only
            rw [map_sub, (residue (k + 1)).commutes, ← jetCoeff_eq_residue_cubic,
              (C_5_jet_lift k).2.1, jetCoeff_eq_residue_cubic,
              residue_truncate (Nat.le_succ k), residue_truncate hk1]
            have hb := congrFun (hΨ_body w hw) d
            change residue M (Ψ w d) = k5Transition j i w d at hb
            rw [hb]
            simp
          · by_cases hsk : s ≤ k
            · have hrew : (fun w => jetCoeff (k + 1) (Ψ_lo w d - algebraMap ℂ _ (k5Transition j i w d)) s) =
                  fun w => jetCoeff M (Ψ w d - algebraMap ℂ _ (k5Transition j i w d)) s := by
                funext w
                have hsk1 : s ≤ k + 1 := hsk.trans (Nat.le_succ k)
                rw [jetCoeff_sub_cubic, jetCoeff_sub_cubic, (C_5_jet_lift k).2.1,
                  C_5_jet_coeff_truncate k (k + 1) (Nat.le_succ k) _ s,
                  C_5_jet_coeff_truncate (k + 1) M hk1 _ s,
                  (C_5_jet_coeff_basic (k + 1)).2.2.2.1, (C_5_jet_coeff_basic M).2.2.2.1]
                simp only [hsk, hsk1, ↓reduceIte]
              rw [hrew]
              exact ih (Nat.le_of_succ_le hk1) s hsk d
            · have hseq : s = k + 1 := by omega
              subst hseq
              have hrew : (fun w => jetCoeff (k + 1) (Ψ_lo w d - algebraMap ℂ _ (k5Transition j i w d)) (k + 1)) =
                  fun _ => 0 := by
                funext w
                rw [jetCoeff_sub_cubic, (C_5_jet_lift k).2.1,
                  (C_5_jet_coeff_basic k).2.2.1 _ (k + 1) (Nat.lt_succ_self k),
                  (C_5_jet_coeff_basic (k + 1)).2.2.2.1]
                simp only [Nat.succ_ne_zero, ↓reduceIte, sub_self]
              rw [hrew]
              exact k5Ideal_zero_fun hV (ft13NormalDeg d)
        let Ω := generationPointComp (k + 1) Φ' Ψ_lo
        have hΩ_nc : FT13HasNormalCubicDeviation (k + 1) Ω j j V :=
          ft13_normalCubic_comp hV hU hov_ij hov_ji hmaps_ji hΦ'_nc hΨlo_nc
        let e : P9Pt → P9Pt := fun w d => jetCoeff (k + 1) (Ω w d) (k + 1)
        have he_mem : ∀ d : Fin 5, (fun w => e w d) ∈ k5Ideal V (ft13NormalDeg d) := fun d => by
          have hrew : (fun w => e w d) =
              fun w => jetCoeff (k + 1) (Ω w d - algebraMap ℂ _ (k5Transition j j w d)) (k + 1) := by
            funext w
            rw [jetCoeff_sub_cubic, (C_5_jet_coeff_basic (k + 1)).2.2.2.1]
            simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
            rfl
          rw [hrew]
          exact (hΩ_nc.2 d).2 (k + 1) le_rfl
        let v : P9Pt → P9Pt := fun w d => jetCoeff M (Ψ w d) (k + 1)
        have hΦ'_hol : ∀ d, JetHolomorphicOn (k + 1) (fun z => Φ' z d) U :=
          (ft13_normalCubic_hol_and_norm hU hov_ij hΦ'_nc).1
        have hΦ_hol : ∀ d, JetHolomorphicOn M (fun z => Φ z d) U :=
          (ft13_normalCubic_hol_and_norm hU hov_ij hΦ).1
        have hinput := sec5HighestPointInputLaw_proof C_holo_osgood C_5_jet_coeff_basic
          C_6_jet_multivariate_comp_inner C_6_jet_trunc_lift C_6_jet_trunc_residue
          C_6_jet_trunc_truncate C_6_jet_trunc_ring_hom C_6_jet_trunc_eq_iff_congruent k
        have h1_hi : jetCoeff (k + 1) (highestGenerator k) (k + 1) = 1 := by
          simpa [highestGenerator] using (C_5_jet_coeff_basic (k + 1)).2.2.2.2.1 (k + 1) (k + 1) le_rfl
        have hv_eq : ∀ w ∈ V, v w = -fderiv ℂ (k5Transition j i) w (e w) := by
          intro w hw
          have hdiff_Ψ : ∀ d : Fin 5, Ψ' w d - Ψ_lo w d = v w d • highestGenerator k := by
            intro d
            have hrest_eq : restriction k (Ψ' w d) = restriction k (Ψ_lo w d) := by
              dsimp [Ψ_lo]; rw [(C_5_jet_lift k).1]
            have hmem : Ψ' w d - Ψ_lo w d ∈ highestIdeal k := by
              rw [← restriction_kernel]
              change restriction k (Ψ' w d - Ψ_lo w d) = 0
              rw [map_sub, hrest_eq, sub_self]
            obtain ⟨c, hc⟩ := (mem_highestIdeal_iff k (Ψ' w d - Ψ_lo w d)).mp hmem
            have hc_eq : c = v w d := by
              have h := congrArg (fun a => jetCoeff (k + 1) a (k + 1)) hc
              rw [(C_5_jet_coeff_basic (k + 1)).2.1, h1_hi, mul_one, jetCoeff_sub_cubic,
                (C_5_jet_lift k).2.1, (C_5_jet_coeff_basic k).2.2.1 _ (k + 1) (Nat.lt_succ_self k),
                sub_zero, C_5_jet_coeff_truncate (k + 1) M hk1 _ (k + 1)] at h
              simp only [le_refl, ↓reduceIte] at h
              exact h.symm
            rw [← hc_eq]; exact hc
          have hbody_Ψ' : stagePointJetBody (k + 1) (Ψ' w) = k5Transition j i w := by
            funext d; change residue (k + 1) (truncate hk1 (Ψ w d)) = _
            rw [residue_truncate hk1]; exact congrFun (hΨ_body w hw) d
          have hcomp_id : ∀ d : Fin 5, generationPointComp (k + 1) Φ' Ψ' w d =
              algebraMap ℂ (JetAlgebra (k + 1)) (w d) := fun d => by
            rw [← ft13_generationPointComp_truncate hk1 Φ Ψ hU hΦ_hol
              (by rw [hΨ_body w hw]; exact hmaps_ji hw) d, hinv w hw d, (truncate hk1).commutes]
          have hfwd : fderiv ℂ (k5Transition i j) (k5Transition j i w) (v w) = -e w := by
            funext d
            have hin := hinput Φ' U hU hΦ'_hol (Ψ' w) (Ψ_lo w) (v w)
              (hbody_Ψ'.symm ▸ hmaps_ji hw) hdiff_Ψ d
            change generationPointComp (k + 1) Φ' Ψ' w d - Ω w d = _ at hin
            rw [hcomp_id d, hbody_Ψ'] at hin
            have hrow : (fun z => residue (k + 1) (Φ' z d)) =ᶠ[𝓝 (k5Transition j i w)]
                fun z => k5Transition i j z d := by
              filter_upwards [hU.mem_nhds (hmaps_ji hw)] with z hz
              exact congrFun (hΦ'_nc.1 z hz) d
            rw [hrow.fderiv_eq (𝕜 := ℂ),
              fderiv_apply (C_5_flat_charts_contact.1 i j (k5Transition j i w) (hov_ij (hmaps_ji hw))).1] at hin
            have htop := congrArg (fun a => jetCoeff (k + 1) a (k + 1)) hin
            rw [jetCoeff_sub_cubic, (C_5_jet_coeff_basic (k + 1)).2.2.2.1,
              (C_5_jet_coeff_basic (k + 1)).2.1, h1_hi, mul_one] at htop
            simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub] at htop
            exact htop.symm
          have hback_id : (k5Transition j i ∘ k5Transition i j) =ᶠ[𝓝 (k5Transition j i w)] fun z => z := by
            filter_upwards [hU.mem_nhds (hmaps_ji hw)] with z hz
            exact (C_5_flat_charts_cocycle.2.1 i j z (hov_ij hz)).2
          have hd1 := (C_5_flat_charts_contact.1 i j (k5Transition j i w) (hov_ij (hmaps_ji hw))).1.hasFDerivAt
          have hd2 := (C_5_flat_charts_contact.1 j i w (hov_ji hw)).1.hasFDerivAt
          have htr_back : k5Transition i j (k5Transition j i w) = w :=
            (C_5_flat_charts_cocycle.2.1 j i w (hov_ji hw)).2
          have hchain := ((htr_back ▸ hd2).comp (k5Transition j i w) hd1).fderiv
          rw [hback_id.fderiv_eq (𝕜 := ℂ), fderiv_fun_id] at hchain
          have hact := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L (v w)) hchain.symm
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfwd, map_neg] at hact
          have htr_rw : fderiv ℂ (k5Transition j i) (k5Transition i j (k5Transition j i w)) =
              fderiv ℂ (k5Transition j i) w := by rw [htr_back]
          rw [htr_rw] at hact
          exact hact.symm
        have hrew : ∀ w ∈ V,
            jetCoeff M (Ψ w q - algebraMap ℂ (JetAlgebra M) (k5Transition j i w q)) (k + 1) =
              -fderiv ℂ (k5Transition j i) w (e w) q := fun w hw => by
          rw [jetCoeff_sub_cubic, (C_5_jet_coeff_basic M).2.2.2.1]
          simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
          exact congrFun (hv_eq w hw) q
        exact k5Ideal_congr hV
          (k5Ideal_neg hV (fderiv_k5Transition_preserves_normalDeg hV hov_ji he_mem q))
          fun w hw => (hrew w hw).symm
  exact ⟨hΨ_body, fun q => ⟨hΨ_res q, fun r hr => hind M le_rfl r hr q⟩⟩

private theorem ft13_zeroLift_normalCubic [FT13ZeroLiftCubicHyp T_5_1_contact_cubic_action_raises_normal_order] [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate] [FT13ZeroLiftCubicHyp T_5_jet_lift] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftCubicHyp T_6_jet_trunc_eq_iff_congruent] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_6_jet_trunc_truncate] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j)
    (i j : K5Chart) :
    FT13HasNormalCubicDeviation (N + 1) ((ft13ZeroLift P previous).point i j)
      i j (sec5TubeOverlap δ R i j) := by
  let U := ft13ZeroLift P previous
  let S := sec5TubeOverlap δ R
  have hS_open : ∀ a b, IsOpen (S a b) := fun a b =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ R a b
  have hS_maps : ∀ a b, MapsTo (k5Transition a b) (S a b) (S b a) := by
    intro a b z hz
    have hback := C_5_flat_charts_cocycle.2.1 a b z hz.2.1
    exact ⟨hz.2.2, hback.1, hback.2.symm ▸ hz.1⟩
  obtain ⟨hU_hol, _, hU_body, hU_inv, hU_ind, _⟩ :=
    ft13_zeroLift_props hP hPrev hInd hGauge hsub
  have hlog_cg : ∀ a b k, 1 ≤ k → k ≤ N + 1 → U.logCoeff a b k ∈ k5CubicGauge (S b a) := by
    intro a b k _ _
    by_cases hkn : k ≤ N
    · have hrew : U.logCoeff a b k = previous.logCoeff a b k := by
        funext z; simp only [U, ft13ZeroLift, ft13ZeroLog, hkn, ↓reduceIte]
      rw [hrew]
      exact k5Ideal_mono_set (hPrev.2.1 b a).1 (hS_open b a) (hsub b a) (hGauge a b k)
    · have hrew : U.logCoeff a b k = fun _ => 0 := by
        funext z; simp only [U, ft13ZeroLift, ft13ZeroLog, hkn, ↓reduceIte, Pi.zero_apply]
      rw [hrew]
      exact k5Ideal_zero_fun (hS_open b a) 3
  have hind_case : ∀ a b, P.independent a b → FT13HasNormalCubicDeviation (N + 1) (U.point a b) a b (S a b) := by
    intro a b hab
    have hnc := ft13_normalCubic_fromLog (N + 1) (U.logCoeff a b) a b
      (hS_open a b) (hS_open b a) (fun _ hz => hz.2.1) (hS_maps a b) (hlog_cg a b)
    exact ft13_normalCubic_congr (hS_open a b) hnc fun z hz q => (hU_ind a b hab z hz q).symm
  by_cases hij : i = j
  · subst hij
    refine ⟨hU_body i i, fun q => ?_⟩
    have h0 : ∀ z ∈ S i i, U.point i i z q - algebraMap ℂ (JetAlgebra (N + 1)) (k5Transition i i z q) = 0 := by
      intro z _
      have htr : k5Transition i i z = z := (C_5_flat_charts_cocycle.1 i z).2.1
      rw [htr]
      dsimp only [U, ft13ZeroLift]
      simp only [↓reduceIte, sub_self]
    exact ⟨fun z hz => by dsimp only; rw [h0 z hz, map_zero],
      ft13JetMemIdeal_congr (hS_open i i) (ft13JetMemIdeal_zero (hS_open i i) (ft13NormalDeg q))
        fun z hz => (h0 z hz).symm⟩
  · by_cases hpi : P.independent i j
    · exact hind_case i j hpi
    · have hpj : P.independent j i := not_not.mp ((hP.2.2.1 i j hij).not.mp hpi)
      exact ft13_normalCubic_inv (hS_open j i) (hS_open i j) (fun _ hz => hz.2.1) (fun _ hz => hz.2.1)
        (hS_maps j i) (hS_maps i j) (hind_case j i hpj) (hU_hol i j) (hU_body i j) (hU_inv i j)

private theorem ft13_zeroLift_defect_cubic_and_hol [FT13ZeroLiftCubicHyp T_5_1_contact_cubic_action_raises_normal_order] [FT13ZeroLiftCubicHyp T_5_1_contact_defect_cubic_of_normal_orders] [FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle] [FT13ZeroLiftCubicHyp T_5_flat_charts_contact] [FT13ZeroLiftCubicHyp T_5_ideal_calculus] [FT13ZeroLiftCubicHyp T_5_jet_coeff_basic] [FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate] [FT13ZeroLiftCubicHyp T_5_jet_lift] [FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftCubicHyp T_6_jet_trunc_eq_iff_congruent] [FT13ZeroLiftCubicHyp T_6_jet_trunc_lift] [FT13ZeroLiftCubicHyp T_6_jet_trunc_residue] [FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftCubicHyp T_6_jet_trunc_truncate] [FT13ZeroLiftCubicHyp T_holo_osgood] [FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j)
    (i j k : K5Chart) :
    let U := ft13ZeroLift P previous
    let S := sec5TubeOverlap δ R
    let W := S k i ∩ S k j ∩ (k5Transition k i) ⁻¹' (S i j)
    sec5TrialTripleHamiltonian N U i j k ∈ k5CubicGauge W ∧
    DifferentiableOn ℂ (sec5TrialTripleHamiltonian N U i j k) W := by
  intro U S W
  have hS_open : ∀ a b, IsOpen (S a b) := fun a b =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ R a b
  obtain ⟨hU_hol, _, hU_body, hU_inv, _, htriple_hi⟩ :=
    ft13_zeroLift_props hP hPrev hInd hGauge hsub
  have hnc := fun a b => ft13_zeroLift_normalCubic hP hPrev hInd hGauge hsub a b
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (k5Transition k i) (S k i) := fun p hp =>
      (C_5_flat_charts_contact.1 k i p hp.2.1).1.continuousAt.continuousWithinAt
    have h1 : IsOpen (S k i ∩ (k5Transition k i) ⁻¹' (S i j)) :=
      hcont.isOpen_inter_preimage (hS_open k i) (hS_open i j)
    have hrew : W = (S k i ∩ (k5Transition k i) ⁻¹' (S i j)) ∩ S k j := by
      ext p; simp only [W, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hrew]; exact h1.inter (hS_open k j)
  let W_src : Set P9Pt := S i j ∩ S i k ∩ (k5Transition i j) ⁻¹' (S j k)
  have hWsrc_open : IsOpen W_src := by
    have hcont : ContinuousOn (k5Transition i j) (S i j) := fun p hp =>
      (C_5_flat_charts_contact.1 i j p hp.2.1).1.continuousAt.continuousWithinAt
    have h1 : IsOpen (S i j ∩ (k5Transition i j) ⁻¹' (S j k)) :=
      hcont.isOpen_inter_preimage (hS_open i j) (hS_open j k)
    have hrew : W_src = (S i j ∩ (k5Transition i j) ⁻¹' (S j k)) ∩ S i k := by
      ext p; simp only [W_src, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hrew]; exact h1.inter (hS_open i k)
  have hW_to_src : MapsTo (k5Transition k i) W W_src := by
    intro w ⟨⟨hw_ki, hw_kj⟩, hw_ij⟩
    have hback_ki := C_5_flat_charts_cocycle.2.1 k i w hw_ki.2.1
    have hback_kj := C_5_flat_charts_cocycle.2.1 k j w hw_kj.2.1
    have hki_ik : k5Transition k i w ∈ S i k := ⟨hw_ki.2.2, hback_ki.1, hback_ki.2.symm ▸ hw_ki.1⟩
    have hcomp := (C_5_flat_charts_cocycle.2.2.1 k i j w hw_ki.2.1 hw_ij.2.1).2.1
    have hkj_jk : k5Transition k j w ∈ S j k := ⟨hw_kj.2.2, hback_kj.1, hback_kj.2.symm ▸ hw_kj.1⟩
    exact ⟨⟨hw_ij, hki_ik⟩, by change k5Transition i j (k5Transition k i w) ∈ S j k; rw [hcomp]; exact hkj_jk⟩
  let Ψ_12 := generationPointComp (N + 1) (U.point j k) (U.point i j)
  have hΨ12_hol : ∀ q, JetHolomorphicOn (N + 1) (fun y => Ψ_12 y q) W_src := fun q =>
    ft13_generationPointComp_hol (N + 1) (U.point j k) (U.point i j) hWsrc_open (hS_open j k)
      (fun d m => (hU_hol i j d m).mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (hU_hol j k) (fun y hy => by rw [hU_body i j y hy.1.1]; exact hy.2) q
  have hΨ12_nc : FT13HasNormalCubicDeviation (N + 1) Ψ_12 i k W_src :=
    ft13_normalCubic_comp hWsrc_open (hS_open j k) (fun _ hy => hy.2.1)
      (fun _ hy => hy.1.1.2.1) (fun _ hy => hy.2) (hnc j k)
      (ft13_normalCubic_mono (hS_open i j) hWsrc_open
        (Set.inter_subset_left.trans Set.inter_subset_left) (hnc i j))
  let T := generationPointComp (N + 1) Ψ_12 (U.point k i)
  have hT_nc : FT13HasNormalCubicDeviation (N + 1) T k k W :=
    ft13_normalCubic_comp hW_open hWsrc_open (fun _ hy => hy.1.2.2.1)
      (fun _ hw => hw.1.1.2.1) hW_to_src hΨ12_nc
      (ft13_normalCubic_mono (hS_open k i) hW_open
        (Set.inter_subset_left.trans Set.inter_subset_left) (hnc k i))
  let V : P9Pt → P9Pt := fun w => sec5TrialTripleDisplacement N U i j k (k5Transition k i w)
  have hT_eq : ∀ w ∈ W, ∀ q : Fin 5,
      T w q = algebraMap ℂ (JetAlgebra (N + 1)) (w q) + V w q • highestGenerator N := by
    intro w hw q
    have houter := sec5HighestPointOuterLaw_proof C_holo_osgood C_5_jet_coeff_basic
      C_6_jet_trunc_lift C_6_jet_trunc_residue C_6_jet_trunc_ring_hom N
    have hV0_diff : DifferentiableOn ℂ (fun y => sec5TrialTripleDisplacement N U i j k y q) W_src := by
      have hrew : (fun y => sec5TrialTripleDisplacement N U i j k y q) = fun y =>
          jetCoeff (N + 1) (Ψ_12 y q) (N + 1) - jetCoeff (N + 1) (U.point i k y q) (N + 1) :=
        funext fun y => jetCoeff_sub_cubic (N + 1) _ _ (N + 1)
      rw [hrew]
      exact (hΨ12_hol q (N + 1)).sub
        ((hU_hol i k q (N + 1)).mono (Set.inter_subset_left.trans Set.inter_subset_right))
    have hV0_ana : AnalyticAt ℂ (fun y => sec5TrialTripleDisplacement N U i j k y q)
        (stagePointJetBody (N + 1) (U.point k i w)) := by
      rw [hU_body k i w hw.1.1]
      exact C_holo_osgood P9Pt W_src _ hWsrc_open hV0_diff _ (hW_to_src hw)
    have ho := houter Ψ_12 (U.point i k) (fun y => sec5TrialTripleDisplacement N U i j k y)
      W_src hWsrc_open hΨ12_hol
      (fun d m => (hU_hol i k d m).mono (Set.inter_subset_left.trans Set.inter_subset_right))
      (U.point k i w) (by rw [hU_body k i w hw.1.1]; exact hW_to_src hw)
      (fun y hy d => htriple_hi i j k y hy.1.1 hy.1.2 hy.2 d) q hV0_ana
    rw [hU_body k i w hw.1.1] at ho
    have hinv_ik : stagePointJetEval (N + 1) (U.point i k) (U.point k i w) q =
        algebraMap ℂ (JetAlgebra (N + 1)) (w q) := hU_inv k i w hw.1.1 q
    change stagePointJetEval (N + 1) Ψ_12 (U.point k i w) q = _
    rw [← hinv_ik]
    exact eq_add_of_sub_eq' ho
  have h1_hi : jetCoeff (N + 1) (highestGenerator N) (N + 1) = 1 := by
    simpa [highestGenerator] using (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl
  have hV_mem : ∀ q : Fin 5, (fun w => V w q) ∈ k5Ideal W (ft13NormalDeg q) := fun q => by
    refine k5Ideal_congr hW_open ((hT_nc.2 q).2 (N + 1) le_rfl) fun w hw => ?_
    dsimp only
    have htr : k5Transition k k w = w := (C_5_flat_charts_cocycle.1 k w).2.1
    rw [htr, hT_eq w hw q, add_sub_cancel_left, (C_5_jet_coeff_basic (N + 1)).2.1, h1_hi, mul_one]
  have hV0 : (fun w => V w 0) ∈ k5Ideal W 3 := by simpa [ft13NormalDeg, k5NormalIdx] using hV_mem 0
  have hV1 : (fun w => V w 1) ∈ k5Ideal W 3 := by simpa [ft13NormalDeg, k5NormalIdx] using hV_mem 1
  have hV4 : (fun w => V w 4) ∈ k5Ideal W 2 := by simpa [ft13NormalDeg, k5NormalIdx] using hV_mem 4
  have hcg : sec5TrialTripleHamiltonian N U i j k ∈ k5CubicGauge W :=
    C_5_1_contact_defect_cubic_of_normal_orders hW_open V hV0 hV1 hV4
  refine ⟨hcg, ?_⟩
  exact ((k5Ideal_zero_iff hW_open _).mp (k5Ideal_mono_deg hW_open (by omega) hcg)).differentiableOn

@[expose] public section

theorem S_5_ft13_zero_lift_cubic_v1_v1
    (h_1 : T_5_1_contact_cubic_action_raises_normal_order)
    (h_2 : T_5_1_contact_defect_cubic_of_normal_orders)
    (h_3 : T_5_flat_charts_cocycle)
    (h_4 : T_5_flat_charts_contact)
    (h_5 : T_5_ideal_calculus)
    (h_6 : T_5_jet_coeff_basic)
    (h_7 : T_5_jet_coeff_truncate)
    (h_8 : T_5_jet_lift)
    (h_9 : T_6_amp_coeff_spatial_deriv)
    (h_10 : T_6_jet_coeff_trunc_formula)
    (h_11 : T_6_jet_multivariate_comp_inner)
    (h_12 : T_6_jet_multivariate_comp_vec)
    (h_13 : T_6_jet_trunc_eq_iff_congruent)
    (h_14 : T_6_jet_trunc_lift)
    (h_15 : T_6_jet_trunc_residue)
    (h_16 : T_6_jet_trunc_ring_hom)
    (h_17 : T_6_jet_trunc_truncate)
    (h_18 : T_holo_osgood)
    (h_19 : T_5_ft13_repair_gluing_v1)
    (h_20 : T_5_ft13_zero_lift_base_v1) :
    T_5_ft13_zero_lift_cubic_v1 := by
  have : FT13ZeroLiftCubicHyp T_5_1_contact_cubic_action_raises_normal_order := ⟨h_1⟩
  have : FT13ZeroLiftCubicHyp T_5_1_contact_defect_cubic_of_normal_orders := ⟨h_2⟩
  have : FT13ZeroLiftCubicHyp T_5_flat_charts_cocycle := ⟨h_3⟩
  have : FT13ZeroLiftCubicHyp T_5_flat_charts_contact := ⟨h_4⟩
  have : FT13ZeroLiftCubicHyp T_5_ideal_calculus := ⟨h_5⟩
  have : FT13ZeroLiftCubicHyp T_5_jet_coeff_basic := ⟨h_6⟩
  have : FT13ZeroLiftCubicHyp T_5_jet_coeff_truncate := ⟨h_7⟩
  have : FT13ZeroLiftCubicHyp T_5_jet_lift := ⟨h_8⟩
  have : FT13ZeroLiftCubicHyp T_6_amp_coeff_spatial_deriv := ⟨h_9⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_coeff_trunc_formula := ⟨h_10⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_inner := ⟨h_11⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_multivariate_comp_vec := ⟨h_12⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_trunc_eq_iff_congruent := ⟨h_13⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_trunc_lift := ⟨h_14⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_trunc_residue := ⟨h_15⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_trunc_ring_hom := ⟨h_16⟩
  have : FT13ZeroLiftCubicHyp T_6_jet_trunc_truncate := ⟨h_17⟩
  have : FT13ZeroLiftCubicHyp T_holo_osgood := ⟨h_18⟩
  have : FT13ZeroLiftCubicHyp T_5_ft13_repair_gluing_v1 := ⟨h_19⟩
  have : FT13ZeroLiftCubicHyp T_5_ft13_zero_lift_base_v1 := ⟨h_20⟩
  exact fun {N P} => ft13_zeroLift_defect_cubic_and_hol (N := N) (P := P)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
