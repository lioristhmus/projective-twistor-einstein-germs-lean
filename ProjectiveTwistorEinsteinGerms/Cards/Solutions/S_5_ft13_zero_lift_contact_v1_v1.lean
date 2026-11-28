module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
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

private class FT13ZeroLiftContactHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_flat_charts_cocycle [FT13ZeroLiftContactHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13ZeroLiftContactHyp.out
private abbrev C_5_flat_charts_contact [FT13ZeroLiftContactHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT13ZeroLiftContactHyp.out
private abbrev C_5_ideal_calculus [FT13ZeroLiftContactHyp T_5_ideal_calculus] : T_5_ideal_calculus := FT13ZeroLiftContactHyp.out
private abbrev C_5_jet_coeff_basic [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT13ZeroLiftContactHyp.out
private abbrev C_6_amp_coeff_spatial_deriv [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := FT13ZeroLiftContactHyp.out
private abbrev C_6_jet_coeff_trunc_formula [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := FT13ZeroLiftContactHyp.out
private abbrev C_6_jet_multivariate_comp_vec [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] : T_6_jet_multivariate_comp_vec := FT13ZeroLiftContactHyp.out
private abbrev C_6_jet_trunc_lift [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := FT13ZeroLiftContactHyp.out
private abbrev C_6_jet_trunc_residue [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := FT13ZeroLiftContactHyp.out
private abbrev C_6_jet_trunc_ring_hom [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := FT13ZeroLiftContactHyp.out
private abbrev C_holo_osgood [FT13ZeroLiftContactHyp T_holo_osgood] : T_holo_osgood := FT13ZeroLiftContactHyp.out
private theorem hamiltonianLogSlice_coeff [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N r : ℕ), r ≤ N → ∀ (c : ℕ → ℕ → ℂ),
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r =
        hamiltonianLogSlice N r c :=
  fun _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).1
private theorem generationLogAction_nilpotent [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (z : P9Pt),
    ((generationLogAction N h)^[N + 1]) f z = 0 :=
  fun _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.1
private theorem sec5TubeOverlap_open [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  fun _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem jetLift_zero_is_residue [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) (a : JetAlgebra N), jetLift N a 0 = residue N a :=
  (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.1
private theorem finiteProjectionPolynomial_analyticAt [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X}, IsOpen U →
    (∀ j, JetHolomorphicOn N (fun x => D x j) U) → ∀ (x : X), x ∈ U → ∀ (ε : ℂ),
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε, x) :=
  fun _ _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.1
private theorem contactJetLift_constant [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N : ℕ) (c t : ℂ),
    jetLift N (algebraMap ℂ (JetAlgebra N) c) t = c :=
  fun _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.1
private theorem contactPointEval_constant [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (_ : T_6_jet_trunc_lift)
    (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (z : P9Pt),
    stagePointJetEval N f (fun d => algebraMap ℂ (JetAlgebra N) (z d)) = f z :=
  fun _ _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.1
private theorem contactJetTrunc_congr [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) {f g : ℂ → ℂ}, f =ᶠ[𝓝 0] g → jetTrunc N f = jetTrunc N g :=
  (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem contactJetTrunc_sub [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_6_jet_trunc_ring_hom) (N : ℕ) {f g : ℂ → ℂ},
    AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g :=
  fun _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointOuterLaw_proof [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_trunc_lift) (_ : T_6_jet_trunc_residue)
    (_ : T_6_jet_trunc_ring_hom) (n : ℕ), Sec5HighestPointOuterLaw n :=
  fun _ _ _ _ _ => (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem appendixCCechMultiplierNonzero [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] :
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j → k5Multiplier i j z ≠ 0 :=
  (FT13ZeroLiftContactHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem ft13_generationPointComp_hol [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] :
    ∀ (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M) {U V : Set P9Pt},
    IsOpen U → IsOpen V →
    (∀ d, JetHolomorphicOn M (fun z => g z d) U) →
    (∀ d, JetHolomorphicOn M (fun w => f w d) V) →
    (∀ z ∈ U, stagePointJetBody M (g z) ∈ V) → ∀ (q : Fin 5),
    JetHolomorphicOn M (fun z => generationPointComp M f g z q) U :=
  (FT13ZeroLiftContactHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.2.1
private theorem ft13_zeroLift_props [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] :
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
  (FT13ZeroLiftContactHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.2.2.1

private theorem fderiv_pi_apply_coord {f : P9Pt → P9Pt} {z : P9Pt}
    (hf : DifferentiableAt ℂ f z) (v : P9Pt) (q : Fin 5) :
    fderiv ℂ f z v q = fderiv ℂ (fun w => f w q) z v :=
  (congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) (fderiv_apply hf q)).symm

private theorem jetCoeff_eq_residue [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (a : JetAlgebra M) :
    jetCoeff M a 0 = residue M a := by
  unfold jetCoeff
  rw [← jetLift_zero_is_residue M a, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem jetCoeff_sum {ι : Type*} (M k : ℕ) (s : Finset ι) (f : ι → JetAlgebra M) :
    jetCoeff M (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff M (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem jetCoeff_sub (M : ℕ) (a b : JetAlgebra M) (k : ℕ) :
    jetCoeff M (a - b) k = jetCoeff M a k - jetCoeff M b k := by
  simp only [jetCoeff, map_sub, Polynomial.coeff_sub]

private theorem jetCoeff_neg (M : ℕ) (a : JetAlgebra M) (k : ℕ) :
    jetCoeff M (-a) k = -jetCoeff M a k := by
  simp only [jetCoeff, map_neg, Polynomial.coeff_neg]

private theorem jetCoeff_zero (M k : ℕ) : jetCoeff M 0 k = 0 := by
  simp only [jetCoeff, map_zero, Polynomial.coeff_zero]

private theorem parameter_pow_eq_zero_of_gt (M m : ℕ) (hm : M < m) :
    parameter M ^ m = 0 := by
  have hsum : M + 1 + (m - (M + 1)) = m := by omega
  rw [← hsum, pow_add, parameter_pow_succ, zero_mul]

private theorem jet_eq_sum_coeff [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) :
    a = ∑ k ∈ Finset.range (M + 1), algebraMap ℂ (JetAlgebra M) (jetCoeff M a k) * parameter M ^ k := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [jetCoeff_sum]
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

private theorem jetLift_eq_sum [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ k ∈ Finset.range (M + 1), jetCoeff M a k * ε ^ k := by
  have hdeg : (coefficientPolynomial M a).natDegree ≤ M :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) ε

private theorem jetCoeff_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (a b : JetAlgebra M) {r : ℕ} (hr : r ≤ M) :
    jetCoeff M (a * b) r = ∑ i ∈ Finset.range (r + 1), jetCoeff M a i * jetCoeff M b (r - i) := by
  conv_lhs => rw [jet_eq_sum_coeff M a, jet_eq_sum_coeff M b]
  rw [Finset.sum_mul_sum, jetCoeff_sum]
  have hinner : ∀ i ∈ Finset.range (M + 1),
      jetCoeff M (∑ j ∈ Finset.range (M + 1),
        (algebraMap ℂ (JetAlgebra M) (jetCoeff M a i) * parameter M ^ i) *
        (algebraMap ℂ (JetAlgebra M) (jetCoeff M b j) * parameter M ^ j)) r =
      if i ≤ r then jetCoeff M a i * jetCoeff M b (r - i) else 0 := by
    intro i _
    rw [jetCoeff_sum]
    have hterm : ∀ j : ℕ,
        jetCoeff M ((algebraMap ℂ (JetAlgebra M) (jetCoeff M a i) * parameter M ^ i) *
          (algebraMap ℂ (JetAlgebra M) (jetCoeff M b j) * parameter M ^ j)) r =
        if r = i + j then jetCoeff M a i * jetCoeff M b j else 0 := by
      intro j
      have hrew : (algebraMap ℂ (JetAlgebra M) (jetCoeff M a i) * parameter M ^ i) *
          (algebraMap ℂ (JetAlgebra M) (jetCoeff M b j) * parameter M ^ j) =
          (jetCoeff M a i * jetCoeff M b j) • (parameter M ^ (i + j)) := by
        rw [Algebra.smul_def, map_mul, pow_add]
        ring
      rw [hrew, (C_5_jet_coeff_basic M).2.1]
      by_cases hij : i + j ≤ M
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 (i + j) r hij]
        split_ifs <;> ring
      · have hgt : M < i + j := Nat.lt_of_not_ge hij
        have hne : r ≠ i + j := by omega
        rw [parameter_pow_eq_zero_of_gt M (i + j) hgt, jetCoeff_zero, mul_zero]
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
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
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

private theorem exists_mul_parameter_of_residue_zero {M : ℕ} {a : JetAlgebra M}
    (ha : residue M a = 0) : ∃ u : JetAlgebra M, a = parameter M * u := by
  have hmem : a ∈ parameterIdeal M := by
    rw [← residue_kernel M]
    exact ha
  exact Ideal.mem_span_singleton.mp hmem

private theorem pow_succ_eq_zero_of_residue_zero {M : ℕ} {a : JetAlgebra M}
    (ha : residue M a = 0) : a ^ (M + 1) = 0 := by
  obtain ⟨u, rfl⟩ := exists_mul_parameter_of_residue_zero ha
  rw [mul_pow, parameter_pow_succ, zero_mul]

private theorem mul_pow_eq_zero_of_residue_zero {M : ℕ} {a b : JetAlgebra M}
    (ha : residue M a = 0) (hb : residue M b = 0) : a * b ^ M = 0 := by
  obtain ⟨u, rfl⟩ := exists_mul_parameter_of_residue_zero ha
  obtain ⟨v, rfl⟩ := exists_mul_parameter_of_residue_zero hb
  rw [mul_pow]
  have hpow : parameter M * u * (parameter M ^ M * v ^ M) = parameter M ^ (M + 1) * (u * v ^ M) := by
    rw [pow_succ']
    ring
  rw [hpow, parameter_pow_succ, zero_mul]

private theorem jetHolomorphicOn_add [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f g : E → JetAlgebra M}
    (hf : JetHolomorphicOn M f U) (hg : JetHolomorphicOn M g U) :
    JetHolomorphicOn M (fun x => f x + g x) U := by
  intro r
  have hrew : (fun x => jetCoeff M (f x + g x) r) = fun x => jetCoeff M (f x) r + jetCoeff M (g x) r :=
    funext fun x => (C_5_jet_coeff_basic M).1 (f x) (g x) r
  rw [hrew]
  exact (hf r).add (hg r)

private theorem jetHolomorphicOn_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f g : E → JetAlgebra M}
    (hf : JetHolomorphicOn M f U) (hg : JetHolomorphicOn M g U) :
    JetHolomorphicOn M (fun x => f x - g x) U := by
  intro r
  have hrew : (fun x => jetCoeff M (f x - g x) r) = fun x => jetCoeff M (f x) r - jetCoeff M (g x) r :=
    funext fun x => jetCoeff_sub M (f x) (g x) r
  rw [hrew]
  exact (hf r).sub (hg r)

private theorem jetHolomorphicOn_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f : E → JetAlgebra M}
    (hf : JetHolomorphicOn M f U) :
    JetHolomorphicOn M (fun x => -f x) U := by
  intro r
  have hrew : (fun x => jetCoeff M (-f x) r) = fun x => -jetCoeff M (f x) r :=
    funext fun x => jetCoeff_neg M (f x) r
  rw [hrew]
  exact (hf r).neg

private theorem jetHolomorphicOn_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f g : E → JetAlgebra M}
    (hf : JetHolomorphicOn M f U) (hg : JetHolomorphicOn M g U) :
    JetHolomorphicOn M (fun x => f x * g x) U := by
  intro r
  by_cases hr : r ≤ M
  · have hrew : (fun x => jetCoeff M (f x * g x) r) =
        fun x => ∑ i ∈ Finset.range (r + 1), jetCoeff M (f x) i * jetCoeff M (g x) (r - i) :=
      funext fun x => jetCoeff_mul M (f x) (g x) hr
    rw [hrew]
    exact DifferentiableOn.fun_sum fun i _ => (hf i).mul (hg (r - i))
  · have hrew : (fun x => jetCoeff M (f x * g x) r) = fun _ => 0 :=
      funext fun x => (C_5_jet_coeff_basic M).2.2.1 _ r (Nat.lt_of_not_ge hr)
    rw [hrew]
    exact differentiableOn_const 0

private theorem jetHolomorphicOn_pow [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f : E → JetAlgebra M}
    (hf : JetHolomorphicOn M f U) (m : ℕ) :
    JetHolomorphicOn M (fun x => f x ^ m) U := by
  induction m with
  | zero =>
    intro r
    simpa only [pow_zero] using differentiableOn_const (jetCoeff M 1 r)
  | succ m ih =>
    simpa only [pow_succ] using jetHolomorphicOn_mul ih hf

private theorem jetHolomorphicOn_algebraMap [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f : E → ℂ} (hf : DifferentiableOn ℂ f U) :
    JetHolomorphicOn M (fun x => algebraMap ℂ (JetAlgebra M) (f x)) U := by
  intro r
  have hrew : (fun x => jetCoeff M (algebraMap ℂ (JetAlgebra M) (f x)) r) =
      fun x => if r = 0 then f x else 0 :=
    funext fun x => (C_5_jet_coeff_basic M).2.2.2.1 (f x) r
  rw [hrew]
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte]; exact hf
  · simp only [hr, ↓reduceIte]; exact differentiableOn_const 0

private theorem jetHolomorphicOn_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {M : ℕ} {U : Set E} (s : Finset ι) {f : ι → E → JetAlgebra M}
    (hf : ∀ i ∈ s, JetHolomorphicOn M (f i) U) :
    JetHolomorphicOn M (fun x => ∑ i ∈ s, f i x) U := by
  intro r
  have hrew : (fun x => jetCoeff M (∑ i ∈ s, f i x) r) = fun x => ∑ i ∈ s, jetCoeff M (f i x) r :=
    funext fun x => jetCoeff_sum M r s (fun i => f i x)
  rw [hrew]
  exact DifferentiableOn.fun_sum fun i hi => hf i hi r

private def ft13JetInv (M : ℕ) (a : JetAlgebra M) : JetAlgebra M :=
  let c : ℂ := (residue M a)⁻¹
  algebraMap ℂ (JetAlgebra M) c *
    ∑ p ∈ Finset.range (M + 1), (1 - algebraMap ℂ (JetAlgebra M) c * a) ^ p

private theorem ft13_jetInv_mul {M : ℕ} {a : JetAlgebra M} (ha : residue M a ≠ 0) :
    ft13JetInv M a * a = 1 := by
  let c : ℂ := (residue M a)⁻¹
  let d : JetAlgebra M := 1 - algebraMap ℂ (JetAlgebra M) c * a
  have hd_res : residue M d = 0 := by
    change residue M (1 - algebraMap ℂ (JetAlgebra M) (residue M a)⁻¹ * a) = 0
    rw [map_sub, map_one, map_mul, (residue M).commutes]
    simp [inv_mul_cancel₀ ha]
  have hd_nil : d ^ (M + 1) = 0 := pow_succ_eq_zero_of_residue_zero hd_res
  have hgeom : (1 - d) * ∑ p ∈ Finset.range (M + 1), d ^ p = 1 - d ^ (M + 1) := by
    have h := geom_sum_mul d (M + 1)
    linear_combination -h
  have h1d : 1 - d = algebraMap ℂ (JetAlgebra M) c * a := by
    change 1 - (1 - algebraMap ℂ (JetAlgebra M) c * a) = _
    ring
  calc ft13JetInv M a * a
      = (algebraMap ℂ (JetAlgebra M) c * a) * ∑ p ∈ Finset.range (M + 1), d ^ p := by
        change (algebraMap ℂ (JetAlgebra M) c * ∑ p ∈ Finset.range (M + 1), d ^ p) * a = _
        ring
    _ = (1 - d) * ∑ p ∈ Finset.range (M + 1), d ^ p := by rw [h1d]
    _ = 1 - d ^ (M + 1) := hgeom
    _ = 1 := by rw [hd_nil, sub_zero]

private theorem ft13_jetInv_residue {M : ℕ} {a : JetAlgebra M} (ha : residue M a ≠ 0) :
    residue M (ft13JetInv M a) = (residue M a)⁻¹ := by
  have h := congrArg (residue M) (ft13_jetInv_mul ha)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_left h

private theorem ft13_jetInv_hol [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {a : E → JetAlgebra M}
    (ha : JetHolomorphicOn M a U) (hne : ∀ x ∈ U, residue M (a x) ≠ 0) :
    JetHolomorphicOn M (fun x => ft13JetInv M (a x)) U := by
  have hres_diff : DifferentiableOn ℂ (fun x => residue M (a x)) U := by
    have hrew : (fun x => residue M (a x)) = fun x => jetCoeff M (a x) 0 :=
      funext fun x => (jetCoeff_eq_residue M (a x)).symm
    rw [hrew]
    exact ha 0
  have hc_hol : JetHolomorphicOn M (fun x => algebraMap ℂ (JetAlgebra M) (residue M (a x))⁻¹) U :=
    jetHolomorphicOn_algebraMap (hres_diff.inv hne)
  have hd_hol : JetHolomorphicOn M
      (fun x => 1 - algebraMap ℂ (JetAlgebra M) (residue M (a x))⁻¹ * a x) U :=
    jetHolomorphicOn_sub (fun r => differentiableOn_const _) (jetHolomorphicOn_mul hc_hol ha)
  exact jetHolomorphicOn_mul hc_hol
    (jetHolomorphicOn_sum (Finset.range (M + 1)) fun p _ => jetHolomorphicOn_pow hd_hol p)

private def ft13JetExp (M : ℕ) (a : JetAlgebra M) : JetAlgebra M :=
  ∑ m ∈ Finset.range (M + 1), algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) * a ^ m

private theorem ft13_jetExp_zero (M : ℕ) : ft13JetExp M 0 = 1 := by
  unfold ft13JetExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [zero_pow hm, mul_zero]
  · simp

private theorem ft13_jetExp_residue {M : ℕ} {a : JetAlgebra M} (ha : residue M a = 0) :
    residue M (ft13JetExp M a) = 1 := by
  unfold ft13JetExp
  rw [map_sum, Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
    exact (residue M).commutes 1
  · intro m _ hm
    rw [map_mul, map_pow, ha, zero_pow hm, mul_zero]
  · simp

private theorem ft13_jetExp_hol [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {a : E → JetAlgebra M} (ha : JetHolomorphicOn M a U) :
    JetHolomorphicOn M (fun x => ft13JetExp M (a x)) U :=
  jetHolomorphicOn_sum (Finset.range (M + 1)) fun m _ =>
    jetHolomorphicOn_mul (jetHolomorphicOn_algebraMap (differentiableOn_const _))
      (jetHolomorphicOn_pow ha m)

private def ft13JetDerivT (M : ℕ) (f : ℂ → JetAlgebra M) (t : ℂ) : JetAlgebra M :=
  ∑ k ∈ Finset.range (M + 1),
    algebraMap ℂ (JetAlgebra M) (deriv (fun s => jetCoeff M (f s) k) t) * parameter M ^ k

private theorem jetCoeff_jetDerivT [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (f : ℂ → JetAlgebra M) (t : ℂ) {r : ℕ} (hr : r ≤ M) :
    jetCoeff M (ft13JetDerivT M f t) r = deriv (fun s => jetCoeff M (f s) r) t := by
  unfold ft13JetDerivT
  rw [jetCoeff_sum, Finset.sum_eq_single r]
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

private theorem ft13_jetDerivT_add [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {M : ℕ} {f g : ℂ → JetAlgebra M} {t : ℂ}
    (hf : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (f s) k) t)
    (hg : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (g s) k) t) :
    ft13JetDerivT M (fun s => f s + g s) t = ft13JetDerivT M f t + ft13JetDerivT M g t := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [(C_5_jet_coeff_basic M).1, jetCoeff_jetDerivT M _ t hr, jetCoeff_jetDerivT M f t hr,
    jetCoeff_jetDerivT M g t hr]
  have hrew : (fun s => jetCoeff M (f s + g s) r) = fun s => jetCoeff M (f s) r + jetCoeff M (g s) r :=
    funext fun s => (C_5_jet_coeff_basic M).1 (f s) (g s) r
  rw [hrew]
  exact ((hf r hr).hasDerivAt.add (hg r hr).hasDerivAt).deriv

private theorem ft13_jetDerivT_sum [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {ι : Type*} {M : ℕ} (s : Finset ι) {f : ι → ℂ → JetAlgebra M}
    {t : ℂ} (hf : ∀ i ∈ s, ∀ k ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (f i u) k) t) :
    ft13JetDerivT M (fun u => ∑ i ∈ s, f i u) t = ∑ i ∈ s, ft13JetDerivT M (f i) t := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [jetCoeff_sum, jetCoeff_jetDerivT M _ t hr]
  have hrew : (fun u => jetCoeff M (∑ i ∈ s, f i u) r) = fun u => ∑ i ∈ s, jetCoeff M (f i u) r :=
    funext fun u => jetCoeff_sum M r s (fun i => f i u)
  rw [hrew]
  have hderiv : HasDerivAt (fun u => ∑ i ∈ s, jetCoeff M (f i u) r)
      (∑ i ∈ s, deriv (fun u => jetCoeff M (f i u) r) t) t :=
    HasDerivAt.fun_sum fun i hi => (hf i hi r hr).hasDerivAt
  rw [hderiv.deriv]
  exact Finset.sum_congr rfl fun i _ => (jetCoeff_jetDerivT M (f i) t hr).symm

private theorem ft13_jetDerivT_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {M : ℕ} {f g : ℂ → JetAlgebra M} {t : ℂ}
    (hf : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (f s) k) t)
    (hg : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (g s) k) t) :
    ft13JetDerivT M (fun s => f s * g s) t =
      ft13JetDerivT M f t * g t + f t * ft13JetDerivT M g t := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [(C_5_jet_coeff_basic M).1, jetCoeff_jetDerivT M _ t hr,
    jetCoeff_mul M (ft13JetDerivT M f t) (g t) hr,
    jetCoeff_mul M (f t) (ft13JetDerivT M g t) hr]
  have hrew : (fun s => jetCoeff M (f s * g s) r) =
      fun s => ∑ i ∈ Finset.range (r + 1), jetCoeff M (f s) i * jetCoeff M (g s) (r - i) :=
    funext fun s => jetCoeff_mul M (f s) (g s) hr
  rw [hrew]
  have hderiv : HasDerivAt
      (fun s => ∑ i ∈ Finset.range (r + 1), jetCoeff M (f s) i * jetCoeff M (g s) (r - i))
      (∑ i ∈ Finset.range (r + 1),
        (deriv (fun s => jetCoeff M (f s) i) t * jetCoeff M (g t) (r - i) +
          jetCoeff M (f t) i * deriv (fun s => jetCoeff M (g s) (r - i)) t)) t := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (hf i (hi_le.trans hr)).hasDerivAt.mul (hg (r - i) (by omega)).hasDerivAt
  rw [hderiv.deriv, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [jetCoeff_jetDerivT M f t (hi_le.trans hr)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [jetCoeff_jetDerivT M g t (by omega)]

private theorem ft13_jetDerivT_const_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {M : ℕ} (c : JetAlgebra M) {f : ℂ → JetAlgebra M} {t : ℂ}
    (hf : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (f s) k) t) :
    ft13JetDerivT M (fun s => c * f s) t = c * ft13JetDerivT M f t := by
  have hc : ∀ k ≤ M, DifferentiableAt ℂ (fun _ : ℂ => jetCoeff M c k) t :=
    fun _ _ => differentiableAt_const _
  rw [ft13_jetDerivT_mul hc hf]
  have h0 : ft13JetDerivT M (fun _ => c) t = 0 := by
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro r hr
    rw [jetCoeff_jetDerivT M _ t hr, deriv_const, jetCoeff_zero]
  rw [h0, zero_mul, zero_add]

private theorem ft13_jetDerivT_pow [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {M : ℕ} {a : ℂ → JetAlgebra M} {t : ℂ}
    (ha : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (a s) k) t) (m : ℕ) :
    (∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (a s ^ m) k) t) ∧
    ft13JetDerivT M (fun s => a s ^ m) t =
      (m : ℂ) • (ft13JetDerivT M a t * a t ^ (m - 1)) := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => by simp only [pow_zero]; exact differentiableAt_const _, ?_⟩
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro r hr
    rw [jetCoeff_jetDerivT M _ t hr]
    simp [jetCoeff_zero]
  | succ m ih =>
    have hdiff : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (a s ^ (m + 1)) k) t := by
      intro k hk
      have hrew : (fun s => jetCoeff M (a s ^ (m + 1)) k) =
          fun s => ∑ i ∈ Finset.range (k + 1), jetCoeff M (a s ^ m) i * jetCoeff M (a s) (k - i) :=
        funext fun s => by rw [pow_succ]; exact jetCoeff_mul M _ _ hk
      rw [hrew]
      refine DifferentiableAt.fun_sum fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (ih.1 i (hi_le.trans hk)).mul (ha (k - i) (by omega))
    refine ⟨hdiff, ?_⟩
    have hmul := ft13_jetDerivT_mul ih.1 ha
    have hrew : (fun s => a s ^ (m + 1)) = fun s => a s ^ m * a s := funext fun s => pow_succ (a s) m
    rw [hrew, hmul, ih.2]
    cases m with
    | zero =>
      simp
    | succ m =>
      have hpow : a t ^ m * a t = a t ^ (m + 1) := (pow_succ (a t) m).symm
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [add_mul, smul_mul_assoc, mul_assoc (ft13JetDerivT M a t), hpow,
        mul_comm (a t ^ (m + 1)) (ft13JetDerivT M a t)]

private theorem ft13_jetDerivT_exp [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {a : ℂ → JetAlgebra M} {t : ℂ}
    (ha : ∀ k ≤ M, DifferentiableAt ℂ (fun s => jetCoeff M (a s) k) t)
    (hres : ∀ s : ℂ, residue M (a s) = 0) :
    ft13JetDerivT M (fun s => ft13JetExp M (a s)) t =
      ft13JetDerivT M a t * ft13JetExp M (a t) := by
  have hterm_diff : ∀ m ∈ Finset.range (M + 1), ∀ k ≤ M,
      DifferentiableAt ℂ (fun s => jetCoeff M
        (algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) * a s ^ m) k) t := by
    intro m _ k hk
    have hrew : (fun s => jetCoeff M
        (algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) * a s ^ m) k) =
        fun s => (m.factorial : ℂ)⁻¹ * jetCoeff M (a s ^ m) k :=
      funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    exact (differentiableAt_const _).mul ((ft13_jetDerivT_pow ha m).1 k hk)
  unfold ft13JetExp
  rw [ft13_jetDerivT_sum (Finset.range (M + 1)) hterm_diff]
  have hterm : ∀ m ∈ Finset.range (M + 1),
      ft13JetDerivT M (fun s => algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) * a s ^ m) t =
        if m = 0 then 0 else
          algebraMap ℂ (JetAlgebra M) (((m - 1).factorial : ℂ)⁻¹) *
            (ft13JetDerivT M a t * a t ^ (m - 1)) := by
    intro m _
    rw [ft13_jetDerivT_const_mul _ (ft13_jetDerivT_pow ha m).1, (ft13_jetDerivT_pow ha m).2]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Algebra.smul_def]
      have hfac : ((m + 1).factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hne]
      calc algebraMap ℂ (JetAlgebra M) (((m + 1).factorial : ℂ)⁻¹) *
            (algebraMap ℂ (JetAlgebra M) ((m + 1 : ℕ) : ℂ) * (ft13JetDerivT M a t * a t ^ m))
          = algebraMap ℂ (JetAlgebra M) (((m + 1).factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ)) *
              (ft13JetDerivT M a t * a t ^ m) := by rw [map_mul, mul_assoc]
        _ = algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) *
              (ft13JetDerivT M a t * a t ^ m) := by rw [hfac]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero]
  rw [Finset.mul_sum, Finset.sum_range_succ]
  have hda_res : residue M (ft13JetDerivT M a t) = 0 := by
    rw [← jetCoeff_eq_residue, jetCoeff_jetDerivT M a t (Nat.zero_le M)]
    have h0 : (fun s => jetCoeff M (a s) 0) = fun _ => 0 :=
      funext fun s => by rw [jetCoeff_eq_residue, hres s]
    rw [h0, deriv_const]
  have htop : ft13JetDerivT M a t * (algebraMap ℂ (JetAlgebra M) ((M.factorial : ℂ)⁻¹) * a t ^ M) = 0 := by
    have hrew : ft13JetDerivT M a t * (algebraMap ℂ (JetAlgebra M) ((M.factorial : ℂ)⁻¹) * a t ^ M) =
        algebraMap ℂ (JetAlgebra M) ((M.factorial : ℂ)⁻¹) * (ft13JetDerivT M a t * a t ^ M) := by
      ring
    rw [hrew, mul_pow_eq_zero_of_residue_zero hda_res (hres t), mul_zero]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun m _ => by ring

private theorem ft13_jet_eq_of_derivT_eq_zero [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {M : ℕ} {f : ℂ → JetAlgebra M}
    (hf : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (f s) k))
    (h0 : ∀ t : ℂ, ft13JetDerivT M f t = 0) (t : ℂ) : f t = f 0 := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  have hderiv0 : ∀ s : ℂ, deriv (fun u => jetCoeff M (f u) r) s = 0 := by
    intro s
    have h := congrArg (fun x => jetCoeff M x r) (h0 s)
    rwa [jetCoeff_jetDerivT M f s hr, jetCoeff_zero] at h
  have hconst : Set.EqOn (fun u => jetCoeff M (f u) r) (fun _ => jetCoeff M (f 0) r) Set.univ :=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun s _ => (hf r hr s).differentiableWithinAt)
      (fun _ _ => differentiableWithinAt_const _)
      (fun s _ => by rw [hderiv0 s, deriv_const])
      (Set.mem_univ (0 : ℂ)) rfl
  exact hconst (Set.mem_univ t)

private theorem ft13_jetExp_mul_neg [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {a : JetAlgebra M} (ha : residue M a = 0) :
    ft13JetExp M (-a) * ft13JetExp M a = 1 := by
  let g : ℂ → JetAlgebra M := fun s =>
    ft13JetExp M (-(algebraMap ℂ (JetAlgebra M) s * a)) *
      ft13JetExp M (algebraMap ℂ (JetAlgebra M) s * a)
  have hlin_diff : ∀ (b : JetAlgebra M), ∀ k ≤ M,
      Differentiable ℂ (fun s => jetCoeff M (algebraMap ℂ (JetAlgebra M) s * b) k) := by
    intro b k _
    have hrew : (fun s => jetCoeff M (algebraMap ℂ (JetAlgebra M) s * b) k) =
        fun s => s * jetCoeff M b k :=
      funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    exact differentiable_id.mul (differentiable_const _)
  have hlin_deriv : ∀ (b : JetAlgebra M) (t : ℂ),
      ft13JetDerivT M (fun s => algebraMap ℂ (JetAlgebra M) s * b) t = b := by
    intro b t
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro r hr
    rw [jetCoeff_jetDerivT M _ t hr]
    have hrew : (fun s => jetCoeff M (algebraMap ℂ (JetAlgebra M) s * b) r) =
        fun s => s * jetCoeff M b r :=
      funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (jetCoeff M b r)).deriv
  have hexp_diff : ∀ (b : JetAlgebra M), ∀ k ≤ M,
      Differentiable ℂ (fun s => jetCoeff M (ft13JetExp M (algebraMap ℂ (JetAlgebra M) s * b)) k) := by
    intro b k hk s
    have hterm : ∀ m ∈ Finset.range (M + 1),
        DifferentiableAt ℂ (fun u => jetCoeff M
          (algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) *
            (algebraMap ℂ (JetAlgebra M) u * b) ^ m) k) s := by
      intro m _
      have hrew : (fun u => jetCoeff M
          (algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) *
            (algebraMap ℂ (JetAlgebra M) u * b) ^ m) k) =
          fun u => (m.factorial : ℂ)⁻¹ * jetCoeff M ((algebraMap ℂ (JetAlgebra M) u * b) ^ m) k :=
        funext fun u => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
      rw [hrew]
      exact (differentiableAt_const _).mul
        ((ft13_jetDerivT_pow (fun j hj => hlin_diff b j hj s) m).1 k hk)
    have hrew : (fun u => jetCoeff M (ft13JetExp M (algebraMap ℂ (JetAlgebra M) u * b)) k) =
        fun u => ∑ m ∈ Finset.range (M + 1), jetCoeff M
          (algebraMap ℂ (JetAlgebra M) ((m.factorial : ℂ)⁻¹) *
            (algebraMap ℂ (JetAlgebra M) u * b) ^ m) k :=
      funext fun u => jetCoeff_sum M k _ _
    rw [hrew]
    exact DifferentiableAt.fun_sum hterm
  have hg_eq : g = fun s =>
      ft13JetExp M (algebraMap ℂ (JetAlgebra M) s * (-a)) *
        ft13JetExp M (algebraMap ℂ (JetAlgebra M) s * a) := by
    funext s; simp only [g, mul_neg]
  have hg_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (g s) k) := by
    intro k hk s
    rw [hg_eq]
    have hrew : (fun u => jetCoeff M
        (ft13JetExp M (algebraMap ℂ (JetAlgebra M) u * (-a)) *
          ft13JetExp M (algebraMap ℂ (JetAlgebra M) u * a)) k) =
        fun u => ∑ i ∈ Finset.range (k + 1),
          jetCoeff M (ft13JetExp M (algebraMap ℂ (JetAlgebra M) u * (-a))) i *
          jetCoeff M (ft13JetExp M (algebraMap ℂ (JetAlgebra M) u * a)) (k - i) :=
      funext fun u => jetCoeff_mul M _ _ hk
    rw [hrew]
    refine DifferentiableAt.fun_sum fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (hexp_diff (-a) i (hi_le.trans hk) s).mul (hexp_diff a (k - i) (by omega) s)
  have hg_deriv : ∀ t : ℂ, ft13JetDerivT M g t = 0 := by
    intro t
    rw [hg_eq, ft13_jetDerivT_mul (fun k hk => hexp_diff (-a) k hk t) (fun k hk => hexp_diff a k hk t),
      ft13_jetDerivT_exp (fun k hk => hlin_diff (-a) k hk t) (fun s => by rw [map_mul, map_neg, ha, neg_zero, mul_zero]),
      ft13_jetDerivT_exp (fun k hk => hlin_diff a k hk t) (fun s => by rw [map_mul, ha, mul_zero]),
      hlin_deriv (-a) t, hlin_deriv a t]
    ring
  have h10 := ft13_jet_eq_of_derivT_eq_zero hg_diff hg_deriv 1
  simpa [g, ft13_jetExp_zero] using h10

private def ft13JetDeriv (M : ℕ) (f : P9Pt → JetAlgebra M) (z v : P9Pt) : JetAlgebra M :=
  ∑ k ∈ Finset.range (M + 1),
    algebraMap ℂ (JetAlgebra M) (fderiv ℂ (fun w => jetCoeff M (f w) k) z v) * parameter M ^ k

private theorem jetCoeff_jetDeriv [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (f : P9Pt → JetAlgebra M) (z v : P9Pt)
    {r : ℕ} (hr : r ≤ M) :
    jetCoeff M (ft13JetDeriv M f z v) r = fderiv ℂ (fun w => jetCoeff M (f w) r) z v := by
  unfold ft13JetDeriv
  rw [jetCoeff_sum, Finset.sum_eq_single r]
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

private theorem fderiv_jetLift_eq_jetLift_jetDeriv [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) {U : Set P9Pt} (hU : IsOpen U)
    {f : P9Pt → JetAlgebra M} (hf : JetHolomorphicOn M f U) {z : P9Pt} (hz : z ∈ U)
    (v : P9Pt) (ε : ℂ) :
    fderiv ℂ (fun w => jetLift M (f w) ε) z v = jetLift M (ft13JetDeriv M f z v) ε := by
  have hsum : (fun w => jetLift M (f w) ε) =
      fun w => ∑ k ∈ Finset.range (M + 1), jetCoeff M (f w) k * ε ^ k :=
    funext fun w => jetLift_eq_sum M (f w) ε
  have hfd : HasFDerivAt (fun w => ∑ k ∈ Finset.range (M + 1), jetCoeff M (f w) k * ε ^ k)
      (∑ k ∈ Finset.range (M + 1), (ε ^ k) • fderiv ℂ (fun w => jetCoeff M (f w) k) z) z := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have hd := (hf k).differentiableAt (hU.mem_nhds hz)
    exact hd.hasFDerivAt.mul_const (ε ^ k)
  rw [hsum, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply, jetLift_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [jetCoeff_jetDeriv M f z v hk_le]
  simp [mul_comm]

private theorem ft13_jetDeriv_congr (M : ℕ) {f g : P9Pt → JetAlgebra M} {z : P9Pt}
    (heq : f =ᶠ[𝓝 z] g) (v : P9Pt) :
    ft13JetDeriv M f z v = ft13JetDeriv M g z v := by
  unfold ft13JetDeriv
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (fun w => jetCoeff M (f w) k) =ᶠ[𝓝 z] fun w => jetCoeff M (g w) k := by
    filter_upwards [heq] with w hw
    exact congrArg (fun a => jetCoeff M a k) hw
  rw [hk.fderiv_eq]

private theorem ft13_jetDeriv_algebraMap [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (g : P9Pt → ℂ) (z v : P9Pt) :
    ft13JetDeriv M (fun w => algebraMap ℂ (JetAlgebra M) (g w)) z v =
      algebraMap ℂ (JetAlgebra M) (fderiv ℂ g z v) := by
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [jetCoeff_jetDeriv M _ z v hr, (C_5_jet_coeff_basic M).2.2.2.1]
  have hrew : (fun w => jetCoeff M (algebraMap ℂ (JetAlgebra M) (g w)) r) =
      fun w => if r = 0 then g w else 0 :=
    funext fun w => (C_5_jet_coeff_basic M).2.2.2.1 (g w) r
  rw [hrew]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
  · simp only [hr0, ↓reduceIte, fderiv_const_apply]; rfl

private def ft13JetAlphaPullback (M : ℕ) (Φ : P9Pt → Fin 5 → JetAlgebra M) (z v : P9Pt) : JetAlgebra M :=
  ft13JetDeriv M (fun w => Φ w 0) z v +
    Φ z 2 * ft13JetDeriv M (fun w => Φ w 1) z v +
    Φ z 3 * ft13JetDeriv M (fun w => Φ w 4) z v

private theorem ft13_jetAlphaPullback_eq_trunc [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] (M : ℕ) {U : Set P9Pt} (hU : IsOpen U)
    {Φ : P9Pt → Fin 5 → JetAlgebra M} (hΦ : ∀ q, JetHolomorphicOn M (fun w => Φ w q) U)
    {z : P9Pt} (hz : z ∈ U) (v : P9Pt) :
    ft13JetAlphaPullback M Φ z v =
      jetTrunc M (fun ε =>
        k5Alpha (fun q => jetLift M (Φ z q) ε)
          (fderiv ℂ (fun w => fun q => jetLift M (Φ w q) ε) z v)) := by
  have hlift_ana : ∀ a : JetAlgebra M, AnalyticAt ℂ (fun ε => jetLift M a ε) 0 := fun a => by
    unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  have hcomp_deriv : ∀ (ε : ℂ) (q : Fin 5),
      fderiv ℂ (fun w => fun d => jetLift M (Φ w d) ε) z v q =
        jetLift M (ft13JetDeriv M (fun w => Φ w q) z v) ε := by
    intro ε q
    have hdiff_all : DifferentiableAt ℂ (fun w => fun d => jetLift M (Φ w d) ε) z := by
      refine differentiableAt_pi.mpr fun d => ?_
      have hsum : (fun w => jetLift M (Φ w d) ε) =
          fun w => ∑ k ∈ Finset.range (M + 1), jetCoeff M (Φ w d) k * ε ^ k :=
        funext fun w => jetLift_eq_sum M (Φ w d) ε
      rw [hsum]
      exact DifferentiableAt.fun_sum fun k _ =>
        ((hΦ d k).differentiableAt (hU.mem_nhds hz)).mul_const (ε ^ k)
    rw [fderiv_pi_apply_coord hdiff_all v q]
    exact fderiv_jetLift_eq_jetLift_jetDeriv M hU (hΦ q) hz v ε
  have hfun : (fun ε => k5Alpha (fun q => jetLift M (Φ z q) ε)
        (fderiv ℂ (fun w => fun q => jetLift M (Φ w q) ε) z v)) =
      fun ε => jetLift M (ft13JetDeriv M (fun w => Φ w 0) z v) ε +
        jetLift M (Φ z 2) ε * jetLift M (ft13JetDeriv M (fun w => Φ w 1) z v) ε +
        jetLift M (Φ z 3) ε * jetLift M (ft13JetDeriv M (fun w => Φ w 4) z v) ε := by
    funext ε
    unfold k5Alpha
    rw [hcomp_deriv ε 0, hcomp_deriv ε 1, hcomp_deriv ε 4]
  rw [hfun]
  have ha0 := hlift_ana (ft13JetDeriv M (fun w => Φ w 0) z v)
  have ha2 := hlift_ana (Φ z 2)
  have ha1 := hlift_ana (ft13JetDeriv M (fun w => Φ w 1) z v)
  have ha3 := hlift_ana (Φ z 3)
  have ha4 := hlift_ana (ft13JetDeriv M (fun w => Φ w 4) z v)
  have ha21 : AnalyticAt ℂ (fun ε => jetLift M (Φ z 2) ε * jetLift M (ft13JetDeriv M (fun w => Φ w 1) z v) ε) 0 :=
    ha2.mul ha1
  have ha34 : AnalyticAt ℂ (fun ε => jetLift M (Φ z 3) ε * jetLift M (ft13JetDeriv M (fun w => Φ w 4) z v) ε) 0 :=
    ha3.mul ha4
  have ha021 : AnalyticAt ℂ (fun ε => jetLift M (ft13JetDeriv M (fun w => Φ w 0) z v) ε +
      jetLift M (Φ z 2) ε * jetLift M (ft13JetDeriv M (fun w => Φ w 1) z v) ε) 0 :=
    ha0.add ha21
  rw [(C_6_jet_trunc_ring_hom M _ _ ha021 ha34).1,
    (C_6_jet_trunc_ring_hom M _ _ ha0 ha21).1,
    (C_6_jet_trunc_ring_hom M _ _ ha2 ha1).2.1,
    (C_6_jet_trunc_ring_hom M _ _ ha3 ha4).2.1,
    C_6_jet_trunc_lift, C_6_jet_trunc_lift, C_6_jet_trunc_lift, C_6_jet_trunc_lift,
    C_6_jet_trunc_lift]
  rfl

private theorem ft13_jetAlphaPullback_congr (M : ℕ) {Φ Ψ : P9Pt → Fin 5 → JetAlgebra M} {z : P9Pt}
    (heq : Φ =ᶠ[𝓝 z] Ψ) (v : P9Pt) :
    ft13JetAlphaPullback M Φ z v = ft13JetAlphaPullback M Ψ z v := by
  unfold ft13JetAlphaPullback
  have h0 : (fun w => Φ w 0) =ᶠ[𝓝 z] fun w => Ψ w 0 := by
    filter_upwards [heq] with w hw; exact congrFun hw 0
  have h1 : (fun w => Φ w 1) =ᶠ[𝓝 z] fun w => Ψ w 1 := by
    filter_upwards [heq] with w hw; exact congrFun hw 1
  have h4 : (fun w => Φ w 4) =ᶠ[𝓝 z] fun w => Ψ w 4 := by
    filter_upwards [heq] with w hw; exact congrFun hw 4
  have hz := heq.self_of_nhds
  rw [ft13_jetDeriv_congr M h0 v, ft13_jetDeriv_congr M h1 v, ft13_jetDeriv_congr M h4 v, hz]

private def FT13IsFormalContactMap (M : ℕ) (Φ : P9Pt → Fin 5 → JetAlgebra M) (U : Set P9Pt) : Prop :=
  ∃ μ : P9Pt → JetAlgebra M,
    JetHolomorphicOn M μ U ∧
    (∀ z ∈ U, residue M (μ z) ≠ 0) ∧
    ∀ z ∈ U, ∀ v : P9Pt,
      ft13JetAlphaPullback M Φ z v = μ z * algebraMap ℂ (JetAlgebra M) (k5Alpha z v)

private theorem ft13_formalContact_congr {M : ℕ} {Φ Ψ : P9Pt → Fin 5 → JetAlgebra M} {U : Set P9Pt}
    (hU : IsOpen U) (hΦ : FT13IsFormalContactMap M Φ U)
    (heq : ∀ z ∈ U, ∀ q, Φ z q = Ψ z q) :
    FT13IsFormalContactMap M Ψ U := by
  obtain ⟨μ, hμ_hol, hμ_ne, hμ_eq⟩ := hΦ
  refine ⟨μ, hμ_hol, hμ_ne, fun z hz v => ?_⟩
  have hnhds : Φ =ᶠ[𝓝 z] Ψ := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact funext fun q => heq w hw q
  rw [← ft13_jetAlphaPullback_congr M hnhds v]
  exact hμ_eq z hz v

private theorem ft13_formalContact_mono {M : ℕ} {Φ : P9Pt → Fin 5 → JetAlgebra M} {U V : Set P9Pt}
    (hVU : V ⊆ U) (hΦ : FT13IsFormalContactMap M Φ U) :
    FT13IsFormalContactMap M Φ V := by
  obtain ⟨μ, hμ_hol, hμ_ne, hμ_eq⟩ := hΦ
  exact ⟨μ, fun r => (hμ_hol r).mono hVU, fun z hz => hμ_ne z (hVU hz),
    fun z hz v => hμ_eq z (hVU hz) v⟩

private theorem ft13_formalContact_flat [FT13ZeroLiftContactHyp T_5_flat_charts_contact] [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (i j : K5Chart) {U : Set P9Pt} (hU : U ⊆ k5Overlap i j) :
    FT13IsFormalContactMap M (fun z q => algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)) U := by
  have hmult_diff : DifferentiableOn ℂ (k5Multiplier i j) U := by
    unfold k5Multiplier
    refine DifferentiableOn.mul ?_ ?_
    · by_cases h1 : i.1 = j.1
      · simp only [h1, ↓reduceIte]; exact differentiableOn_const 1
      · simp only [h1, ↓reduceIte]
        exact (differentiable_apply 4).differentiableOn.inv fun z hz => (hU hz).1 h1
    · by_cases h2 : i.2 = j.2
      · simp only [h2, ↓reduceIte]; exact differentiableOn_const 1
      · simp only [h2, ↓reduceIte]
        exact (differentiable_apply 2).differentiableOn.inv fun z hz => (hU hz).2 h2
  refine ⟨fun z => algebraMap ℂ (JetAlgebra M) (k5Multiplier i j z),
    jetHolomorphicOn_algebraMap hmult_diff, fun z hz => ?_, fun z hz v => ?_⟩
  · rw [(residue M).commutes]
    exact appendixCCechMultiplierNonzero i j z (hU hz)
  · have htr := C_5_flat_charts_contact.1 i j z (hU hz)
    unfold ft13JetAlphaPullback
    dsimp only
    rw [ft13_jetDeriv_algebraMap, ft13_jetDeriv_algebraMap, ft13_jetDeriv_algebraMap,
      ← fderiv_pi_apply_coord htr.1 v 0, ← fderiv_pi_apply_coord htr.1 v 1,
      ← fderiv_pi_apply_coord htr.1 v 4,
      ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_mul]
    congr 1
    exact htr.2 v

private def pack10 (y u : P9Pt) : Fin 10 → ℂ := fun i =>
  if h : i.val < 5 then y ⟨i.val, h⟩ else u ⟨i.val - 5, by omega⟩

private def unpack10L (p : Fin 10 → ℂ) : P9Pt := fun q => p ⟨q.val, by omega⟩

private def unpack10R (p : Fin 10 → ℂ) : P9Pt := fun q => p ⟨q.val + 5, by omega⟩

private theorem unpack10L_pack10 (y u : P9Pt) : unpack10L (pack10 y u) = y := by
  funext q
  simp only [unpack10L, pack10, q.isLt, ↓reduceDIte]

private theorem unpack10R_pack10 (y u : P9Pt) : unpack10R (pack10 y u) = u := by
  funext q
  have hnot : ¬ (q.val + 5 < 5) := by omega
  simp only [unpack10R, pack10, hnot, ↓reduceDIte]
  exact congrArg u (Fin.ext (Nat.add_sub_cancel q.val 5))

private theorem fderiv_eq_sum_p9D {g : P9Pt → ℂ} {y : P9Pt} (_hg : DifferentiableAt ℂ g y)
    (u : P9Pt) :
    fderiv ℂ g y u = ∑ q : Fin 5, u q * p9D q g y := by
  have hu : u = ∑ q : Fin 5, u q • (Pi.single q (1 : ℂ) : P9Pt) := by
    funext d
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private theorem ft13_jetAlphaPullback_comp [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] {M : ℕ} {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V)
    {Ψ₁ Ψ₂ : P9Pt → Fin 5 → JetAlgebra M}
    (hΨ₁_hol : ∀ q, JetHolomorphicOn M (fun y => Ψ₁ y q) V)
    (hΨ₂_hol : ∀ q, JetHolomorphicOn M (fun z => Ψ₂ z q) U)
    (hmaps : ∀ z ∈ U, stagePointJetBody M (Ψ₂ z) ∈ V)
    {μ₁ : P9Pt → JetAlgebra M} (hμ₁_hol : JetHolomorphicOn M μ₁ V)
    (hμ₁_eq : ∀ y ∈ V, ∀ u : P9Pt,
      ft13JetAlphaPullback M Ψ₁ y u = μ₁ y * algebraMap ℂ (JetAlgebra M) (k5Alpha y u))
    {z : P9Pt} (hz : z ∈ U) (v : P9Pt) :
    ft13JetAlphaPullback M (generationPointComp M Ψ₁ Ψ₂) z v =
      jetTrunc M (fun ε => jetLift M (μ₁ (fun q => jetLift M (Ψ₂ z q) ε)) ε) *
        ft13JetAlphaPullback M Ψ₂ z v := by
  let Φ := generationPointComp M Ψ₁ Ψ₂
  have hΦ_hol : ∀ q, JetHolomorphicOn M (fun w => Φ w q) U :=
    fun q => ft13_generationPointComp_hol M Ψ₁ Ψ₂ hU hV hΨ₂_hol hΨ₁_hol hmaps q
  let ψ₂ : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M Ψ₂
  let ψ₁ : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M Ψ₁
  let φ : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M Φ
  let y₀ : P9Pt := stagePointJetBody M (Ψ₂ z)
  have hy₀V : y₀ ∈ V := hmaps z hz
  have hψ₂_ana : AnalyticAt ℂ ψ₂ (0, z) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M Ψ₂ hU hΨ₂_hol z hz 0
  have hψ₂_0 : ψ₂ (0, z) = y₀ := funext fun s => jetLift_zero_is_residue M (Ψ₂ z s)
  have hψ₁_ana : AnalyticAt ℂ ψ₁ (0, y₀) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M Ψ₁ hV hΨ₁_hol y₀ hy₀V 0
  have hφ_ana : AnalyticAt ℂ φ (0, z) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M Φ hU hΦ_hol z hz 0
  have hcomp_ana : AnalyticAt ℂ (fun p : ℂ × P9Pt => ψ₁ (p.1, ψ₂ p)) (0, z) :=
    hψ₁_ana.comp_of_eq (analyticAt_fst.prod hψ₂_ana) (Prod.ext rfl hψ₂_0)
  have hslice_z : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hψ₂_cur : AnalyticAt ℂ (fun ε : ℂ => ψ₂ (ε, z)) 0 := hψ₂_ana.comp_of_eq hslice_z rfl
  have hφ_cur : AnalyticAt ℂ (fun ε : ℂ => φ (ε, z)) 0 := hφ_ana.comp_of_eq hslice_z rfl
  have hcomp_cur : AnalyticAt ℂ (fun ε : ℂ => ψ₁ (ε, ψ₂ (ε, z))) 0 := hcomp_ana.comp_of_eq hslice_z rfl
  have hnear_V : ∀ᶠ ε : ℂ in 𝓝 0, ψ₂ (ε, z) ∈ V :=
    hψ₂_cur.continuousAt.tendsto.eventually (hV.mem_nhds (hψ₂_0.symm ▸ hy₀V))
  have hderiv_trunc : ∀ q : Fin 5,
      jetTrunc M (fun ε => fderiv ℂ (fun w => φ (ε, w) q) z v) =
        jetTrunc M (fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w)) q) z v) := by
    intro q
    have hcomp_q : AnalyticAt ℂ (fun p : ℂ × P9Pt => ψ₁ (p.1, ψ₂ p) q) (0, z) :=
      (analyticAt_pi_iff.mp hcomp_ana) q
    have hφ_q : AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p q) (0, z) :=
      (analyticAt_pi_iff.mp hφ_ana) q
    have hev : ∀ᶠ p : ℂ × P9Pt in 𝓝 (0, z),
        AnalyticAt ℂ (fun p' => φ p' q) p ∧ AnalyticAt ℂ (fun p' => ψ₁ (p'.1, ψ₂ p') q) p ∧
        p.2 ∈ U :=
      hφ_q.eventually_analyticAt.and
        (hcomp_q.eventually_analyticAt.and (continuousAt_snd.tendsto.eventually (hU.mem_nhds hz)))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨p1, hp1, p2, hp2, hprod⟩ := hev
    obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hp1
    obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.eventually_nhds_iff_ball.mp hp2
    have hφ_on : AnalyticOnNhd ℂ (fun p : ℂ × P9Pt => φ p q) (Metric.ball 0 r ×ˢ Metric.ball z ρ) :=
      fun p hp => (hprod (hball_r p.1 hp.1) (hball_ρ p.2 hp.2)).1
    have hcomp_on : AnalyticOnNhd ℂ (fun p : ℂ × P9Pt => ψ₁ (p.1, ψ₂ p) q)
        (Metric.ball 0 r ×ˢ Metric.ball z ρ) :=
      fun p hp => (hprod (hball_r p.1 hp.1) (hball_ρ p.2 hp.2)).2.1
    have hsd1 := (C_6_amp_coeff_spatial_deriv P9Pt (Metric.ball z ρ) r
      (fun p => φ p q) Metric.isOpen_ball hr hφ_on).2
    have hsd2 := (C_6_amp_coeff_spatial_deriv P9Pt (Metric.ball z ρ) r
      (fun p => ψ₁ (p.1, ψ₂ p) q) Metric.isOpen_ball hr hcomp_on).2
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
    simp only [hk, ↓reduceIte]
    have h1 := hsd1 k 1 z (Metric.mem_ball_self hρ) (fun _ => v)
    have h2 := hsd2 k 1 z (Metric.mem_ball_self hρ) (fun _ => v)
    simp only [iteratedFDeriv_one_apply] at h1 h2
    rw [← h1, ← h2]
    have hcoeff_eq : (fun w => ampTaylorCoeff (fun ε => φ (ε, w) q) k) =ᶠ[𝓝 z]
        fun w => ampTaylorCoeff (fun ε => ψ₁ (ε, ψ₂ (ε, w)) q) k := by
      filter_upwards [Metric.ball_mem_nhds z hρ] with w hw
      have hL := C_6_jet_coeff_trunc_formula M (fun ε => φ (ε, w) q) k
      have hR := C_6_jet_coeff_trunc_formula M (fun ε => ψ₁ (ε, ψ₂ (ε, w)) q) k
      simp only [hk, ↓reduceIte] at hL hR
      rw [← hL, ← hR]
      congr 1
      exact C_6_jet_trunc_lift M (Φ w q)
    rw [hcoeff_eq.fderiv_eq]
  have hφ_diff_all : ∀ ε : ℂ, DifferentiableAt ℂ (fun w => φ (ε, w)) z := fun ε =>
    differentiableAt_pi.mpr fun d => by
      have hsum : (fun w => φ (ε, w) d) =
          fun w => ∑ k ∈ Finset.range (M + 1), jetCoeff M (Φ w d) k * ε ^ k :=
        funext fun w => jetLift_eq_sum M (Φ w d) ε
      rw [hsum]
      exact DifferentiableAt.fun_sum fun k _ =>
        ((hΦ_hol d k).differentiableAt (hU.mem_nhds hz)).mul_const (ε ^ k)
  have hψ₂_diff_all : ∀ ε : ℂ, DifferentiableAt ℂ (fun w => ψ₂ (ε, w)) z := fun ε =>
    differentiableAt_pi.mpr fun d => by
      have hsum : (fun w => ψ₂ (ε, w) d) =
          fun w => ∑ k ∈ Finset.range (M + 1), jetCoeff M (Ψ₂ w d) k * ε ^ k :=
        funext fun w => jetLift_eq_sum M (Ψ₂ w d) ε
      rw [hsum]
      exact DifferentiableAt.fun_sum fun k _ =>
        ((hΨ₂_hol d k).differentiableAt (hU.mem_nhds hz)).mul_const (ε ^ k)
  have hψ₁_diff_at : ∀ ε : ℂ, ∀ y ∈ V, DifferentiableAt ℂ (fun w => ψ₁ (ε, w)) y := fun ε y hy =>
    differentiableAt_pi.mpr fun d => by
      have hsum : (fun w => ψ₁ (ε, w) d) =
          fun w => ∑ k ∈ Finset.range (M + 1), jetCoeff M (Ψ₁ w d) k * ε ^ k :=
        funext fun w => jetLift_eq_sum M (Ψ₁ w d) ε
      rw [hsum]
      exact DifferentiableAt.fun_sum fun k _ =>
        ((hΨ₁_hol d k).differentiableAt (hV.mem_nhds hy)).mul_const (ε ^ k)
  have hφ_pull : ft13JetAlphaPullback M Φ z v =
      jetTrunc M (fun ε => k5Alpha (ψ₁ (ε, ψ₂ (ε, z)))
        (fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v)) := by
    rw [ft13_jetAlphaPullback_eq_trunc M hU hΦ_hol hz v]
    have hcomp_deriv_eq : ∀ q : Fin 5,
        (fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v q) =ᶠ[𝓝 0]
          fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w)) q) z v := by
      intro q
      filter_upwards [hnear_V] with ε hε
      have hcd : DifferentiableAt ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z := by
        simpa only [Function.comp_def] using (hψ₁_diff_at ε _ hε).comp z (hψ₂_diff_all ε)
      exact fderiv_pi_apply_coord hcd v q
    have hφ_apply : ∀ q : Fin 5, ∀ ε : ℂ,
        fderiv ℂ (fun w => φ (ε, w)) z v q = fderiv ℂ (fun w => φ (ε, w) q) z v :=
      fun q ε => fderiv_pi_apply_coord (hφ_diff_all ε) v q
    have ha_φ : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φ (ε, z) q) 0 := fun q =>
      (analyticAt_pi_iff.mp hφ_cur) q
    have ha_comp : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => ψ₁ (ε, ψ₂ (ε, z)) q) 0 := fun q =>
      (analyticAt_pi_iff.mp hcomp_cur) q
    have ha_dφ : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => φ (ε, w) q) z v) 0 := by
      intro q
      have hrew : (fun ε => fderiv ℂ (fun w => φ (ε, w) q) z v) =
          fun ε => jetLift M (ft13JetDeriv M (fun w => Φ w q) z v) ε :=
        funext fun ε => fderiv_jetLift_eq_jetLift_jetDeriv M hU (hΦ_hol q) hz v ε
      rw [hrew]
      unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    have ha_dcomp : ∀ q : Fin 5,
        AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w)) q) z v) 0 := by
      intro q
      have hchain_q : (fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w)) q) z v) =ᶠ[𝓝 0]
          fun ε => ∑ d : Fin 5,
            jetLift M (ft13JetDeriv M (fun w => Ψ₂ w d) z v) ε *
              ∑ k ∈ Finset.range (M + 1), p9D d (fun y => jetCoeff M (Ψ₁ y q) k) (ψ₂ (ε, z)) * ε ^ k := by
        filter_upwards [hnear_V] with ε hε
        have h1 : DifferentiableAt ℂ (fun y => ψ₁ (ε, y) q) (ψ₂ (ε, z)) :=
          differentiableAt_pi.mp (hψ₁_diff_at ε _ hε) q
        have hch := (h1.hasFDerivAt.comp z (hψ₂_diff_all ε).hasFDerivAt).fderiv
        have hv : fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w)) q) z v =
            fderiv ℂ (fun y => ψ₁ (ε, y) q) (ψ₂ (ε, z)) (fderiv ℂ (fun w => ψ₂ (ε, w)) z v) :=
          congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) hch
        rw [hv, fderiv_eq_sum_p9D h1]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [fderiv_pi_apply_coord (hψ₂_diff_all ε) v d]
        change fderiv ℂ (fun w => jetLift M (Ψ₂ w d) ε) z v *
            p9D d (fun y => jetLift M (Ψ₁ y q) ε) (ψ₂ (ε, z)) = _
        rw [fderiv_jetLift_eq_jetLift_jetDeriv M hU (hΨ₂_hol d) hz v ε]
        congr 1
        unfold p9D
        rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΨ₁_hol q) hε (Pi.single d 1) ε, jetLift_eq_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [jetCoeff_jetDeriv M _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      refine AnalyticAt.congr ?_ hchain_q.symm
      refine Finset.analyticAt_fun_sum Finset.univ fun d _ => ?_
      have h1 : AnalyticAt ℂ (fun ε => jetLift M (ft13JetDeriv M (fun w => Ψ₂ w d) z v) ε) 0 := by
        unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
      refine h1.mul (Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun k _ => ?_)
      have hpd_ana : AnalyticAt ℂ (p9D d (fun y => jetCoeff M (Ψ₁ y q) k)) y₀ :=
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single d (1 : ℂ) : P9Pt)).analyticAt _).comp
          (C_holo_osgood P9Pt V _ hV (hΨ₁_hol q k) y₀ hy₀V).fderiv
      exact (hpd_ana.comp_of_eq hψ₂_cur hψ₂_0).mul (analyticAt_id.pow k)
    have ha_dcomp_vec : ∀ q : Fin 5,
        AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v q) 0 := fun q =>
      (ha_dcomp q).congr (hcomp_deriv_eq q).symm
    have hpt_eq : ∀ q : Fin 5, jetTrunc M (fun ε => φ (ε, z) q) =
        jetTrunc M (fun ε => ψ₁ (ε, ψ₂ (ε, z)) q) := fun q => C_6_jet_trunc_lift M (Φ z q)
    change jetTrunc M (fun ε => k5Alpha (φ (ε, z)) (fderiv ℂ (fun w => φ (ε, w)) z v)) = _
    unfold k5Alpha
    simp_rw [hφ_apply]
    have ha_φ21 : AnalyticAt ℂ (fun ε => φ (ε, z) 2 * fderiv ℂ (fun w => φ (ε, w) 1) z v) 0 :=
      (ha_φ 2).mul (ha_dφ 1)
    have ha_φ34 : AnalyticAt ℂ (fun ε => φ (ε, z) 3 * fderiv ℂ (fun w => φ (ε, w) 4) z v) 0 :=
      (ha_φ 3).mul (ha_dφ 4)
    have ha_φ021 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => φ (ε, w) 0) z v +
        φ (ε, z) 2 * fderiv ℂ (fun w => φ (ε, w) 1) z v) 0 :=
      (ha_dφ 0).add ha_φ21
    have ha_c21 : AnalyticAt ℂ (fun ε => ψ₁ (ε, ψ₂ (ε, z)) 2 *
        fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v 1) 0 :=
      (ha_comp 2).mul (ha_dcomp_vec 1)
    have ha_c34 : AnalyticAt ℂ (fun ε => ψ₁ (ε, ψ₂ (ε, z)) 3 *
        fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v 4) 0 :=
      (ha_comp 3).mul (ha_dcomp_vec 4)
    have ha_c021 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v 0 +
        ψ₁ (ε, ψ₂ (ε, z)) 2 * fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v 1) 0 :=
      (ha_dcomp_vec 0).add ha_c21
    rw [(C_6_jet_trunc_ring_hom M _ _ ha_φ021 ha_φ34).1,
      (C_6_jet_trunc_ring_hom M _ _ (ha_dφ 0) ha_φ21).1,
      (C_6_jet_trunc_ring_hom M _ _ (ha_φ 2) (ha_dφ 1)).2.1,
      (C_6_jet_trunc_ring_hom M _ _ (ha_φ 3) (ha_dφ 4)).2.1,
      (C_6_jet_trunc_ring_hom M _ _ ha_c021 ha_c34).1,
      (C_6_jet_trunc_ring_hom M _ _ (ha_dcomp_vec 0) ha_c21).1,
      (C_6_jet_trunc_ring_hom M _ _ (ha_comp 2) (ha_dcomp_vec 1)).2.1,
      (C_6_jet_trunc_ring_hom M _ _ (ha_comp 3) (ha_dcomp_vec 4)).2.1,
      hpt_eq 2, hpt_eq 3, hderiv_trunc 0, hderiv_trunc 1, hderiv_trunc 4,
      contactJetTrunc_congr M (hcomp_deriv_eq 0),
      contactJetTrunc_congr M (hcomp_deriv_eq 1),
      contactJetTrunc_congr M (hcomp_deriv_eq 4)]
  let F : ℂ × (Fin 10 → ℂ) → Fin 1 → ℂ := fun p _ =>
    let y := unpack10L p.2
    let u := unpack10R p.2
    let Dq : Fin 5 → ℂ := fun q =>
      ∑ d : Fin 5, u d * ∑ k ∈ Finset.range (M + 1), p9D d (fun w => jetCoeff M (Ψ₁ w q) k) y * p.1 ^ k
    Dq 0 + ψ₁ (p.1, y) 2 * Dq 1 + ψ₁ (p.1, y) 3 * Dq 4
  let G : ℂ × (Fin 10 → ℂ) → Fin 1 → ℂ := fun p _ =>
    jetLift M (μ₁ (unpack10L p.2)) p.1 * k5Alpha (unpack10L p.2) (unpack10R p.2)
  let Y : ℂ → Fin 10 → ℂ := fun ε => pack10 (ψ₂ (ε, z)) (fderiv ℂ (fun w => ψ₂ (ε, w)) z v)
  have hY_ana : AnalyticAt ℂ Y 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    dsimp only [Y, pack10]
    split_ifs with hi
    · exact (analyticAt_pi_iff.mp hψ₂_cur) ⟨i.val, hi⟩
    · have hrew : (fun ε => fderiv ℂ (fun w => ψ₂ (ε, w)) z v ⟨i.val - 5, by omega⟩) =
          fun ε => jetLift M (ft13JetDeriv M (fun w => Ψ₂ w ⟨i.val - 5, by omega⟩) z v) ε :=
        funext fun ε => by
          rw [fderiv_pi_apply_coord (hψ₂_diff_all ε) v ⟨i.val - 5, by omega⟩]
          exact fderiv_jetLift_eq_jetLift_jetDeriv M hU (hΨ₂_hol _) hz v ε
      rw [hrew]
      unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  have hY0L : unpack10L (Y 0) = y₀ := by
    dsimp only [Y]; rw [unpack10L_pack10, hψ₂_0]
  have hunpackL_ana : AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) => unpack10L p.2) (0, Y 0) :=
    analyticAt_pi_iff.mpr fun q =>
      ((ContinuousLinearMap.proj (⟨q.val, by omega⟩ : Fin 10) : (Fin 10 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        analyticAt_snd
  have hunpackR_ana : AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) => unpack10R p.2) (0, Y 0) :=
    analyticAt_pi_iff.mpr fun q =>
      ((ContinuousLinearMap.proj (⟨q.val + 5, by omega⟩ : Fin 10) : (Fin 10 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        analyticAt_snd
  have hF_ana : AnalyticAt ℂ F (0, Y 0) := by
    refine analyticAt_pi_iff.mpr fun _ => ?_
    have hDq_ana : ∀ q : Fin 5, AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) =>
        ∑ d : Fin 5, unpack10R p.2 d *
          ∑ k ∈ Finset.range (M + 1),
            p9D d (fun w => jetCoeff M (Ψ₁ w q) k) (unpack10L p.2) * p.1 ^ k) (0, Y 0) := by
      intro q
      refine Finset.analyticAt_fun_sum Finset.univ fun d _ => ?_
      have hu_d : AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) => unpack10R p.2 d) (0, Y 0) :=
        (analyticAt_pi_iff.mp hunpackR_ana) d
      refine hu_d.mul (Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun k _ => ?_)
      have hpd_ana : AnalyticAt ℂ (p9D d (fun w => jetCoeff M (Ψ₁ w q) k)) y₀ :=
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single d (1 : ℂ) : P9Pt)).analyticAt _).comp
          (C_holo_osgood P9Pt V _ hV (hΨ₁_hol q k) y₀ hy₀V).fderiv
      exact (hpd_ana.comp_of_eq hunpackL_ana hY0L).mul (analyticAt_fst.pow k)
    have hψ₁_p : ∀ q : Fin 5, AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) => ψ₁ (p.1, unpack10L p.2) q) (0, Y 0) :=
      fun q => ((analyticAt_pi_iff.mp hψ₁_ana) q).comp_of_eq (analyticAt_fst.prod hunpackL_ana)
        (Prod.ext rfl hY0L)
    exact ((hDq_ana 0).add ((hψ₁_p 2).mul (hDq_ana 1))).add ((hψ₁_p 3).mul (hDq_ana 4))
  have hG_ana : AnalyticAt ℂ G (0, Y 0) := by
    refine analyticAt_pi_iff.mpr fun _ => ?_
    have hμ_lift : AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) => jetLift M (μ₁ (unpack10L p.2)) p.1) (0, Y 0) := by
      have hrew : (fun p : ℂ × (Fin 10 → ℂ) => jetLift M (μ₁ (unpack10L p.2)) p.1) =
          fun p => ∑ k ∈ Finset.range (M + 1), jetCoeff M (μ₁ (unpack10L p.2)) k * p.1 ^ k :=
        funext fun p => jetLift_eq_sum M _ p.1
      rw [hrew]
      refine Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun k _ => ?_
      have hck : AnalyticAt ℂ (fun y => jetCoeff M (μ₁ y) k) y₀ :=
        C_holo_osgood P9Pt V _ hV (hμ₁_hol k) y₀ hy₀V
      exact (hck.comp_of_eq hunpackL_ana hY0L).mul (analyticAt_fst.pow k)
    have halp : AnalyticAt ℂ (fun p : ℂ × (Fin 10 → ℂ) => k5Alpha (unpack10L p.2) (unpack10R p.2)) (0, Y 0) :=
      (((analyticAt_pi_iff.mp hunpackR_ana) 0).add
        (((analyticAt_pi_iff.mp hunpackL_ana) 2).mul ((analyticAt_pi_iff.mp hunpackR_ana) 1))).add
        (((analyticAt_pi_iff.mp hunpackL_ana) 3).mul ((analyticAt_pi_iff.mp hunpackR_ana) 4))
    exact hμ_lift.mul halp
  have hFG_near : ∀ᶠ x : Fin 10 → ℂ in 𝓝 (Y 0),
      jetTruncVec M (fun ε => F (ε, x)) = jetTruncVec M (fun ε => G (ε, x)) := by
    have hunpack_cont : Continuous (unpack10L : (Fin 10 → ℂ) → P9Pt) :=
      continuous_pi fun q => continuous_apply (⟨q.val, by omega⟩ : Fin 10)
    have hnear : ∀ᶠ x : Fin 10 → ℂ in 𝓝 (Y 0), unpack10L x ∈ V :=
      hunpack_cont.continuousAt.tendsto.eventually (hV.mem_nhds (hY0L.symm ▸ hy₀V))
    filter_upwards [hnear] with x hx
    funext _
    let y := unpack10L x
    let u := unpack10R x
    have hy : y ∈ V := hx
    have hF_eq : (fun ε => F (ε, x) 0) = fun ε =>
        k5Alpha (ψ₁ (ε, y)) (fderiv ℂ (fun w => ψ₁ (ε, w)) y u) := by
      funext ε
      have hq_eq : ∀ q : Fin 5,
          fderiv ℂ (fun w => ψ₁ (ε, w)) y u q =
            ∑ d : Fin 5, u d * ∑ k ∈ Finset.range (M + 1),
              p9D d (fun w => jetCoeff M (Ψ₁ w q) k) y * ε ^ k := by
        intro q
        rw [fderiv_pi_apply_coord (hψ₁_diff_at ε y hy) u q,
          fderiv_eq_sum_p9D (differentiableAt_pi.mp (hψ₁_diff_at ε y hy) q)]
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1
        unfold p9D
        change fderiv ℂ (fun w => jetLift M (Ψ₁ w q) ε) y (Pi.single d 1) = _
        rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΨ₁_hol q) hy (Pi.single d 1) ε, jetLift_eq_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [jetCoeff_jetDeriv M _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      unfold F k5Alpha
      rw [hq_eq 0, hq_eq 1, hq_eq 4]
    have hG_eq : jetTrunc M (fun ε => G (ε, x) 0) =
        μ₁ y * algebraMap ℂ (JetAlgebra M) (k5Alpha y u) := by
      have hlift_a : AnalyticAt ℂ (fun ε => jetLift M (μ₁ y) ε) 0 := by
        unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
      change jetTrunc M (fun ε => jetLift M (μ₁ y) ε * k5Alpha y u) = _
      rw [(C_6_jet_trunc_ring_hom M _ _ hlift_a (analyticAt_const (v := k5Alpha y u))).2.1,
        (C_6_jet_trunc_ring_hom M _ _ hlift_a (analyticAt_const (v := k5Alpha y u))).2.2 (k5Alpha y u),
        C_6_jet_trunc_lift]
    change jetTrunc M (fun ε => F (ε, x) 0) = jetTrunc M (fun ε => G (ε, x) 0)
    rw [hF_eq, hG_eq]
    change jetTrunc M (fun ε => k5Alpha (fun q => jetLift M (Ψ₁ y q) ε)
      (fderiv ℂ (fun w q => jetLift M (Ψ₁ w q) ε) y u)) = _
    rw [← ft13_jetAlphaPullback_eq_trunc M hV hΨ₁_hol hy u]
    exact hμ₁_eq y hy u
  have hvec := congrFun (C_6_jet_multivariate_comp_vec (Fin 10) (Fin 1) M F G Y Y
    hY_ana hY_ana hF_ana hG_ana hFG_near rfl) 0
  have hFY_eq : (fun ε => F (ε, Y ε) 0) =ᶠ[𝓝 0]
      fun ε => k5Alpha (ψ₁ (ε, ψ₂ (ε, z))) (fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v) := by
    filter_upwards [hnear_V] with ε hε
    have hch := ((hψ₁_diff_at ε _ hε).hasFDerivAt.comp z (hψ₂_diff_all ε).hasFDerivAt).fderiv
    have hfv : fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v =
        fderiv ℂ (fun w => ψ₁ (ε, w)) (ψ₂ (ε, z)) (fderiv ℂ (fun w => ψ₂ (ε, w)) z v) :=
      congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hch
    have hq_eq : ∀ q : Fin 5,
        fderiv ℂ (fun w => ψ₁ (ε, ψ₂ (ε, w))) z v q =
          ∑ d : Fin 5, fderiv ℂ (fun w => ψ₂ (ε, w)) z v d *
            ∑ k ∈ Finset.range (M + 1),
              p9D d (fun w => jetCoeff M (Ψ₁ w q) k) (ψ₂ (ε, z)) * ε ^ k := by
      intro q
      rw [hfv, fderiv_pi_apply_coord (hψ₁_diff_at ε _ hε) _ q,
        fderiv_eq_sum_p9D (differentiableAt_pi.mp (hψ₁_diff_at ε _ hε) q)]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      unfold p9D
      change fderiv ℂ (fun w => jetLift M (Ψ₁ w q) ε) (ψ₂ (ε, z)) (Pi.single d 1) = _
      rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΨ₁_hol q) hε (Pi.single d 1) ε, jetLift_eq_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [jetCoeff_jetDeriv M _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    dsimp only [F, Y]
    rw [unpack10L_pack10, unpack10R_pack10]
    unfold k5Alpha
    rw [hq_eq 0, hq_eq 1, hq_eq 4]
  have hGY_eq : (fun ε => G (ε, Y ε) 0) =
      fun ε => jetLift M (μ₁ (ψ₂ (ε, z))) ε * k5Alpha (ψ₂ (ε, z)) (fderiv ℂ (fun w => ψ₂ (ε, w)) z v) := by
    funext ε
    dsimp only [G, Y]
    rw [unpack10L_pack10, unpack10R_pack10]
  have ha_μcomp : AnalyticAt ℂ (fun ε => jetLift M (μ₁ (ψ₂ (ε, z))) ε) 0 := by
    have hrew : (fun ε => jetLift M (μ₁ (ψ₂ (ε, z))) ε) =
        fun ε => ∑ k ∈ Finset.range (M + 1), jetCoeff M (μ₁ (ψ₂ (ε, z))) k * ε ^ k :=
      funext fun ε => jetLift_eq_sum M _ ε
    rw [hrew]
    refine Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun k _ => ?_
    have hck : AnalyticAt ℂ (fun y => jetCoeff M (μ₁ y) k) y₀ :=
      C_holo_osgood P9Pt V _ hV (hμ₁_hol k) y₀ hy₀V
    exact (hck.comp_of_eq hψ₂_cur hψ₂_0).mul (analyticAt_id.pow k)
  have ha_alp2 : AnalyticAt ℂ (fun ε => k5Alpha (ψ₂ (ε, z)) (fderiv ℂ (fun w => ψ₂ (ε, w)) z v)) 0 := by
    have hq_d : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => ψ₂ (ε, w)) z v q) 0 := by
      intro q
      have hrew : (fun ε => fderiv ℂ (fun w => ψ₂ (ε, w)) z v q) =
          fun ε => jetLift M (ft13JetDeriv M (fun w => Ψ₂ w q) z v) ε :=
        funext fun ε => by
          rw [fderiv_pi_apply_coord (hψ₂_diff_all ε) v q]
          exact fderiv_jetLift_eq_jetLift_jetDeriv M hU (hΨ₂_hol q) hz v ε
      rw [hrew]
      unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    have hq_p : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => ψ₂ (ε, z) q) 0 := fun q =>
      (analyticAt_pi_iff.mp hψ₂_cur) q
    unfold k5Alpha
    exact ((hq_d 0).add ((hq_p 2).mul (hq_d 1))).add ((hq_p 3).mul (hq_d 4))
  rw [hφ_pull, ← contactJetTrunc_congr M hFY_eq]
  change jetTruncVec M (fun ε => F (ε, Y ε)) 0 = _
  rw [hvec]
  change jetTrunc M (fun ε => G (ε, Y ε) 0) = _
  rw [hGY_eq, (C_6_jet_trunc_ring_hom M _ _ ha_μcomp ha_alp2).2.1]
  change jetTrunc M (fun ε => jetLift M (μ₁ (fun q => jetLift M (Ψ₂ z q) ε)) ε) *
      jetTrunc M (fun ε => k5Alpha (fun q => jetLift M (Ψ₂ z q) ε)
        (fderiv ℂ (fun w q => jetLift M (Ψ₂ w q) ε) z v)) = _
  rw [← ft13_jetAlphaPullback_eq_trunc M hU hΨ₂_hol hz v]

private theorem jetScalarComp_hol [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] {M : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    {μ : P9Pt → JetAlgebra M} (hμ : JetHolomorphicOn M μ V)
    {Ψ₂ : P9Pt → Fin 5 → JetAlgebra M} (hΨ₂ : ∀ q, JetHolomorphicOn M (fun z => Ψ₂ z q) U)
    (hmaps : ∀ z ∈ U, stagePointJetBody M (Ψ₂ z) ∈ V) :
    JetHolomorphicOn M (fun z => jetTrunc M (fun ε => jetLift M (μ (fun q => jetLift M (Ψ₂ z q) ε)) ε)) U := by
  let f : P9Pt → Fin 5 → JetAlgebra M := fun y _ => μ y
  have hf : ∀ d, JetHolomorphicOn M (fun y => f y d) V := fun _ => hμ
  exact ft13_generationPointComp_hol M f Ψ₂ hU hV hΨ₂ hf hmaps 0

private theorem ft13_formalContact_comp [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] {M : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    {Ψ₁ Ψ₂ : P9Pt → Fin 5 → JetAlgebra M}
    (hΨ₁_hol : ∀ q, JetHolomorphicOn M (fun y => Ψ₁ y q) V)
    (hΨ₂_hol : ∀ q, JetHolomorphicOn M (fun z => Ψ₂ z q) U)
    (hmaps : ∀ z ∈ U, stagePointJetBody M (Ψ₂ z) ∈ V)
    (hΨ₁_c : FT13IsFormalContactMap M Ψ₁ V) (hΨ₂_c : FT13IsFormalContactMap M Ψ₂ U) :
    FT13IsFormalContactMap M (generationPointComp M Ψ₁ Ψ₂) U := by
  obtain ⟨μ₁, hμ₁_hol, hμ₁_ne, hμ₁_eq⟩ := hΨ₁_c
  obtain ⟨μ₂, hμ₂_hol, hμ₂_ne, hμ₂_eq⟩ := hΨ₂_c
  let ν : P9Pt → JetAlgebra M := fun z =>
    jetTrunc M (fun ε => jetLift M (μ₁ (fun q => jetLift M (Ψ₂ z q) ε)) ε)
  refine ⟨fun z => ν z * μ₂ z,
    jetHolomorphicOn_mul (jetScalarComp_hol hU hV hμ₁_hol hΨ₂_hol hmaps) hμ₂_hol, ?_, ?_⟩
  · intro z hz
    rw [map_mul, C_6_jet_trunc_residue, jetLift_zero_is_residue]
    have hbody : (fun q => jetLift M (Ψ₂ z q) 0) = stagePointJetBody M (Ψ₂ z) :=
      funext fun q => jetLift_zero_is_residue M (Ψ₂ z q)
    rw [hbody]
    exact mul_ne_zero (hμ₁_ne _ (hmaps z hz)) (hμ₂_ne z hz)
  · intro z hz v
    rw [ft13_jetAlphaPullback_comp hU hV hΨ₁_hol hΨ₂_hol hmaps hμ₁_hol hμ₁_eq hz v,
      hμ₂_eq z hz v, mul_assoc]

private theorem ft13_formalContact_inv [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] {M : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : P9Pt → Fin 5 → JetAlgebra M}
    (hΦ_hol : ∀ q, JetHolomorphicOn M (fun y => Φ y q) U)
    (hΨ_hol : ∀ q, JetHolomorphicOn M (fun z => Ψ z q) V)
    (hmaps : ∀ z ∈ V, stagePointJetBody M (Ψ z) ∈ U)
    (hΦ_c : FT13IsFormalContactMap M Φ U)
    (hinv : ∀ z ∈ V, ∀ q, generationPointComp M Φ Ψ z q = algebraMap ℂ (JetAlgebra M) (z q)) :
    FT13IsFormalContactMap M Ψ V := by
  obtain ⟨μ, hμ_hol, hμ_ne, hμ_eq⟩ := hΦ_c
  let ν : P9Pt → JetAlgebra M := fun z =>
    jetTrunc M (fun ε => jetLift M (μ (fun q => jetLift M (Ψ z q) ε)) ε)
  have hν_hol : JetHolomorphicOn M ν V := jetScalarComp_hol hV hU hμ_hol hΨ_hol hmaps
  have hν_ne : ∀ z ∈ V, residue M (ν z) ≠ 0 := by
    intro z hz
    rw [C_6_jet_trunc_residue, jetLift_zero_is_residue]
    have hbody : (fun q => jetLift M (Ψ z q) 0) = stagePointJetBody M (Ψ z) :=
      funext fun q => jetLift_zero_is_residue M (Ψ z q)
    rw [hbody]
    exact hμ_ne _ (hmaps z hz)
  refine ⟨fun z => ft13JetInv M (ν z), ft13_jetInv_hol hν_hol hν_ne,
    fun z hz => by rw [ft13_jetInv_residue (hν_ne z hz)]; exact inv_ne_zero (hν_ne z hz), ?_⟩
  intro z hz v
  have hcomp := ft13_jetAlphaPullback_comp hV hU hΦ_hol hΨ_hol hmaps hμ_hol hμ_eq hz v
  have hid_nhds : generationPointComp M Φ Ψ =ᶠ[𝓝 z] fun w q => algebraMap ℂ (JetAlgebra M) (w q) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact funext fun q => hinv w hw q
  have hlhs : ft13JetAlphaPullback M (generationPointComp M Φ Ψ) z v =
      algebraMap ℂ (JetAlgebra M) (k5Alpha z v) := by
    rw [ft13_jetAlphaPullback_congr M hid_nhds v]
    unfold ft13JetAlphaPullback
    rw [ft13_jetDeriv_algebraMap, ft13_jetDeriv_algebraMap, ft13_jetDeriv_algebraMap]
    have hfd : ∀ q : Fin 5, fderiv ℂ (fun w : P9Pt => w q) z v = v q := fun q => by
      have : (fun w : P9Pt => w q) = (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) := rfl
      rw [this, ContinuousLinearMap.fderiv]; rfl
    rw [hfd 0, hfd 1, hfd 4, ← map_mul, ← map_mul, ← map_add, ← map_add]
    rfl
  rw [hlhs] at hcomp
  calc ft13JetAlphaPullback M Ψ z v
      = (ft13JetInv M (ν z) * ν z) * ft13JetAlphaPullback M Ψ z v := by
        rw [ft13_jetInv_mul (hν_ne z hz), one_mul]
    _ = ft13JetInv M (ν z) * (ν z * ft13JetAlphaPullback M Ψ z v) := by rw [mul_assoc]
    _ = ft13JetInv M (ν z) * algebraMap ℂ (JetAlgebra M) (k5Alpha z v) := by rw [← hcomp]

private def ft13FlowOp (M : ℕ) (h : ℕ → P9Pt → ℂ) (t : ℂ) (f : P9Pt → JetAlgebra M) (w : P9Pt) :
    JetAlgebra M :=
  ∑ n ∈ Finset.range (M + 1),
    algebraMap ℂ (JetAlgebra M) (((-t) ^ n) / (n.factorial : ℂ)) *
      ((generationLogAction M h)^[n]) f w

private def ft13FlowAntideriv (M : ℕ) (h : ℕ → P9Pt → ℂ) (t : ℂ) (g : P9Pt → JetAlgebra M)
    (w : P9Pt) : JetAlgebra M :=
  ∑ n ∈ Finset.range (M + 1),
    algebraMap ℂ (JetAlgebra M) (-((-t) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
      ((generationLogAction M h)^[n]) g w

private def ft13FlowMap (M : ℕ) (h : ℕ → P9Pt → ℂ) (t : ℂ) (w : P9Pt) (q : Fin 5) : JetAlgebra M :=
  ft13FlowOp M h t (fun y => algebraMap ℂ (JetAlgebra M) (y q)) w

private def ft13FlowPoly (M : ℕ) (h : ℕ → P9Pt → ℂ) (t ε : ℂ) (w : P9Pt) (q : Fin 5) : ℂ :=
  jetLift M (ft13FlowMap M h t w q) ε

private def ft13FlowField (M : ℕ) (h : ℕ → P9Pt → ℂ) (ε : ℂ) (y : P9Pt) (q : Fin 5) : ℂ :=
  ∑ r ∈ Finset.range M, p81ContactVector (h (r + 1)) y q * ε ^ (r + 1)

private theorem p9ContactField_eq_fderiv {h f : P9Pt → ℂ} {w : P9Pt} (hf : DifferentiableAt ℂ f w) :
    p9ContactField h f w = fderiv ℂ f w (p81ContactVector h w) := by
  rw [fderiv_eq_sum_p9D hf, Fin.sum_univ_five]
  simp only [p9ContactField, p81ContactVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem p9ContactField_coord (h : P9Pt → ℂ) (w : P9Pt) (q : Fin 5) :
    p9ContactField h (fun y : P9Pt => y q) w = p81ContactVector h w q := by
  have hd : DifferentiableAt ℂ (fun y : P9Pt => y q) w := differentiableAt_apply q w
  rw [p9ContactField_eq_fderiv hd]
  have hclm : (fun y : P9Pt => y q) = (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) := rfl
  rw [hclm, ContinuousLinearMap.fderiv]
  rfl

private theorem p9ContactField_add {h f g : P9Pt → ℂ} {w : P9Pt}
    (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) :
    p9ContactField h (fun y => f y + g y) w = p9ContactField h f w + p9ContactField h g w := by
  have hfg : DifferentiableAt ℂ (fun y => f y + g y) w := hf.add hg
  rw [p9ContactField_eq_fderiv hfg, p9ContactField_eq_fderiv hf,
    p9ContactField_eq_fderiv hg, fderiv_fun_add hf hg]
  rfl

private theorem p9ContactField_const_mul (h : P9Pt → ℂ) (c : ℂ) {f : P9Pt → ℂ} {w : P9Pt}
    (hf : DifferentiableAt ℂ f w) :
    p9ContactField h (fun y => c * f y) w = c * p9ContactField h f w := by
  rw [p9ContactField_eq_fderiv (hf.const_mul c), p9ContactField_eq_fderiv hf,
    (hf.hasFDerivAt.const_mul c).fderiv]
  exact smul_eq_mul c _

private theorem p9ContactField_zero_fun (h : P9Pt → ℂ) (w : P9Pt) :
    p9ContactField h (fun _ => 0) w = 0 := by
  simp [p9ContactField, p9D]

private theorem p9D_differentiableOn_local [FT13ZeroLiftContactHyp T_holo_osgood] {U : Set P9Pt} (hU : IsOpen U) {f : P9Pt → ℂ}
    (hf : DifferentiableOn ℂ f U) (d : Fin 5) : DifferentiableOn ℂ (p9D d f) U := by
  have hana := C_holo_osgood P9Pt U f hU hf
  intro x hx
  exact (((ContinuousLinearMap.apply ℂ ℂ (Pi.single d (1 : ℂ) : P9Pt)).analyticAt _).comp
    (hana x hx).fderiv).differentiableAt.differentiableWithinAt

private theorem p9ContactField_differentiableOn_local [FT13ZeroLiftContactHyp T_holo_osgood] {U : Set P9Pt} (hU : IsOpen U)
    {h f : P9Pt → ℂ} (hh : DifferentiableOn ℂ h U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (p9ContactField h f) U := by
  have hc : ∀ d : Fin 5, DifferentiableOn ℂ (fun x : P9Pt => x d) U :=
    fun d => (differentiable_apply d).differentiableOn
  have dh : ∀ d : Fin 5, DifferentiableOn ℂ (p9D d h) U := fun d => p9D_differentiableOn_local hU hh d
  have df : ∀ d : Fin 5, DifferentiableOn ℂ (p9D d f) U := fun d => p9D_differentiableOn_local hU hf d
  unfold p9ContactField
  exact ((((hh.sub ((hc 2).mul (dh 2))).sub ((hc 3).mul (dh 3))).mul (df 0)).add
    ((dh 2).mul (df 1))).add
    (((dh 3).mul (df 4)).add
      ((((hc 2).mul (dh 0)).sub (dh 1)).mul (df 2)) |>.add
      ((((hc 3).mul (dh 0)).sub (dh 4)).mul (df 3))) |>.congr fun _ _ => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring

private theorem generationLogAction_hol_local [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) {V : Set P9Pt}
    (hV : IsOpen V) (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V)
    {f : P9Pt → JetAlgebra M} (hf : JetHolomorphicOn M f V) :
    JetHolomorphicOn M (generationLogAction M h f) V := by
  intro r
  by_cases hr : r ≤ M
  · have hrew : (fun z => jetCoeff M (generationLogAction M h f z) r) =
        fun z => ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M + 1),
          if r = a + 1 + b then p9ContactField (h (a + 1)) (fun w => jetCoeff M (f w) b) z else 0 :=
      funext fun z => hamiltonianLogSlice_coeff C_5_jet_coeff_basic M r hr _
    rw [hrew]
    refine DifferentiableOn.fun_sum fun a ha => DifferentiableOn.fun_sum fun b _ => ?_
    by_cases heq : r = a + 1 + b
    · simp only [heq, ↓reduceIte]
      have ha_lt : a < M := Finset.mem_range.mp ha
      exact p9ContactField_differentiableOn_local hV (hh (a + 1) (by omega) (by omega)) (hf b)
    · simp only [heq, ↓reduceIte]
      exact differentiableOn_const 0
  · have hzero : (fun z => jetCoeff M (generationLogAction M h f z) r) = fun _ => 0 :=
      funext fun z => (C_5_jet_coeff_basic M).2.2.1 _ r (Nat.lt_of_not_ge hr)
    rw [hzero]
    exact differentiableOn_const 0

private theorem generationLogAction_congr_on {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt}
    (hV : IsOpen V) {f g : P9Pt → JetAlgebra M} (heq : ∀ w ∈ V, f w = g w)
    {z : P9Pt} (hz : z ∈ V) :
    generationLogAction M h f z = generationLogAction M h g z := by
  unfold generationLogAction
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hl : (fun w => jetCoeff M (f w) l) =ᶠ[𝓝 z] fun w => jetCoeff M (g w) l := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact congrArg (fun a => jetCoeff M a l) (heq w hw)
  have hdf : fderiv ℂ (fun w => jetCoeff M (f w) l) z = fderiv ℂ (fun w => jetCoeff M (g w) l) z :=
    hl.fderiv_eq
  simp only [p9ContactField, p9D, hdf]

private theorem generationLogAction_add_on [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt}
    (hV : IsOpen V) {f g : P9Pt → JetAlgebra M}
    (hf : JetHolomorphicOn M f V) (hg : JetHolomorphicOn M g V) {z : P9Pt} (hz : z ∈ V) :
    generationLogAction M h (fun w => f w + g w) z =
      generationLogAction M h f z + generationLogAction M h g z := by
  unfold generationLogAction
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hrew : (fun w => jetCoeff M (f w + g w) l) = fun w => jetCoeff M (f w) l + jetCoeff M (g w) l :=
    funext fun w => (C_5_jet_coeff_basic M).1 (f w) (g w) l
  rw [hrew, p9ContactField_add ((hf l).differentiableAt (hV.mem_nhds hz))
    ((hg l).differentiableAt (hV.mem_nhds hz)), map_add, add_mul]

private theorem generationLogAction_sum_on [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] {ι : Type*} {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt}
    (hV : IsOpen V) (s : Finset ι) {f : ι → P9Pt → JetAlgebra M}
    (hf : ∀ i ∈ s, JetHolomorphicOn M (f i) V) {z : P9Pt} (hz : z ∈ V) :
    generationLogAction M h (fun w => ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, generationLogAction M h (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold generationLogAction
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    have h0 : (fun _ : P9Pt => jetCoeff M 0 l) = fun _ => 0 := funext fun _ => jetCoeff_zero M l
    rw [h0, p9ContactField_zero_fun, map_zero, zero_mul]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, JetHolomorphicOn M (f i) V := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_hol := jetHolomorphicOn_sum s h2
    have hrew : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w :=
      funext fun w => Finset.sum_insert ha
    rw [hrew, generationLogAction_add_on hV h1 hsum_hol hz, ih h2, Finset.sum_insert ha]

private theorem jetCoeff_parameter_pow_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M m : ℕ) (a : JetAlgebra M) {r : ℕ} (hr : r ≤ M) :
    jetCoeff M (parameter M ^ m * a) r = if m ≤ r then jetCoeff M a (r - m) else 0 := by
  rw [jetCoeff_mul M (parameter M ^ m) a hr]
  by_cases hm : m ≤ r
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m m (hm.trans hr)]
      simp only [↓reduceIte, one_mul]
    · intro i hi him
      have hi_le : i ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hr
      by_cases hmM : m ≤ M
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m i hmM]
        simp only [him, ↓reduceIte, zero_mul]
      · omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hmM : m ≤ M
    · have him : i ≠ m := by omega
      rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m i hmM]
      simp only [him, ↓reduceIte, zero_mul]
    · rw [parameter_pow_eq_zero_of_gt M m (Nat.lt_of_not_ge hmM), jetCoeff_zero, zero_mul]

private theorem generationLogAction_param_pow_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M m : ℕ) (h : ℕ → P9Pt → ℂ)
    (g : P9Pt → JetAlgebra M) (z : P9Pt) :
    generationLogAction M h (fun w => parameter M ^ m * g w) z =
      parameter M ^ m * generationLogAction M h g z := by
  unfold generationLogAction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [jetCoeff_sum, jetCoeff_sum]
  have hL : ∀ l ∈ Finset.range (M + 1),
      jetCoeff M (algebraMap ℂ (JetAlgebra M)
          (p9ContactField (h (k + 1)) (fun w => jetCoeff M (parameter M ^ m * g w) l) z) *
        parameter M ^ (k + 1 + l)) r =
      if r = k + 1 + l ∧ m ≤ l then
        p9ContactField (h (k + 1)) (fun w => jetCoeff M (g w) (l - m)) z else 0 := by
    intro l hl
    have hl_le : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hcoeff_fun : (fun w => jetCoeff M (parameter M ^ m * g w) l) =
        fun w => if m ≤ l then jetCoeff M (g w) (l - m) else 0 :=
      funext fun w => jetCoeff_parameter_pow_mul M m (g w) hl_le
    rw [hcoeff_fun]
    by_cases hml : m ≤ l
    · simp only [hml, ↓reduceIte, and_true]
      by_cases hkl : k + 1 + l ≤ M
      · rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
          (C_5_jet_coeff_basic M).2.2.2.2.1 _ r hkl]
        split_ifs <;> ring
      · have hne : r ≠ k + 1 + l := by omega
        rw [parameter_pow_eq_zero_of_gt M _ (Nat.lt_of_not_ge hkl), mul_zero, jetCoeff_zero]
        simp only [hne, ↓reduceIte]
    · simp only [hml, ↓reduceIte, and_false, p9ContactField_zero_fun, map_zero, zero_mul,
        jetCoeff_zero]
  have hR : ∀ l' ∈ Finset.range (M + 1),
      jetCoeff M (parameter M ^ m *
        (algebraMap ℂ (JetAlgebra M) (p9ContactField (h (k + 1)) (fun w => jetCoeff M (g w) l') z) *
          parameter M ^ (k + 1 + l'))) r =
      if r = m + (k + 1 + l') then
        p9ContactField (h (k + 1)) (fun w => jetCoeff M (g w) l') z else 0 := by
    intro l' _
    have hrew : parameter M ^ m *
        (algebraMap ℂ (JetAlgebra M) (p9ContactField (h (k + 1)) (fun w => jetCoeff M (g w) l') z) *
          parameter M ^ (k + 1 + l')) =
        (p9ContactField (h (k + 1)) (fun w => jetCoeff M (g w) l') z) •
          parameter M ^ (m + (k + 1 + l')) := by
      rw [Algebra.smul_def, pow_add]
      ring
    rw [hrew, (C_5_jet_coeff_basic M).2.1]
    by_cases hbig : m + (k + 1 + l') ≤ M
    · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 _ r hbig]
      split_ifs <;> ring
    · have hne : r ≠ m + (k + 1 + l') := by omega
      rw [parameter_pow_eq_zero_of_gt M _ (Nat.lt_of_not_ge hbig), jetCoeff_zero, mul_zero]
      simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  by_cases hcond : m + (k + 1) ≤ r
  · rw [Finset.sum_eq_single (r - (k + 1))]
    · rw [Finset.sum_eq_single (r - (k + 1) - m)]
      · have h1 : (r = k + 1 + (r - (k + 1)) ∧ m ≤ r - (k + 1)) = True := eq_true (by omega)
        have h2 : (r = m + (k + 1 + (r - (k + 1) - m))) = True := eq_true (by omega)
        simp only [h1, h2, ↓reduceIte]
      · intro l' _ hne
        have h2 : r ≠ m + (k + 1 + l') := by omega
        simp only [h2, ↓reduceIte]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro l _ hne
      have h1 : ¬ (r = k + 1 + l ∧ m ≤ l) := by omega
      simp only [h1, ↓reduceIte]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro l' _
      have h2 : r ≠ m + (k + 1 + l') := by omega
      simp only [h2, ↓reduceIte]
    · intro l _
      have h1 : ¬ (r = k + 1 + l ∧ m ≤ l) := by omega
      simp only [h1, ↓reduceIte]

private theorem generationLogAction_iterate_param_pow_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M m : ℕ) (h : ℕ → P9Pt → ℂ)
    (g : P9Pt → JetAlgebra M) (n : ℕ) :
    ((generationLogAction M h)^[n]) (fun w => parameter M ^ m * g w) =
      fun w => parameter M ^ m * ((generationLogAction M h)^[n]) g w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext w
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact generationLogAction_param_pow_mul M m h _ w

private theorem ft13_flowOp_param_pow_mul [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M m : ℕ) (h : ℕ → P9Pt → ℂ) (t : ℂ)
    (g : P9Pt → JetAlgebra M) (w : P9Pt) :
    ft13FlowOp M h t (fun y => parameter M ^ m * g y) w =
      parameter M ^ m * ft13FlowOp M h t g w := by
  unfold ft13FlowOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [generationLogAction_iterate_param_pow_mul]
  ring

private theorem generationLogAction_iterate_congr_on {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt}
    (hV : IsOpen V) {f g : P9Pt → JetAlgebra M} (heq : ∀ w ∈ V, f w = g w) (n : ℕ) :
    ∀ w ∈ V, ((generationLogAction M h)^[n]) f w = ((generationLogAction M h)^[n]) g w := by
  induction n with
  | zero => exact heq
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact generationLogAction_congr_on hV ih hw

private theorem generationLogAction_iterate_sum_on [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] {ι : Type*} {M : ℕ} {h : ℕ → P9Pt → ℂ}
    {V : Set P9Pt} (hV : IsOpen V) (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V)
    (s : Finset ι) {f : ι → P9Pt → JetAlgebra M}
    (hf : ∀ i ∈ s, JetHolomorphicOn M (f i) V) (n : ℕ) :
    (∀ i ∈ s, JetHolomorphicOn M (((generationLogAction M h)^[n]) (f i)) V) ∧
    ∀ w ∈ V, ((generationLogAction M h)^[n]) (fun y => ∑ i ∈ s, f i y) w =
      ∑ i ∈ s, ((generationLogAction M h)^[n]) (f i) w := by
  induction n with
  | zero => exact ⟨hf, fun _ _ => rfl⟩
  | succ n ih =>
    refine ⟨fun i hi => by
        rw [Function.iterate_succ_apply']
        exact generationLogAction_hol_local M h hV hh (ih.1 i hi),
      fun w hw => ?_⟩
    rw [Function.iterate_succ_apply', generationLogAction_congr_on hV ih.2 hw,
      generationLogAction_sum_on hV s ih.1 hw]
    exact Finset.sum_congr rfl fun i _ =>
      (congrFun (Function.iterate_succ_apply' (generationLogAction M h) n (f i)) w).symm

private theorem ft13_flowOp_sum_on [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] {ι : Type*} {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt}
    (hV : IsOpen V) (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V)
    (t : ℂ) (s : Finset ι) {f : ι → P9Pt → JetAlgebra M}
    (hf : ∀ i ∈ s, JetHolomorphicOn M (f i) V) {w : P9Pt} (hw : w ∈ V) :
    ft13FlowOp M h t (fun y => ∑ i ∈ s, f i y) w = ∑ i ∈ s, ft13FlowOp M h t (f i) w := by
  unfold ft13FlowOp
  calc ∑ n ∈ Finset.range (M + 1),
          algebraMap ℂ (JetAlgebra M) (((-t) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction M h)^[n]) (fun y => ∑ i ∈ s, f i y) w
      = ∑ n ∈ Finset.range (M + 1),
          algebraMap ℂ (JetAlgebra M) (((-t) ^ n) / (n.factorial : ℂ)) *
            ∑ i ∈ s, ((generationLogAction M h)^[n]) (f i) w :=
        Finset.sum_congr rfl fun n _ => by
          rw [(generationLogAction_iterate_sum_on hV hh s hf n).2 w hw]
    _ = ∑ n ∈ Finset.range (M + 1), ∑ i ∈ s,
          algebraMap ℂ (JetAlgebra M) (((-t) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction M h)^[n]) (f i) w :=
        Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, ft13FlowOp M h t (f i) w := Finset.sum_comm

private theorem ft13_flowOp_congr_on {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt}
    (hV : IsOpen V) (t : ℂ) {f g : P9Pt → JetAlgebra M} (heq : ∀ w ∈ V, f w = g w)
    {z : P9Pt} (hz : z ∈ V) :
    ft13FlowOp M h t f z = ft13FlowOp M h t g z := by
  unfold ft13FlowOp
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [generationLogAction_iterate_congr_on hV heq n z hz]

private theorem ft13_flowOp_hol [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] {M : ℕ} {h : ℕ → P9Pt → ℂ} {V : Set P9Pt} (hV : IsOpen V)
    (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) (t : ℂ)
    {f : P9Pt → JetAlgebra M} (hf : JetHolomorphicOn M f V) :
    JetHolomorphicOn M (ft13FlowOp M h t f) V := by
  have hiter : ∀ n : ℕ, JetHolomorphicOn M (((generationLogAction M h)^[n]) f) V := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact generationLogAction_hol_local M h hV hh ih
  exact jetHolomorphicOn_sum (Finset.range (M + 1)) fun n _ =>
    jetHolomorphicOn_mul (jetHolomorphicOn_algebraMap (differentiableOn_const _)) (hiter n)

private theorem ft13_flowOp_derivT [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M)
    (w : P9Pt) (t : ℂ) :
    (∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (ft13FlowOp M h s f w) k)) ∧
    ft13JetDerivT M (fun s => ft13FlowOp M h s f w) t =
      -ft13FlowOp M h t (generationLogAction M h f) w := by
  have hterm_diff : ∀ n : ℕ, ∀ k ≤ M,
      Differentiable ℂ (fun s : ℂ =>
        jetCoeff M (algebraMap ℂ (JetAlgebra M) (((-s) ^ n) / (n.factorial : ℂ)) *
          ((generationLogAction M h)^[n]) f w) k) := by
    intro n k _
    have hrew : (fun s : ℂ =>
        jetCoeff M (algebraMap ℂ (JetAlgebra M) (((-s) ^ n) / (n.factorial : ℂ)) *
          ((generationLogAction M h)^[n]) f w) k) =
        fun s => (((-s) ^ n) / (n.factorial : ℂ)) *
          jetCoeff M (((generationLogAction M h)^[n]) f w) k :=
      funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    exact (((differentiable_id.neg.pow n).div_const _)).mul (differentiable_const _)
  have hall_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (ft13FlowOp M h s f w) k) := by
    intro k hk
    have hrew : (fun s => jetCoeff M (ft13FlowOp M h s f w) k) =
        fun s => ∑ n ∈ Finset.range (M + 1),
          jetCoeff M (algebraMap ℂ (JetAlgebra M) (((-s) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction M h)^[n]) f w) k :=
      funext fun s => jetCoeff_sum M k _ _
    rw [hrew]
    exact Differentiable.fun_sum fun n _ => hterm_diff n k hk
  refine ⟨hall_diff, ?_⟩
  unfold ft13FlowOp
  rw [ft13_jetDerivT_sum (Finset.range (M + 1)) (fun n _ k hk => hterm_diff n k hk t)]
  have hterm_d : ∀ n ∈ Finset.range (M + 1),
      ft13JetDerivT M (fun s => algebraMap ℂ (JetAlgebra M) (((-s) ^ n) / (n.factorial : ℂ)) *
        ((generationLogAction M h)^[n]) f w) t =
      if n = 0 then 0 else
        -(algebraMap ℂ (JetAlgebra M) (((-t) ^ (n - 1)) / ((n - 1).factorial : ℂ)) *
          ((generationLogAction M h)^[n]) f w) := by
    intro n _
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro r hr
    rw [jetCoeff_jetDerivT M _ t hr]
    have hrew : (fun s => jetCoeff M (algebraMap ℂ (JetAlgebra M) (((-s) ^ n) / (n.factorial : ℂ)) *
        ((generationLogAction M h)^[n]) f w) r) =
        fun s => (((-s) ^ n) / (n.factorial : ℂ)) *
          jetCoeff M (((generationLogAction M h)^[n]) f w) r :=
      funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    cases n with
    | zero =>
      simp [jetCoeff_zero]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, jetCoeff_neg]
      rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
      have hpow_d : HasDerivAt (fun s : ℂ => (-s) ^ (n + 1))
          (-(((n + 1 : ℕ) : ℂ) * (-t) ^ n)) t := by
        have h1 : HasDerivAt (fun s : ℂ => (-s) ^ (n + 1))
            (((n + 1 : ℕ) : ℂ) * (-t) ^ (n + 1 - 1) * (-1)) t :=
          (hasDerivAt_id' t).neg.pow (n + 1)
        convert h1 using 1
        simp only [Nat.add_sub_cancel]
        ring
      have hdiv_d := (hpow_d.div_const ((n + 1).factorial : ℂ)).mul_const
        (jetCoeff M (((generationLogAction M h)^[n + 1]) f w) r)
      rw [hdiv_d.deriv]
      have hfac : (-(((n + 1 : ℕ) : ℂ) * (-t) ^ n)) / ((n + 1).factorial : ℂ) =
          -((-t) ^ n / (n.factorial : ℂ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hne]
      rw [hfac]
      ring
  rw [Finset.sum_congr rfl hterm_d, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_range_succ]
  have hnil1 : ((generationLogAction M h)^[M + 1]) f w = 0 :=
    generationLogAction_nilpotent C_5_jet_coeff_basic M h f w
  have hnil2 : ((generationLogAction M h)^[M]) (generationLogAction M h f) w = 0 := by
    rw [← congrFun (Function.iterate_succ_apply (generationLogAction M h) M f) w]
    exact hnil1
  rw [hnil2, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Function.iterate_succ_apply]

private theorem ft13_flowAntideriv_derivT [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] (M : ℕ) (h : ℕ → P9Pt → ℂ) (g : P9Pt → JetAlgebra M)
    (w : P9Pt) (t : ℂ) :
    (∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (ft13FlowAntideriv M h s g w) k)) ∧
    ft13JetDerivT M (fun s => ft13FlowAntideriv M h s g w) t = ft13FlowOp M h t g w := by
  have hterm_diff : ∀ n : ℕ, ∀ k ≤ M,
      Differentiable ℂ (fun s : ℂ =>
        jetCoeff M (algebraMap ℂ (JetAlgebra M) (-((-s) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
          ((generationLogAction M h)^[n]) g w) k) := by
    intro n k _
    have hrew : (fun s : ℂ =>
        jetCoeff M (algebraMap ℂ (JetAlgebra M) (-((-s) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
          ((generationLogAction M h)^[n]) g w) k) =
        fun s => (-((-s) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
          jetCoeff M (((generationLogAction M h)^[n]) g w) k :=
      funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    exact ((((differentiable_id.neg.pow (n + 1)).neg).div_const _)).mul (differentiable_const _)
  have hall_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (ft13FlowAntideriv M h s g w) k) := by
    intro k hk
    have hrew : (fun s => jetCoeff M (ft13FlowAntideriv M h s g w) k) =
        fun s => ∑ n ∈ Finset.range (M + 1),
          jetCoeff M (algebraMap ℂ (JetAlgebra M) (-((-s) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
            ((generationLogAction M h)^[n]) g w) k :=
      funext fun s => jetCoeff_sum M k _ _
    rw [hrew]
    exact Differentiable.fun_sum fun n _ => hterm_diff n k hk
  refine ⟨hall_diff, ?_⟩
  unfold ft13FlowAntideriv ft13FlowOp
  rw [ft13_jetDerivT_sum (Finset.range (M + 1)) (fun n _ k hk => hterm_diff n k hk t)]
  refine Finset.sum_congr rfl fun n _ => ?_
  apply (C_5_jet_coeff_basic M).2.2.2.2.2
  intro r hr
  rw [jetCoeff_jetDerivT M _ t hr]
  have hrew : (fun s => jetCoeff M
      (algebraMap ℂ (JetAlgebra M) (-((-s) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
        ((generationLogAction M h)^[n]) g w) r) =
      fun s => (-((-s) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
        jetCoeff M (((generationLogAction M h)^[n]) g w) r :=
    funext fun s => by rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
  rw [hrew, ← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
  have hpow_d : HasDerivAt (fun s : ℂ => -((-s) ^ (n + 1)))
      (((n + 1 : ℕ) : ℂ) * (-t) ^ n) t := by
    have h1 : HasDerivAt (fun s : ℂ => -((-s) ^ (n + 1)))
        (-(((n + 1 : ℕ) : ℂ) * (-t) ^ (n + 1 - 1) * (-1))) t :=
      ((hasDerivAt_id' t).neg.pow (n + 1)).neg
    convert h1 using 1
    simp only [Nat.add_sub_cancel]
    ring
  have hdiv_d := (hpow_d.div_const ((n + 1).factorial : ℂ)).mul_const
    (jetCoeff M (((generationLogAction M h)^[n]) g w) r)
  rw [hdiv_d.deriv]
  have hfac : (((n + 1 : ℕ) : ℂ) * (-t) ^ n) / ((n + 1).factorial : ℂ) =
      (-t) ^ n / (n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hne]
  rw [hfac]

private theorem ft13_flowOp_zero_t (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M) (w : P9Pt) :
    ft13FlowOp M h 0 f w = f w := by
  unfold ft13FlowOp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    simp [zero_pow hn]
  · simp

private theorem ft13_flowOp_residue (M : ℕ) (h : ℕ → P9Pt → ℂ) (t : ℂ)
    (f : P9Pt → JetAlgebra M) (w : P9Pt) :
    residue M (ft13FlowOp M h t f w) = residue M (f w) := by
  have hact : ∀ (g : P9Pt → JetAlgebra M) (y : P9Pt), residue M (generationLogAction M h g y) = 0 := by
    intro g y
    unfold generationLogAction
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
  unfold ft13FlowOp
  rw [map_sum, Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Function.iterate_zero_apply, map_mul]
    rw [(residue M).commutes]
    simp
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_mul, Function.iterate_succ_apply', hact, mul_zero]
  · simp

private theorem ft13_flowOp_eq_comp_and_ode [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) {V : Set P9Pt}
    (hV : IsOpen V) (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) :
    (∀ (g : P9Pt → JetAlgebra M), JetHolomorphicOn M g V →
      ∀ (t : ℂ), ∀ w ∈ V,
        ft13FlowOp M h t g w = jetTrunc M (fun ε => jetLift M (g (ft13FlowPoly M h t ε w)) ε)) ∧
    (∀ (t : ℂ), ∀ w ∈ V, ∀ q : Fin 5,
      ft13JetDerivT M (fun s => ft13FlowMap M h s w q) t =
        -jetTrunc M (fun ε => ft13FlowField M h ε (ft13FlowPoly M h t ε w) q)) := by
  have hΦ_body : ∀ t w, ft13FlowPoly M h t 0 w = w := by
    intro t w
    funext q
    change jetLift M (ft13FlowMap M h t w q) 0 = w q
    rw [jetLift_zero_is_residue, ft13FlowMap, ft13_flowOp_residue, (residue M).commutes]
    rfl
  have hΦ_ana_t : ∀ (w : P9Pt), AnalyticOnNhd ℂ (fun p : ℂ × ℂ => ft13FlowPoly M h p.1 p.2 w) Set.univ := by
    intro w p _
    refine analyticAt_pi_iff.mpr fun q => ?_
    have hrew2 : (fun p' : ℂ × ℂ => ft13FlowPoly M h p'.1 p'.2 w q) =
        fun p' => ∑ k ∈ Finset.range (M + 1),
          (∑ n ∈ Finset.range (M + 1),
            (((-p'.1) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun y => algebraMap ℂ _ (y q)) w) k) *
            p'.2 ^ k := by
      funext p'
      change jetLift M (ft13FlowMap M h p'.1 w q) p'.2 = _
      rw [jetLift_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      unfold ft13FlowMap ft13FlowOp
      rw [jetCoeff_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew2]
    refine Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun k _ =>
      (Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun n _ =>
        (((analyticAt_fst.neg.pow n).div analyticAt_const (by exact_mod_cast Nat.factorial_ne_zero n))).mul
          analyticAt_const).mul (analyticAt_snd.pow k)
  have hmain : ∀ d : ℕ, d ≤ M →
      ∀ (g : P9Pt → JetAlgebra M), JetHolomorphicOn M g V →
        ∀ (t : ℂ), ∀ w ∈ V,
          jetCoeff M (ft13FlowOp M h t g w) d =
            ampTaylorCoeff (fun ε => jetLift M (g (ft13FlowPoly M h t ε w)) ε) d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd g hg t w hw
      cases d with
      | zero =>
        rw [jetCoeff_eq_residue, ft13_flowOp_residue]
        have h0 := C_6_jet_coeff_trunc_formula M (fun ε => jetLift M (g (ft13FlowPoly M h t ε w)) ε) 0
        simp only [Nat.zero_le, ↓reduceIte] at h0
        rw [← h0, jetCoeff_eq_residue, C_6_jet_trunc_residue, hΦ_body t w, jetLift_zero_is_residue]
      | succ k =>
        let LHS : ℂ → ℂ := fun s => jetCoeff M (ft13FlowOp M h s g w) (k + 1)
        let RHS : ℂ → ℂ := fun s => ampTaylorCoeff (fun ε => jetLift M (g (ft13FlowPoly M h s ε w)) ε) (k + 1)
        have hLHS_diff : Differentiable ℂ LHS := (ft13_flowOp_derivT M h g w 0).1 (k + 1) hd
        have hcur_s : ∀ s : ℂ, AnalyticAt ℂ (fun ε : ℂ => ft13FlowPoly M h s ε w) 0 := fun s =>
          (hΦ_ana_t w (s, 0) (Set.mem_univ _)).comp_of_eq (f := fun ε : ℂ => (s, ε))
            (analyticAt_const.prod analyticAt_id) rfl
        have hstep_ih : ∀ (f : P9Pt → JetAlgebra M), JetHolomorphicOn M f V →
            ∀ (s : ℂ) (j : ℕ), j ≤ k + 1 →
              jetCoeff M (ft13FlowOp M h s (generationLogAction M h f) w) j =
                ampTaylorCoeff (fun ε =>
                  fderiv ℂ (fun y => jetLift M (f y) ε) (ft13FlowPoly M h s ε w)
                    (ft13FlowField M h ε (ft13FlowPoly M h s ε w))) j := by
          intro f hf s j hj
          let G : ℕ → P9Pt → JetAlgebra M := fun r y =>
            ∑ l ∈ Finset.range (M + 1),
              algebraMap ℂ (JetAlgebra M) (p9ContactField (h (r + 1)) (fun u => jetCoeff M (f u) l) y) *
                parameter M ^ l
          have hG_hol : ∀ r ∈ Finset.range M, JetHolomorphicOn M (G r) V := fun r hr =>
            jetHolomorphicOn_sum (Finset.range (M + 1)) fun l _ =>
              jetHolomorphicOn_mul
                (jetHolomorphicOn_algebraMap (p9ContactField_differentiableOn_local hV
                  (hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))) (hf l)))
                (fun _ => differentiableOn_const _)
          have hG_eq : ∀ y : P9Pt, generationLogAction M h f y =
              ∑ r ∈ Finset.range M, parameter M ^ (r + 1) * G r y := fun y => by
            unfold generationLogAction
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [G]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [pow_add]
            ring
          have hflow_sum : ft13FlowOp M h s (generationLogAction M h f) w =
              ∑ r ∈ Finset.range M, parameter M ^ (r + 1) * ft13FlowOp M h s (G r) w := by
            have hmul_hol : ∀ r ∈ Finset.range M,
                JetHolomorphicOn M (fun y => parameter M ^ (r + 1) * G r y) V :=
              fun r hr => jetHolomorphicOn_mul (f := fun _ => parameter M ^ (r + 1))
                (fun _ => differentiableOn_const _) (hG_hol r hr)
            rw [ft13_flowOp_congr_on hV s (fun y _ => hG_eq y) hw,
              ft13_flowOp_sum_on hV hh s (Finset.range M) hmul_hol hw]
            exact Finset.sum_congr rfl fun r _ => ft13_flowOp_param_pow_mul M (r + 1) h s (G r) w
          have hjM : j ≤ M := hj.trans hd
          rw [hflow_sum, jetCoeff_sum]
          have hL_sum : ∑ r ∈ Finset.range M,
                jetCoeff M (parameter M ^ (r + 1) * ft13FlowOp M h s (G r) w) j =
              ∑ r ∈ Finset.range M,
                if r + 1 ≤ j then ampTaylorCoeff (fun ε => jetLift M (G r (ft13FlowPoly M h s ε w)) ε) (j - (r + 1))
                else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [jetCoeff_parameter_pow_mul M (r + 1) _ hjM]
            split_ifs with hrj
            · exact ih (j - (r + 1)) (by omega) (by omega) (G r) (hG_hol r hr) s w hw
            · rfl
          rw [hL_sum]
          have hnear_s : ∀ᶠ ε : ℂ in 𝓝 0, ft13FlowPoly M h s ε w ∈ V :=
            (hcur_s s).continuousAt.tendsto.eventually (hV.mem_nhds (by rw [hΦ_body s w]; exact hw))
          have hR_near : (fun ε => fderiv ℂ (fun y => jetLift M (f y) ε) (ft13FlowPoly M h s ε w)
                (ft13FlowField M h ε (ft13FlowPoly M h s ε w)))
              =ᶠ[𝓝 0]
              fun ε => ∑ r ∈ Finset.range M, ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε := by
            filter_upwards [hnear_s] with ε hε
            have hX_sum : ft13FlowField M h ε (ft13FlowPoly M h s ε w) =
                ∑ r ∈ Finset.range M, (ε ^ (r + 1)) • p81ContactVector (h (r + 1)) (ft13FlowPoly M h s ε w) := by
              funext q
              simp only [ft13FlowField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
            rw [hX_sum, map_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_smul, smul_eq_mul]
            congr 1
            rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV hf hε _ ε, jetLift_eq_sum, jetLift_eq_sum]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hl_le : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [jetCoeff_jetDeriv M f _ _ hl_le, ← p9ContactField_eq_fderiv ((hf l).differentiableAt (hV.mem_nhds hε))]
            congr 1
            dsimp only [G]
            rw [jetCoeff_sum, Finset.sum_eq_single l]
            · rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
                (C_5_jet_coeff_basic M).2.2.2.2.1 l l hl_le]
              simp only [↓reduceIte, mul_one]
            · intro l' hl' hne
              rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
                (C_5_jet_coeff_basic M).2.2.2.2.1 l' l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'))]
              simp only [Ne.symm hne, ↓reduceIte, mul_zero]
            · intro hnot; exact absurd hl hnot
          have htr_eq := contactJetTrunc_congr M hR_near
          have hcoeff_eq := congrArg (fun a => jetCoeff M a j) htr_eq
          rw [C_6_jet_coeff_trunc_formula] at hcoeff_eq
          simp only [hjM, ↓reduceIte] at hcoeff_eq
          rw [hcoeff_eq]
          have hG_ana : ∀ r ∈ Finset.range M, AnalyticAt ℂ (fun ε => jetLift M (G r (ft13FlowPoly M h s ε w)) ε) 0 := by
            intro r hr
            have hGr := finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic
              M (fun y (_ : Fin 1) => G r y) hV (fun _ => hG_hol r hr) w hw 0
            exact ((analyticAt_pi_iff.mp hGr) 0).comp_of_eq (analyticAt_id.prod (hcur_s s))
              (Prod.ext rfl (hΦ_body s w))
          have htrunc_sum : jetTrunc M (fun ε => ∑ r ∈ Finset.range M, ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε) =
              ∑ r ∈ Finset.range M, parameter M ^ (r + 1) * jetTrunc M (fun ε => jetLift M (G r (ft13FlowPoly M h s ε w)) ε) := by
            have hadd : ∀ (t_s : Finset ℕ), (∀ r ∈ t_s, r ∈ Finset.range M) →
                jetTrunc M (fun ε => ∑ r ∈ t_s, ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε) =
                  ∑ r ∈ t_s, jetTrunc M (fun ε => ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε) := by
              intro t_s
              classical
              induction t_s using Finset.induction_on with
              | empty =>
                intro _
                simp only [Finset.sum_empty]
                simpa only [map_zero] using (C_6_jet_trunc_ring_hom M (fun _ => 0) (fun _ => 0)
                  analyticAt_const analyticAt_const).2.2 0
              | @insert a t_s ha iht =>
                intro hmem
                have h1 : AnalyticAt ℂ (fun ε => ε ^ (a + 1) * jetLift M (G a (ft13FlowPoly M h s ε w)) ε) 0 :=
                  (analyticAt_id.pow (a + 1)).mul (hG_ana a (hmem a (Finset.mem_insert_self a t_s)))
                have h2 : AnalyticAt ℂ (fun ε => ∑ r ∈ t_s, ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε) 0 :=
                  Finset.analyticAt_fun_sum t_s fun r hr =>
                    (analyticAt_id.pow (r + 1)).mul (hG_ana r (hmem r (Finset.mem_insert_of_mem hr)))
                have hrew : (fun ε => ∑ r ∈ insert a t_s, ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε) =
                    fun ε => (ε ^ (a + 1) * jetLift M (G a (ft13FlowPoly M h s ε w)) ε) +
                      ∑ r ∈ t_s, ε ^ (r + 1) * jetLift M (G r (ft13FlowPoly M h s ε w)) ε :=
                  funext fun ε => Finset.sum_insert ha
                rw [hrew, (C_6_jet_trunc_ring_hom M _ _ h1 h2).1,
                  iht (fun r hr => hmem r (Finset.mem_insert_of_mem hr)), Finset.sum_insert ha]
            rw [hadd (Finset.range M) (fun _ hr => hr)]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hpow_ana : AnalyticAt ℂ (fun ε : ℂ => ε ^ (r + 1)) 0 := analyticAt_id.pow (r + 1)
            rw [(C_6_jet_trunc_ring_hom M _ _ hpow_ana (hG_ana r hr)).2.1]
            congr 1
            have hr_le : r + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
            have hpow_lift : jetLift M (parameter M ^ (r + 1)) = fun ε => ε ^ (r + 1) := by
              funext ε
              rw [jetLift_eq_sum, Finset.sum_eq_single (r + 1)]
              · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 _ _ hr_le]
                simp only [↓reduceIte, one_mul]
              · intro l _ hne
                rw [(C_5_jet_coeff_basic M).2.2.2.2.1 _ l hr_le]
                simp only [hne, ↓reduceIte, zero_mul]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)) hnot
            rw [← hpow_lift, C_6_jet_trunc_lift]
          rw [htrunc_sum, jetCoeff_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [jetCoeff_parameter_pow_mul M (r + 1) _ hjM]
          split_ifs with hrj
          · have hsub_le : j - (r + 1) ≤ M := by omega
            rw [C_6_jet_coeff_trunc_formula]
            simp only [hsub_le, ↓reduceIte]
          · rfl
        have hRHS_deriv : ∀ s : ℂ, DifferentiableAt ℂ RHS s ∧ deriv RHS s = deriv LHS s := by
          intro s
          let F : ℂ × ℂ → ℂ := fun p => jetLift M (g (ft13FlowPoly M h p.2 p.1 w)) p.1
          have hswap : AnalyticAt ℂ (fun p : ℂ × ℂ => ft13FlowPoly M h p.2 p.1 w) (0, s) :=
            (hΦ_ana_t w (s, 0) (Set.mem_univ _)).comp_of_eq (f := fun p : ℂ × ℂ => (p.2, p.1))
              (analyticAt_snd.prod analyticAt_fst) rfl
          have hF_ana : AnalyticAt ℂ F (0, s) := by
            have hg_poly := finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic
              M (fun y (_ : Fin 1) => g y) hV (fun _ => hg) w hw 0
            exact ((analyticAt_pi_iff.mp hg_poly) 0).comp_of_eq
              (analyticAt_fst.prod hswap) (Prod.ext rfl (hΦ_body s w))
          have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, s), AnalyticAt ℂ F p ∧ ft13FlowPoly M h p.2 p.1 w ∈ V :=
            hF_ana.eventually_analyticAt.and
              (hswap.continuousAt.tendsto.eventually (hV.mem_nhds (by rw [hΦ_body s w]; exact hw)))
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
          obtain ⟨p1, hp1, p2, hp2, hprod⟩ := hev
          obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hp1
          obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.eventually_nhds_iff_ball.mp hp2
          have hF_on : AnalyticOnNhd ℂ F (Metric.ball 0 r ×ˢ Metric.ball s ρ) :=
            fun p hp => (hprod (hball_r p.1 hp.1) (hball_ρ p.2 hp.2)).1
          have hsd := C_6_amp_coeff_spatial_deriv ℂ (Metric.ball s ρ) r F Metric.isOpen_ball hr hF_on
          have hdiff_s : DifferentiableAt ℂ RHS s := (hsd.1 (k + 1) s (Metric.mem_ball_self hρ)).differentiableAt
          refine ⟨hdiff_s, ?_⟩
          have hiter1 := hsd.2 (k + 1) 1 s (Metric.mem_ball_self hρ) (fun _ => (1 : ℂ))
          simp only [iteratedFDeriv_one_apply] at hiter1
          have hfd_RHS : fderiv ℂ RHS s 1 = deriv RHS s := by
            have h := hdiff_s.hasDerivAt.hasFDerivAt.fderiv
            exact congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h |>.trans (one_smul ℂ _)
          rw [← hfd_RHS, hiter1]
          have hchain_F : (fun ε => fderiv ℂ (fun u => F (ε, u)) s 1) =ᶠ[𝓝 0]
              fun ε => ∑ q : Fin 5,
                jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε *
                  p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w) := by
            filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
            have hmemV : ft13FlowPoly M h s ε w ∈ V :=
              (hprod (hball_r ε hε) (hball_ρ s (Metric.mem_ball_self hρ))).2
            have hg_diff : DifferentiableAt ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w) := by
              have hsum : (fun y => jetLift M (g y) ε) =
                  fun y => ∑ l ∈ Finset.range (M + 1), jetCoeff M (g y) l * ε ^ l :=
                funext fun y => jetLift_eq_sum M (g y) ε
              rw [hsum]
              exact DifferentiableAt.fun_sum fun l _ =>
                ((hg l).differentiableAt (hV.mem_nhds hmemV)).mul_const (ε ^ l)
            have hΦ_deriv_q : ∀ q : Fin 5,
                HasDerivAt (fun u => ft13FlowPoly M h u ε w q)
                  (jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε) s := by
              intro q
              have hsum : (fun u => ft13FlowPoly M h u ε w q) =
                  fun u => ∑ l ∈ Finset.range (M + 1), jetCoeff M (ft13FlowMap M h u w q) l * ε ^ l :=
                funext fun u => jetLift_eq_sum M (ft13FlowMap M h u w q) ε
              rw [hsum, jetLift_eq_sum]
              have hd_q : HasDerivAt
                  (fun u => ∑ l ∈ Finset.range (M + 1), jetCoeff M (ft13FlowMap M h u w q) l * ε ^ l)
                  (∑ l ∈ Finset.range (M + 1), deriv (fun u => jetCoeff M (ft13FlowMap M h u w q) l) s * ε ^ l) s :=
                HasDerivAt.fun_sum fun l hl =>
                  ((ft13_flowOp_derivT M h (fun y => algebraMap ℂ _ (y q)) w s).1 l
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) s).hasDerivAt.mul_const (ε ^ l)
              refine hd_q.congr_deriv ?_
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [jetCoeff_jetDerivT M _ s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
            let L_Φ : ℂ →L[ℂ] P9Pt := ContinuousLinearMap.pi fun q =>
              (1 : ℂ →L[ℂ] ℂ).smulRight (jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε)
            have hΦ_fd : HasFDerivAt (fun u => ft13FlowPoly M h u ε w) L_Φ s :=
              hasFDerivAt_pi.mpr fun q => (hΦ_deriv_q q).hasFDerivAt
            have hcomp_fd : HasFDerivAt (fun u => F (ε, u))
                ((fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)).comp L_Φ) s := by
              change HasFDerivAt ((fun y => jetLift M (g y) ε) ∘ fun u => ft13FlowPoly M h u ε w) _ s
              exact hg_diff.hasFDerivAt.comp s hΦ_fd
            have hL1 : L_Φ 1 = fun q => jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε := by
              funext q; simp [L_Φ]
            have hfd1 : fderiv ℂ (fun u => F (ε, u)) s 1 =
                fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)
                  (fun q => jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε) := by
              rw [hcomp_fd.fderiv]
              change fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w) (L_Φ 1) = _
              rw [hL1]
            rw [hfd1, fderiv_eq_sum_p9D hg_diff]
          have hΦ_ode_k1 : ∀ q : Fin 5,
              jetTrunc (k + 1) (fun ε => jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε) =
                jetTrunc (k + 1) (fun ε => -ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) := by
            intro q
            apply (C_5_jet_coeff_basic (k + 1)).2.2.2.2.2
            intro j hj
            rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
            simp only [hj, ↓reduceIte]
            have hL_j : ampTaylorCoeff (fun ε => jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε) j =
                jetCoeff M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) j := by
              have h1 := C_6_jet_coeff_trunc_formula M
                (jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s)) j
              have hjM' : j ≤ M := hj.trans hd
              rw [C_6_jet_trunc_lift] at h1
              simp only [hjM', ↓reduceIte] at h1
              exact h1.symm
            rw [hL_j]
            change jetCoeff M (ft13JetDerivT M (fun u => ft13FlowOp M h u (fun y => algebraMap ℂ _ (y q)) w) s) j = _
            rw [(ft13_flowOp_derivT M h (fun y => algebraMap ℂ _ (y q)) w s).2, jetCoeff_neg]
            have hbase_hol : JetHolomorphicOn M (fun y : P9Pt => algebraMap ℂ (JetAlgebra M) (y q)) V :=
              jetHolomorphicOn_algebraMap (differentiable_apply q).differentiableOn
            rw [hstep_ih _ hbase_hol s j hj]
            have hneg_near : (fun ε => fderiv ℂ (fun y => jetLift M (algebraMap ℂ (JetAlgebra M) (y q)) ε)
                (ft13FlowPoly M h s ε w) (ft13FlowField M h ε (ft13FlowPoly M h s ε w))) =
                fun ε => ft13FlowField M h ε (ft13FlowPoly M h s ε w) q := by
              funext ε
              have hconst : (fun y : P9Pt => jetLift M (algebraMap ℂ (JetAlgebra M) (y q)) ε) =
                  (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) :=
                funext fun y => contactJetLift_constant C_5_jet_coeff_basic M (y q) ε
              rw [hconst, ContinuousLinearMap.fderiv]
              rfl
            rw [hneg_near]
            have hneg_amp : ampTaylorCoeff (fun ε => -ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) j =
                -ampTaylorCoeff (fun ε => ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) j := by
              have hX_ana : AnalyticAt ℂ (fun ε => ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) 0 := by
                refine Finset.analyticAt_fun_sum (Finset.range M) fun r hr => ?_
                have hhh : DifferentiableOn ℂ (h (r + 1)) V :=
                  hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
                have hvh : AnalyticAt ℂ (fun y => p81ContactVector (h (r + 1)) y q) w := by
                  have hd : DifferentiableOn ℂ (fun y => p81ContactVector (h (r + 1)) y q) V := by
                    have heq : (fun y => p81ContactVector (h (r + 1)) y q) =
                        p9ContactField (h (r + 1)) (fun y => y q) :=
                      funext fun y => (p9ContactField_coord (h (r + 1)) y q).symm
                    rw [heq]
                    exact p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn
                  exact C_holo_osgood P9Pt V _ hV hd w hw
                exact (hvh.comp_of_eq (hcur_s s) (hΦ_body s w)).mul (analyticAt_id.pow (r + 1))
              have h1 := C_6_jet_coeff_trunc_formula (k + 1) (fun ε => -ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) j
              have h2 := C_6_jet_coeff_trunc_formula (k + 1) (fun ε => ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) j
              simp only [hj, ↓reduceIte] at h1 h2
              have hneg_tr : jetTrunc (k + 1) (fun ε => -ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) =
                  -jetTrunc (k + 1) (fun ε => ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) := by
                have hsub := contactJetTrunc_sub C_6_jet_trunc_ring_hom (k + 1) (analyticAt_const (v := (0 : ℂ))) hX_ana
                have h0 : jetTrunc (k + 1) (fun _ => (0 : ℂ)) = 0 := by
                  simpa only [map_zero] using
                    (C_6_jet_trunc_ring_hom (k + 1) (fun _ => 0) (fun _ => 0)
                      analyticAt_const analyticAt_const).2.2 0
                simpa only [zero_sub, h0] using hsub
              rw [← h1, hneg_tr, jetCoeff_neg, h2]
            rw [hneg_amp]
          have hpd_ana : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)) 0 := by
            intro q
            have hrew : (fun ε => p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)) =ᶠ[𝓝 0]
                fun ε => ∑ l ∈ Finset.range (M + 1), p9D q (fun y => jetCoeff M (g y) l) (ft13FlowPoly M h s ε w) * ε ^ l := by
              filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
              have hmemV : ft13FlowPoly M h s ε w ∈ V :=
                (hprod (hball_r ε hε) (hball_ρ s (Metric.mem_ball_self hρ))).2
              unfold p9D
              rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV hg hmemV (Pi.single q 1) ε, jetLift_eq_sum]
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [jetCoeff_jetDeriv M g _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
            refine AnalyticAt.congr ?_ hrew.symm
            refine Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun l _ => ?_
            have hpd := C_holo_osgood P9Pt V _ hV (p9D_differentiableOn_local hV (hg l) q) w hw
            exact (hpd.comp_of_eq (hcur_s s) (hΦ_body s w)).mul (analyticAt_id.pow l)
          have hdt_ana : ∀ q : Fin 5,
              AnalyticAt ℂ (fun ε => jetLift M (ft13JetDerivT M (fun u => ft13FlowMap M h u w q) s) ε) 0 := fun q => by
            unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
          have hXH_ana : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => -ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) 0 := by
            intro q
            refine AnalyticAt.neg (Finset.analyticAt_fun_sum (Finset.range M) fun r hr => ?_)
            have hhh : DifferentiableOn ℂ (h (r + 1)) V :=
              hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
            have hvh : AnalyticAt ℂ (fun y => p81ContactVector (h (r + 1)) y q) w := by
              have hd : DifferentiableOn ℂ (fun y => p81ContactVector (h (r + 1)) y q) V := by
                have heq : (fun y => p81ContactVector (h (r + 1)) y q) =
                    p9ContactField (h (r + 1)) (fun y => y q) :=
                  funext fun y => (p9ContactField_coord (h (r + 1)) y q).symm
                rw [heq]
                exact p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn
              exact C_holo_osgood P9Pt V _ hV hd w hw
            exact (hvh.comp_of_eq (hcur_s s) (hΦ_body s w)).mul (analyticAt_id.pow (r + 1))
          have htrunc_sum5 : ∀ (A B : Fin 5 → ℂ → ℂ),
              (∀ q, AnalyticAt ℂ (A q) 0) → (∀ q, AnalyticAt ℂ (B q) 0) →
              jetTrunc (k + 1) (fun ε => ∑ q : Fin 5, A q ε * B q ε) =
                ∑ q : Fin 5, jetTrunc (k + 1) (A q) * jetTrunc (k + 1) (B q) := by
            intro A B hA hB
            have hadd : ∀ (t_s : Finset (Fin 5)),
                jetTrunc (k + 1) (fun ε => ∑ q ∈ t_s, A q ε * B q ε) =
                  ∑ q ∈ t_s, jetTrunc (k + 1) (fun ε => A q ε * B q ε) := by
              intro t_s
              classical
              induction t_s using Finset.induction_on with
              | empty =>
                simp only [Finset.sum_empty]
                simpa only [map_zero] using (C_6_jet_trunc_ring_hom (k + 1) (fun _ => 0) (fun _ => 0)
                  analyticAt_const analyticAt_const).2.2 0
              | @insert a t_s ha iht =>
                have h1 : AnalyticAt ℂ (fun ε => A a ε * B a ε) 0 := (hA a).mul (hB a)
                have h2 : AnalyticAt ℂ (fun ε => ∑ q ∈ t_s, A q ε * B q ε) 0 :=
                  Finset.analyticAt_fun_sum t_s fun q _ => (hA q).mul (hB q)
                have hrew : (fun ε => ∑ q ∈ insert a t_s, A q ε * B q ε) =
                    fun ε => (A a ε * B a ε) + ∑ q ∈ t_s, A q ε * B q ε :=
                  funext fun ε => Finset.sum_insert ha
                rw [hrew, (C_6_jet_trunc_ring_hom (k + 1) _ _ h1 h2).1, iht, Finset.sum_insert ha]
            rw [hadd Finset.univ]
            exact Finset.sum_congr rfl fun q _ => (C_6_jet_trunc_ring_hom (k + 1) _ _ (hA q) (hB q)).2.1
          have htr_match : jetTrunc (k + 1) (fun ε => fderiv ℂ (fun u => F (ε, u)) s 1) =
              -jetTrunc (k + 1) (fun ε =>
                fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)
                  (ft13FlowField M h ε (ft13FlowPoly M h s ε w))) := by
            have hneg_f : (fun ε => ∑ q : Fin 5, (-ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) *
                p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)) =ᶠ[𝓝 0]
                fun ε => -fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)
                  (ft13FlowField M h ε (ft13FlowPoly M h s ε w)) := by
              filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
              have hmemV : ft13FlowPoly M h s ε w ∈ V :=
                (hprod (hball_r ε hε) (hball_ρ s (Metric.mem_ball_self hρ))).2
              have hg_diff : DifferentiableAt ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w) := by
                have hsum : (fun y => jetLift M (g y) ε) =
                    fun y => ∑ l ∈ Finset.range (M + 1), jetCoeff M (g y) l * ε ^ l :=
                  funext fun y => jetLift_eq_sum M (g y) ε
                rw [hsum]
                exact DifferentiableAt.fun_sum fun l _ =>
                  ((hg l).differentiableAt (hV.mem_nhds hmemV)).mul_const (ε ^ l)
              rw [fderiv_eq_sum_p9D hg_diff, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun q _ => by ring
            have hana_pos : AnalyticAt ℂ (fun ε =>
                fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)
                  (ft13FlowField M h ε (ft13FlowPoly M h s ε w))) 0 := by
              have hpos_f : (fun ε => ∑ q : Fin 5, ft13FlowField M h ε (ft13FlowPoly M h s ε w) q *
                  p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)) =ᶠ[𝓝 0]
                  fun ε => fderiv ℂ (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)
                    (ft13FlowField M h ε (ft13FlowPoly M h s ε w)) := by
                filter_upwards [hneg_f] with ε hε
                have h1 : -(∑ q : Fin 5, (-ft13FlowField M h ε (ft13FlowPoly M h s ε w) q) *
                    p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w)) =
                    ∑ q : Fin 5, ft13FlowField M h ε (ft13FlowPoly M h s ε w) q *
                      p9D q (fun y => jetLift M (g y) ε) (ft13FlowPoly M h s ε w) := by
                  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => by ring
                rw [← h1, hε, neg_neg]
              exact (Finset.analyticAt_fun_sum Finset.univ fun q _ =>
                ((hXH_ana q).neg.congr (Filter.Eventually.of_forall fun _ => neg_neg _)).mul (hpd_ana q)).congr
                hpos_f
            rw [contactJetTrunc_congr (k + 1) hchain_F, htrunc_sum5 _ _ hdt_ana hpd_ana]
            simp_rw [hΦ_ode_k1]
            rw [← htrunc_sum5 _ _ hXH_ana hpd_ana, contactJetTrunc_congr (k + 1) hneg_f]
            have hsub := contactJetTrunc_sub C_6_jet_trunc_ring_hom (k + 1) (analyticAt_const (v := (0 : ℂ))) hana_pos
            have h0 : jetTrunc (k + 1) (fun _ => (0 : ℂ)) = 0 := by
              simpa only [map_zero] using (C_6_jet_trunc_ring_hom (k + 1) (fun _ => 0) (fun _ => 0)
                analyticAt_const analyticAt_const).2.2 0
            simpa only [zero_sub, h0] using hsub
          have htop := congrArg (fun a => jetCoeff (k + 1) a (k + 1)) htr_match
          rw [C_6_jet_coeff_trunc_formula, jetCoeff_neg, C_6_jet_coeff_trunc_formula] at htop
          simp only [le_refl, ↓reduceIte] at htop
          rw [htop]
          have hLHS_d : deriv LHS s = -jetCoeff M (ft13FlowOp M h s (generationLogAction M h g) w) (k + 1) := by
            have h1 := congrArg (fun a => jetCoeff M a (k + 1)) (ft13_flowOp_derivT M h g w s).2
            rwa [jetCoeff_jetDerivT M _ s hd, jetCoeff_neg] at h1
          rw [hLHS_d, hstep_ih g hg s (k + 1) le_rfl]
        have h0_eq : LHS 0 = RHS 0 := by
          dsimp only [LHS, RHS]
          rw [ft13_flowOp_zero_t]
          have hΦ0 : ∀ ε, ft13FlowPoly M h 0 ε w = w := fun ε => by
            funext q
            change jetLift M (ft13FlowOp M h 0 (fun y => algebraMap ℂ _ (y q)) w) ε = w q
            rw [ft13_flowOp_zero_t, contactJetLift_constant C_5_jet_coeff_basic]
          simp_rw [hΦ0]
          have hc := C_6_jet_coeff_trunc_formula M (jetLift M (g w)) (k + 1)
          rw [C_6_jet_trunc_lift] at hc
          simp only [hd, ↓reduceIte] at hc
          exact hc
        have heq_all : Set.EqOn LHS RHS Set.univ :=
          isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
            (fun s _ => (hLHS_diff s).differentiableWithinAt)
            (fun s _ => (hRHS_deriv s).1.differentiableWithinAt)
            (fun s _ => (hRHS_deriv s).2.symm)
            (Set.mem_univ (0 : ℂ)) h0_eq
        exact heq_all (Set.mem_univ t)
  have hcomp_all : ∀ (g : P9Pt → JetAlgebra M), JetHolomorphicOn M g V →
      ∀ (t : ℂ), ∀ w ∈ V,
        ft13FlowOp M h t g w = jetTrunc M (fun ε => jetLift M (g (ft13FlowPoly M h t ε w)) ε) := by
    intro g hg t w hw
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro d hd
    rw [C_6_jet_coeff_trunc_formula]
    simp only [hd, ↓reduceIte]
    exact hmain d hd g hg t w hw
  refine ⟨hcomp_all, ?_⟩
  intro t w hw q
  change ft13JetDerivT M (fun s => ft13FlowOp M h s (fun y => algebraMap ℂ (JetAlgebra M) (y q)) w) t = _
  rw [(ft13_flowOp_derivT M h (fun y => algebraMap ℂ (JetAlgebra M) (y q)) w t).2]
  congr 1
  let g_X : P9Pt → JetAlgebra M := fun y =>
    ∑ r ∈ Finset.range M, algebraMap ℂ (JetAlgebra M) (p81ContactVector (h (r + 1)) y q) *
      parameter M ^ (r + 1)
  have hg_X_eq : ∀ y : P9Pt,
      generationLogAction M h (fun u => algebraMap ℂ (JetAlgebra M) (u q)) y = g_X y := by
    intro y
    unfold generationLogAction g_X
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single 0]
    · have h0 : (fun u : P9Pt => jetCoeff M (algebraMap ℂ (JetAlgebra M) (u q)) 0) = fun u : P9Pt => u q :=
        funext fun u => by rw [(C_5_jet_coeff_basic M).2.2.2.1]; simp
      rw [h0, p9ContactField_coord, add_zero]
    · intro l _ hl
      have h0 : (fun u : P9Pt => jetCoeff M (algebraMap ℂ (JetAlgebra M) (u q)) l) = fun _ => 0 :=
        funext fun u => by rw [(C_5_jet_coeff_basic M).2.2.2.1]; simp only [hl, ↓reduceIte]
      rw [h0, p9ContactField_zero_fun, map_zero, zero_mul]
    · simp
  have hg_X_hol : JetHolomorphicOn M g_X V := by
    refine jetHolomorphicOn_sum (Finset.range M) fun r hr =>
      jetHolomorphicOn_mul (jetHolomorphicOn_algebraMap ?_) (fun _ => differentiableOn_const _)
    have heq : (fun y => p81ContactVector (h (r + 1)) y q) =
        p9ContactField (h (r + 1)) (fun y => y q) :=
      funext fun y => (p9ContactField_coord (h (r + 1)) y q).symm
    rw [heq]
    exact p9ContactField_differentiableOn_local hV
      (hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))
      (differentiable_apply q).differentiableOn
  rw [ft13_flowOp_congr_on hV t (fun y _ => hg_X_eq y) hw, hcomp_all g_X hg_X_hol t w hw]
  congr 1
  funext ε
  rw [jetLift_eq_sum]
  dsimp only [g_X, ft13FlowField]
  have hcoeff_gX : ∀ k ∈ Finset.range (M + 1),
      jetCoeff M (∑ r ∈ Finset.range M,
        algebraMap ℂ (JetAlgebra M) (p81ContactVector (h (r + 1)) (ft13FlowPoly M h t ε w) q) *
          parameter M ^ (r + 1)) k =
      if 1 ≤ k then p81ContactVector (h k) (ft13FlowPoly M h t ε w) q else 0 := by
    intro k hk
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [jetCoeff_sum]
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      rw [Finset.sum_eq_single (k - 1)]
      · have hsub : k - 1 + 1 = k := by omega
        rw [hsub, ← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
          (C_5_jet_coeff_basic M).2.2.2.2.1 k k hk_le]
        simp only [↓reduceIte, mul_one]
      · intro r hr hne
        have hr_le : r + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
        have hne' : k ≠ r + 1 := by omega
        rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
          (C_5_jet_coeff_basic M).2.2.2.2.1 (r + 1) k hr_le]
        simp only [hne', ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hk1, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_le : r + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
      have hne' : k ≠ r + 1 := by omega
      rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
        (C_5_jet_coeff_basic M).2.2.2.2.1 (r + 1) k hr_le]
      simp only [hne', ↓reduceIte, mul_zero]
  have hsum_eq : ∑ k ∈ Finset.range (M + 1),
      jetCoeff M (∑ r ∈ Finset.range M,
        algebraMap ℂ (JetAlgebra M) (p81ContactVector (h (r + 1)) (ft13FlowPoly M h t ε w) q) *
          parameter M ^ (r + 1)) k * ε ^ k =
      ∑ k ∈ Finset.range (M + 1),
        (if 1 ≤ k then p81ContactVector (h k) (ft13FlowPoly M h t ε w) q else 0) * ε ^ k :=
    Finset.sum_congr rfl fun k hk => by rw [hcoeff_gX k hk]
  rw [hsum_eq, Finset.sum_range_succ']
  simp

private theorem k5Alpha_fderiv_contactVector [FT13ZeroLiftContactHyp T_holo_osgood] {V : Set P9Pt} (hV : IsOpen V) {f : P9Pt → ℂ}
    (hf : DifferentiableOn ℂ f V) {y : P9Pt} (hy : y ∈ V) (u : P9Pt) :
    k5Alpha y (fderiv ℂ (p81ContactVector f) y u) +
      p81ContactVector f y 2 * u 1 + p81ContactVector f y 3 * u 4 =
      p9D 0 f y * k5Alpha y u := by
  have hdf : DifferentiableAt ℂ f y := hf.differentiableAt (hV.mem_nhds hy)
  have hpd : ∀ d : Fin 5, DifferentiableAt ℂ (p9D d f) y := fun d =>
    (p9D_differentiableOn_local hV hf d).differentiableAt (hV.mem_nhds hy)
  have hX_diff : DifferentiableAt ℂ (p81ContactVector f) y := by
    refine differentiableAt_pi.mpr fun q => ?_
    fin_cases q
    · exact (hdf.sub ((differentiableAt_apply 2 y).mul (hpd 2))).sub
        ((differentiableAt_apply 3 y).mul (hpd 3))
    · exact hpd 2
    · exact ((differentiableAt_apply 2 y).mul (hpd 0)).sub (hpd 1)
    · exact ((differentiableAt_apply 3 y).mul (hpd 0)).sub (hpd 4)
    · exact hpd 3
  have hX_q : ∀ q : Fin 5, DifferentiableAt ℂ (fun x => p81ContactVector f x q) y :=
    fun q => differentiableAt_pi.mp hX_diff q
  have hpair : (fun x => p81ContactVector f x 0 + x 2 * p81ContactVector f x 1 +
      x 3 * p81ContactVector f x 4) = f := by
    funext x
    simp only [p81ContactVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hd_pair : HasFDerivAt (fun x => p81ContactVector f x 0 + x 2 * p81ContactVector f x 1 +
      x 3 * p81ContactVector f x 4)
      ((fderiv ℂ (fun x => p81ContactVector f x 0) y +
        ((y 2 • fderiv ℂ (fun x => p81ContactVector f x 1) y) +
          (p81ContactVector f y 1 • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ)))) +
        ((y 3 • fderiv ℂ (fun x => p81ContactVector f x 4) y) +
          (p81ContactVector f y 4 • (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ)))) y := by
    have h2 : HasFDerivAt (fun x : P9Pt => x 2) (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).hasFDerivAt
    have h3 : HasFDerivAt (fun x : P9Pt => x 3) (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).hasFDerivAt
    have hm1 := h2.mul (hX_q 1).hasFDerivAt
    have hm4 := h3.mul (hX_q 4).hasFDerivAt
    exact ((hX_q 0).hasFDerivAt.add hm1).add hm4
  rw [hpair] at hd_pair
  have hval := congrArg (fun L : P9Pt →L[ℂ] ℂ => L u) hd_pair.fderiv
  rw [fderiv_eq_sum_p9D hdf u, Fin.sum_univ_five] at hval
  change _ = (fderiv ℂ (fun x => p81ContactVector f x 0) y u +
      (y 2 • fderiv ℂ (fun x => p81ContactVector f x 1) y u + p81ContactVector f y 1 • u 2)) +
      (y 3 • fderiv ℂ (fun x => p81ContactVector f x 4) y u + p81ContactVector f y 4 • u 3) at hval
  simp only [smul_eq_mul] at hval
  have ha0 : fderiv ℂ (p81ContactVector f) y u 0 = fderiv ℂ (fun x => p81ContactVector f x 0) y u :=
    fderiv_pi_apply_coord hX_diff u 0
  have ha1 : fderiv ℂ (p81ContactVector f) y u 1 = fderiv ℂ (fun x => p81ContactVector f x 1) y u :=
    fderiv_pi_apply_coord hX_diff u 1
  have ha4 : fderiv ℂ (p81ContactVector f) y u 4 = fderiv ℂ (fun x => p81ContactVector f x 4) y u :=
    fderiv_pi_apply_coord hX_diff u 4
  unfold k5Alpha
  rw [ha0, ha1, ha4]
  have hv1 : p81ContactVector f y 1 = p9D 2 f y := rfl
  have hv2 : p81ContactVector f y 2 = y 2 * p9D 0 f y - p9D 1 f y := rfl
  have hv3 : p81ContactVector f y 3 = y 3 * p9D 0 f y - p9D 4 f y := rfl
  have hv4 : p81ContactVector f y 4 = p9D 3 f y := rfl
  rw [hv1, hv4] at hval
  rw [hv2, hv3]
  linear_combination -hval

private theorem ft13_formalContact_flow [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) {V : Set P9Pt} (hV : IsOpen V)
    (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) :
    FT13IsFormalContactMap M
      (fun w q => ft13FlowOp M h 1 (fun y => algebraMap ℂ (JetAlgebra M) (y q)) w) V := by
  let Φ := ft13FlowMap M h
  let Φ_poly := ft13FlowPoly M h
  let X_H := ft13FlowField M h
  obtain ⟨hcomp, hode⟩ := ft13_flowOp_eq_comp_and_ode M h hV hh
  let g_A : P9Pt → JetAlgebra M := fun y =>
    ∑ r ∈ Finset.range M, algebraMap ℂ (JetAlgebra M) (p9D 0 (h (r + 1)) y) * parameter M ^ (r + 1)
  have hg_A_hol : JetHolomorphicOn M g_A V :=
    jetHolomorphicOn_sum (Finset.range M) fun r hr =>
      jetHolomorphicOn_mul
        (jetHolomorphicOn_algebraMap (p9D_differentiableOn_local hV
          (hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))) 0))
        (fun _ => differentiableOn_const _)
  have hg_A_res : ∀ y : P9Pt, residue M (g_A y) = 0 := fun y => by
    dsimp only [g_A]
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
  let A : ℂ → P9Pt → JetAlgebra M := fun t w => ft13FlowOp M h t g_A w
  let I : ℂ → P9Pt → JetAlgebra M := fun t w => ft13FlowAntideriv M h t g_A w
  have hI_res : ∀ t w, residue M (I t w) = 0 := by
    intro t w
    unfold I ft13FlowAntideriv
    rw [map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [map_mul]
    cases n with
    | zero => rw [Function.iterate_zero_apply, hg_A_res, mul_zero]
    | succ n =>
      have hact : ∀ (f : P9Pt → JetAlgebra M) (y : P9Pt), residue M (generationLogAction M h f y) = 0 := by
        intro f y
        unfold generationLogAction
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
      rw [Function.iterate_succ_apply', hact, mul_zero]
  have hI_hol : ∀ t : ℂ, JetHolomorphicOn M (I t) V := by
    intro t
    have hiter : ∀ n : ℕ, JetHolomorphicOn M (((generationLogAction M h)^[n]) g_A) V := by
      intro n
      induction n with
      | zero => exact hg_A_hol
      | succ n ih =>
        simp only [Function.iterate_succ_apply']
        exact generationLogAction_hol_local M h hV hh ih
    exact jetHolomorphicOn_sum (Finset.range (M + 1)) fun n _ =>
      jetHolomorphicOn_mul (jetHolomorphicOn_algebraMap (differentiableOn_const _)) (hiter n)
  let μ : P9Pt → JetAlgebra M := fun w => ft13JetExp M (-I 1 w)
  refine ⟨μ, ft13_jetExp_hol (jetHolomorphicOn_neg (hI_hol 1)), fun w _ => ?_, ?_⟩
  · rw [ft13_jetExp_residue (by rw [map_neg, hI_res, neg_zero])]
    exact one_ne_zero
  · intro w hw v
    let ω : ℂ → JetAlgebra M := fun t => ft13JetAlphaPullback M (Φ t) w v
    have hΦ_hol : ∀ t q, JetHolomorphicOn M (fun y => Φ t y q) V := fun t q =>
      ft13_flowOp_hol hV hh t (jetHolomorphicOn_algebraMap (differentiable_apply q).differentiableOn)
    have hΦ_deriv_diff : ∀ q : Fin 5, ∀ k ≤ M,
        Differentiable ℂ (fun s => jetCoeff M (ft13JetDeriv M (fun y => Φ s y q) w v) k) := by
      intro q k hk
      have hrew : (fun s => jetCoeff M (ft13JetDeriv M (fun y => Φ s y q) w v) k) =
          fun s => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
            fderiv ℂ (fun y => jetCoeff M
              (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w v := by
        funext s
        rw [jetCoeff_jetDeriv M _ w v hk]
        have hsum : (fun y => jetCoeff M (Φ s y q) k) =
            fun y => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k := by
          funext y
          unfold Φ ft13FlowMap ft13FlowOp
          rw [jetCoeff_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
        have hiter_diff : ∀ n : ℕ, DifferentiableAt ℂ (fun y => jetCoeff M
            (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w := by
          intro n
          have hiter : JetHolomorphicOn M
              (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q))) V := by
            induction n with
            | zero => exact jetHolomorphicOn_algebraMap (differentiable_apply q).differentiableOn
            | succ n ih =>
              simp only [Function.iterate_succ_apply']
              exact generationLogAction_hol_local M h hV hh ih
          exact (hiter k).differentiableAt (hV.mem_nhds hw)
        have hfd : HasFDerivAt (fun y => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k)
            (∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) •
              fderiv ℂ (fun y => jetCoeff M
                (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w) w :=
          HasFDerivAt.fun_sum fun n _ => (hiter_diff n).hasFDerivAt.const_mul _
        rw [hsum, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun n _ => by simp
      rw [hrew]
      exact Differentiable.fun_sum fun n _ =>
        ((differentiable_id.neg.pow n).div_const _).mul (differentiable_const _)
    have hcomm_deriv : ∀ (t : ℂ) (q : Fin 5),
        ft13JetDerivT M (fun s => ft13JetDeriv M (fun y => Φ s y q) w v) t =
          ft13JetDeriv M (fun y => ft13JetDerivT M (fun s => Φ s y q) t) w v := by
      intro t q
      apply (C_5_jet_coeff_basic M).2.2.2.2.2
      intro k hk
      rw [jetCoeff_jetDerivT M _ t hk, jetCoeff_jetDeriv M _ w v hk]
      have hiter_hol : ∀ n : ℕ, JetHolomorphicOn M
          (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q))) V := by
        intro n
        induction n with
        | zero => exact jetHolomorphicOn_algebraMap (differentiable_apply q).differentiableOn
        | succ n ih =>
          simp only [Function.iterate_succ_apply']
          exact generationLogAction_hol_local M h hV hh ih
      have hL_fn : (fun s => jetCoeff M (ft13JetDeriv M (fun y => Φ s y q) w v) k) =
          fun s => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
            fderiv ℂ (fun y => jetCoeff M
              (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w v := by
        funext s
        rw [jetCoeff_jetDeriv M _ w v hk]
        have hsum : (fun y => jetCoeff M (Φ s y q) k) =
            fun y => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k := by
          funext y
          unfold Φ ft13FlowMap ft13FlowOp
          rw [jetCoeff_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
        have hfd : HasFDerivAt (fun y => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k)
            (∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) •
              fderiv ℂ (fun y => jetCoeff M
                (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w) w :=
          HasFDerivAt.fun_sum fun n _ => ((hiter_hol n k).differentiableAt (hV.mem_nhds hw)).hasFDerivAt.const_mul _
        rw [hsum, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun n _ => by simp
      have hR_fn : (fun y => jetCoeff M (ft13JetDerivT M (fun s => Φ s y q) t) k) =
          fun y => ∑ n ∈ Finset.range (M + 1),
            deriv (fun s : ℂ => ((-s) ^ n) / (n.factorial : ℂ)) t *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k := by
        funext y
        rw [jetCoeff_jetDerivT M _ t hk]
        have hsum : (fun s => jetCoeff M (Φ s y q) k) =
            fun s => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k := by
          funext s
          unfold Φ ft13FlowMap ft13FlowOp
          rw [jetCoeff_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
        have hd_s : HasDerivAt (fun s => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k)
            (∑ n ∈ Finset.range (M + 1), deriv (fun s : ℂ => ((-s) ^ n) / (n.factorial : ℂ)) t *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) t :=
          HasDerivAt.fun_sum fun n _ =>
            (((differentiable_id.neg.pow n).div_const _ t).hasDerivAt).mul_const _
        rw [hsum, hd_s.deriv]
      rw [hL_fn, hR_fn]
      have hdL : HasDerivAt (fun s => ∑ n ∈ Finset.range (M + 1), (((-s) ^ n) / (n.factorial : ℂ)) *
            fderiv ℂ (fun y => jetCoeff M
              (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w v)
          (∑ n ∈ Finset.range (M + 1), deriv (fun s : ℂ => ((-s) ^ n) / (n.factorial : ℂ)) t *
            fderiv ℂ (fun y => jetCoeff M
              (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w v) t :=
        HasDerivAt.fun_sum fun n _ =>
          (((differentiable_id.neg.pow n).div_const _ t).hasDerivAt).mul_const _
      have hfdR : HasFDerivAt (fun y => ∑ n ∈ Finset.range (M + 1),
            deriv (fun s : ℂ => ((-s) ^ n) / (n.factorial : ℂ)) t *
              jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k)
          (∑ n ∈ Finset.range (M + 1), deriv (fun s : ℂ => ((-s) ^ n) / (n.factorial : ℂ)) t •
            fderiv ℂ (fun y => jetCoeff M
              (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) y) k) w) w :=
        HasFDerivAt.fun_sum fun n _ =>
          ((hiter_hol n k).differentiableAt (hV.mem_nhds hw)).hasFDerivAt.const_mul _
      rw [hdL.deriv, hfdR.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ => by simp
    have hΦ_t_diff : ∀ q : Fin 5, ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (Φ s w q) k) :=
      fun q => (ft13_flowOp_derivT M h (fun u => algebraMap ℂ _ (u q)) w 0).1
    have hω_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (ω s) k) := by
      intro k hk s
      have hmul_d : ∀ (a b : ℂ → JetAlgebra M),
          (∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (a u) j) s) →
          (∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (b u) j) s) →
          DifferentiableAt ℂ (fun u => jetCoeff M (a u * b u) k) s := by
        intro a b ha hb
        have hrew : (fun u => jetCoeff M (a u * b u) k) =
            fun u => ∑ i ∈ Finset.range (k + 1), jetCoeff M (a u) i * jetCoeff M (b u) (k - i) :=
          funext fun u => jetCoeff_mul M (a u) (b u) hk
        rw [hrew]
        refine DifferentiableAt.fun_sum fun i hi => ?_
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (ha i (hi_le.trans hk)).mul (hb (k - i) (by omega))
      have hrew : (fun u => jetCoeff M (ω u) k) =
          fun u => jetCoeff M (ft13JetDeriv M (fun y => Φ u y 0) w v) k +
            jetCoeff M (Φ u w 2 * ft13JetDeriv M (fun y => Φ u y 1) w v) k +
            jetCoeff M (Φ u w 3 * ft13JetDeriv M (fun y => Φ u y 4) w v) k :=
        funext fun u => by simp only [ω, ft13JetAlphaPullback, (C_5_jet_coeff_basic M).1]
      rw [hrew]
      exact ((hΦ_deriv_diff 0 k hk s).add
        (hmul_d _ _ (fun j hj => hΦ_t_diff 2 j hj s) (fun j hj => hΦ_deriv_diff 1 j hj s))).add
        (hmul_d _ _ (fun j hj => hΦ_t_diff 3 j hj s) (fun j hj => hΦ_deriv_diff 4 j hj s))
    have hω_ode : ∀ t : ℂ, ft13JetDerivT M ω t = -A t w * ω t := by
      intro t
      have hmul_d : ∀ (a b : ℂ → JetAlgebra M),
          (∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (a u) j) t) →
          (∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (b u) j) t) →
          ∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (a u * b u) j) t := by
        intro a b ha hb j hj
        have hrew : (fun u => jetCoeff M (a u * b u) j) =
            fun u => ∑ i ∈ Finset.range (j + 1), jetCoeff M (a u) i * jetCoeff M (b u) (j - i) :=
          funext fun u => jetCoeff_mul M (a u) (b u) hj
        rw [hrew]
        refine DifferentiableAt.fun_sum fun i hi => ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (ha i (hi_le.trans hj)).mul (hb (j - i) (by omega))
      have hadd_d : ∀ (a b : ℂ → JetAlgebra M),
          (∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (a u) j) t) →
          (∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (b u) j) t) →
          ∀ j ≤ M, DifferentiableAt ℂ (fun u => jetCoeff M (a u + b u) j) t := by
        intro a b ha hb j hj
        have hrew : (fun u => jetCoeff M (a u + b u) j) = fun u => jetCoeff M (a u) j + jetCoeff M (b u) j :=
          funext fun u => (C_5_jet_coeff_basic M).1 (a u) (b u) j
        rw [hrew]
        exact (ha j hj).add (hb j hj)
      have hdt_ω : ft13JetDerivT M ω t =
          ft13JetDeriv M (fun y => ft13JetDerivT M (fun s => Φ s y 0) t) w v +
          Φ t w 2 * ft13JetDeriv M (fun y => ft13JetDerivT M (fun s => Φ s y 1) t) w v +
          Φ t w 3 * ft13JetDeriv M (fun y => ft13JetDerivT M (fun s => Φ s y 4) t) w v +
          ft13JetDerivT M (fun s => Φ s w 2) t * ft13JetDeriv M (fun y => Φ t y 1) w v +
          ft13JetDerivT M (fun s => Φ s w 3) t * ft13JetDeriv M (fun y => Φ t y 4) w v := by
        unfold ω ft13JetAlphaPullback
        rw [ft13_jetDerivT_add
            (hadd_d _ _ (fun j hj => hΦ_deriv_diff 0 j hj t)
              (hmul_d _ _ (fun j hj => hΦ_t_diff 2 j hj t) (fun j hj => hΦ_deriv_diff 1 j hj t)))
            (hmul_d _ _ (fun j hj => hΦ_t_diff 3 j hj t) (fun j hj => hΦ_deriv_diff 4 j hj t)),
          ft13_jetDerivT_add (fun j hj => hΦ_deriv_diff 0 j hj t)
            (hmul_d _ _ (fun j hj => hΦ_t_diff 2 j hj t) (fun j hj => hΦ_deriv_diff 1 j hj t)),
          ft13_jetDerivT_mul (fun j hj => hΦ_t_diff 2 j hj t) (fun j hj => hΦ_deriv_diff 1 j hj t),
          ft13_jetDerivT_mul (fun j hj => hΦ_t_diff 3 j hj t) (fun j hj => hΦ_deriv_diff 4 j hj t),
          hcomm_deriv t 0, hcomm_deriv t 1, hcomm_deriv t 4]
        ring
      have hΦp_0 : Φ_poly t 0 w = w := funext fun d => by
        change jetLift M (ft13FlowOp M h t (fun y => algebraMap ℂ (JetAlgebra M) (y d)) w) 0 = w d
        rw [jetLift_zero_is_residue, ft13_flowOp_residue, (residue M).commutes]
        rfl
      have hspatial_ode : ∀ q : Fin 5,
          ft13JetDeriv M (fun y => ft13JetDerivT M (fun s => Φ s y q) t) w v =
            -jetTrunc M (fun ε => fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) q) w v) := by
        intro q
        have hnhds : (fun y => ft13JetDerivT M (fun s => Φ s y q) t) =ᶠ[𝓝 w]
            fun y => -jetTrunc M (fun ε => X_H ε (Φ_poly t ε y) q) := by
          filter_upwards [hV.mem_nhds hw] with y hy
          exact hode t y hy q
        rw [ft13_jetDeriv_congr M hnhds v]
        let F_X : ℂ × P9Pt → ℂ := fun p => X_H p.1 (Φ_poly t p.1 p.2) q
        have hΦp_ana : AnalyticAt ℂ (fun p : ℂ × P9Pt => Φ_poly t p.1 p.2) (0, w) :=
          finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M (Φ t) hV (hΦ_hol t) w hw 0
        have hFX_ana : AnalyticAt ℂ F_X (0, w) := by
          refine Finset.analyticAt_fun_sum (Finset.range M) fun r hr => ?_
          have hhh : DifferentiableOn ℂ (h (r + 1)) V :=
            hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
          have hvh : AnalyticAt ℂ (fun y => p81ContactVector (h (r + 1)) y q) w := by
            have hd : DifferentiableOn ℂ (fun y => p81ContactVector (h (r + 1)) y q) V := by
              have heq : (fun y => p81ContactVector (h (r + 1)) y q) =
                  p9ContactField (h (r + 1)) (fun y => y q) :=
                funext fun y => (p9ContactField_coord (h (r + 1)) y q).symm
              rw [heq]
              exact p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn
            exact C_holo_osgood P9Pt V _ hV hd w hw
          exact (hvh.comp_of_eq hΦp_ana hΦp_0).mul (analyticAt_fst.pow (r + 1))
        have hev := hFX_ana.eventually_analyticAt
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
        obtain ⟨p1, hp1, p2, hp2, hprod⟩ := hev
        obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hp1
        obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.eventually_nhds_iff_ball.mp hp2
        have hFX_on : AnalyticOnNhd ℂ F_X (Metric.ball 0 r ×ˢ Metric.ball w ρ) :=
          fun p hp => hprod (hball_r p.1 hp.1) (hball_ρ p.2 hp.2)
        have hsd := (C_6_amp_coeff_spatial_deriv P9Pt (Metric.ball w ρ) r F_X
          Metric.isOpen_ball hr hFX_on).2
        apply (C_5_jet_coeff_basic M).2.2.2.2.2
        intro k hk
        rw [jetCoeff_jetDeriv M _ w v hk, jetCoeff_neg, C_6_jet_coeff_trunc_formula]
        simp only [hk, ↓reduceIte]
        have hneg_fn : (fun y => jetCoeff M (-jetTrunc M (fun ε => X_H ε (Φ_poly t ε y) q)) k) =
            fun y => -ampTaylorCoeff (fun ε => F_X (ε, y)) k := by
          funext y
          rw [jetCoeff_neg, C_6_jet_coeff_trunc_formula]
          simp only [hk, ↓reduceIte]
          rfl
        rw [hneg_fn, fderiv_fun_neg]
        change -fderiv ℂ (fun y => ampTaylorCoeff (fun ε => F_X (ε, y)) k) w v = _
        congr 1
        have h1 := hsd k 1 w (Metric.mem_ball_self hρ) (fun _ => v)
        simpa only [iteratedFDeriv_one_apply] using h1
      have hΦ_diff_y : ∀ ε : ℂ, DifferentiableAt ℂ (fun y => Φ_poly t ε y) w := fun ε =>
        differentiableAt_pi.mpr fun d => by
          have hsum : (fun y => Φ_poly t ε y d) =
              fun y => ∑ k ∈ Finset.range (M + 1), jetCoeff M (Φ t y d) k * ε ^ k :=
            funext fun y => jetLift_eq_sum M (Φ t y d) ε
          rw [hsum]
          exact DifferentiableAt.fun_sum fun k _ =>
            ((hΦ_hol t d k).differentiableAt (hV.mem_nhds hw)).mul_const (ε ^ k)
      have hΦp_cur : AnalyticAt ℂ (fun ε => Φ_poly t ε w) 0 :=
        (finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M (Φ t) hV (hΦ_hol t) w hw 0).comp_of_eq
          (f := fun ε : ℂ => (ε, w)) (analyticAt_id.prod analyticAt_const) rfl
      have hnear_w : ∀ᶠ ε : ℂ in 𝓝 0, Φ_poly t ε w ∈ V :=
        hΦp_cur.continuousAt.tendsto.eventually (hV.mem_nhds (hΦp_0.symm ▸ hw))
      have hA_trunc : A t w = jetTrunc M (fun ε => ∑ r ∈ Finset.range M, p9D 0 (h (r + 1)) (Φ_poly t ε w) * ε ^ (r + 1)) := by
        dsimp only [A]
        rw [hcomp g_A hg_A_hol t w hw]
        congr 1
        funext ε
        rw [jetLift_eq_sum]
        dsimp only [g_A]
        have hcoeff_gA : ∀ k ∈ Finset.range (M + 1),
            jetCoeff M (∑ r ∈ Finset.range M,
              algebraMap ℂ (JetAlgebra M) (p9D 0 (h (r + 1)) (Φ_poly t ε w)) * parameter M ^ (r + 1)) k =
            if 1 ≤ k then p9D 0 (h k) (Φ_poly t ε w) else 0 := by
          intro k hk
          have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [jetCoeff_sum]
          by_cases hk1 : 1 ≤ k
          · simp only [hk1, ↓reduceIte]
            rw [Finset.sum_eq_single (k - 1)]
            · have hsub : k - 1 + 1 = k := by omega
              rw [hsub, ← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
                (C_5_jet_coeff_basic M).2.2.2.2.1 k k hk_le]
              simp only [↓reduceIte, mul_one]
            · intro r hr hne
              have hr_le : r + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
              have hne' : k ≠ r + 1 := by omega
              rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
                (C_5_jet_coeff_basic M).2.2.2.2.1 (r + 1) k hr_le]
              simp only [hne', ↓reduceIte, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp only [hk1, ↓reduceIte]
            refine Finset.sum_eq_zero fun r hr => ?_
            have hr_le : r + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
            have hne' : k ≠ r + 1 := by omega
            rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
              (C_5_jet_coeff_basic M).2.2.2.2.1 (r + 1) k hr_le]
            simp only [hne', ↓reduceIte, mul_zero]
        have hsum_eq : ∑ k ∈ Finset.range (M + 1),
            jetCoeff M (∑ r ∈ Finset.range M,
              algebraMap ℂ (JetAlgebra M) (p9D 0 (h (r + 1)) (Φ_poly t ε w)) * parameter M ^ (r + 1)) k * ε ^ k =
            ∑ k ∈ Finset.range (M + 1),
              (if 1 ≤ k then p9D 0 (h k) (Φ_poly t ε w) else 0) * ε ^ k :=
          Finset.sum_congr rfl fun k hk => by rw [hcoeff_gA k hk]
        rw [hsum_eq, Finset.sum_range_succ']
        simp
      have ha_lift : ∀ a : JetAlgebra M, AnalyticAt ℂ (fun ε => jetLift M a ε) 0 := fun a => by
        unfold jetLift; simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
      have ha_X : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => X_H ε (Φ_poly t ε w) q) 0 := by
        intro q
        refine Finset.analyticAt_fun_sum (Finset.range M) fun r hr => ?_
        have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
        have hvh : AnalyticAt ℂ (fun y => p81ContactVector (h (r + 1)) y q) w := by
          have hd : DifferentiableOn ℂ (fun y => p81ContactVector (h (r + 1)) y q) V := by
            have heq : (fun y => p81ContactVector (h (r + 1)) y q) =
                p9ContactField (h (r + 1)) (fun y => y q) :=
              funext fun y => (p9ContactField_coord (h (r + 1)) y q).symm
            rw [heq]
            exact p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn
          exact C_holo_osgood P9Pt V _ hV hd w hw
        exact (hvh.comp_of_eq hΦp_cur hΦp_0).mul (analyticAt_id.pow (r + 1))
      have ha_dX : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) q) w v) 0 := by
        intro q
        have hch : (fun ε => fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) q) w v) =ᶠ[𝓝 0]
            fun ε => ∑ r ∈ Finset.range M,
              (∑ d : Fin 5, jetLift M (ft13JetDeriv M (fun y => Φ t y d) w v) ε *
                p9D d (fun z => p81ContactVector (h (r + 1)) z q) (Φ_poly t ε w)) * ε ^ (r + 1) := by
          filter_upwards [hnear_w] with ε hε
          have hterm_d : ∀ r ∈ Finset.range M,
              DifferentiableAt ℂ (fun y => p81ContactVector (h (r + 1)) (Φ_poly t ε y) q * ε ^ (r + 1)) w := by
            intro r hr
            have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
            have hvh : DifferentiableAt ℂ (fun z => p81ContactVector (h (r + 1)) z q) (Φ_poly t ε w) := by
              have heq : (fun z => p81ContactVector (h (r + 1)) z q) =
                  p9ContactField (h (r + 1)) (fun z => z q) :=
                funext fun z => (p9ContactField_coord (h (r + 1)) z q).symm
              rw [heq]
              exact (p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn).differentiableAt
                (hV.mem_nhds hε)
            exact (hvh.comp w (hΦ_diff_y ε)).mul_const (ε ^ (r + 1))
          have hfd_sum : HasFDerivAt (fun y => X_H ε (Φ_poly t ε y) q)
              (∑ r ∈ Finset.range M,
                fderiv ℂ (fun y => p81ContactVector (h (r + 1)) (Φ_poly t ε y) q * ε ^ (r + 1)) w) w :=
            HasFDerivAt.fun_sum fun r hr => (hterm_d r hr).hasFDerivAt
          rw [hfd_sum.fderiv, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
          have hvh : DifferentiableAt ℂ (fun z => p81ContactVector (h (r + 1)) z q) (Φ_poly t ε w) := by
            have heq : (fun z => p81ContactVector (h (r + 1)) z q) =
                p9ContactField (h (r + 1)) (fun z => z q) :=
              funext fun z => (p9ContactField_coord (h (r + 1)) z q).symm
            rw [heq]
            exact (p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn).differentiableAt
              (hV.mem_nhds hε)
          have hmc := (hvh.hasFDerivAt.comp w (hΦ_diff_y ε).hasFDerivAt).mul_const (ε ^ (r + 1))
          have hval : fderiv ℂ (fun y => p81ContactVector (h (r + 1)) (Φ_poly t ε y) q * ε ^ (r + 1)) w v =
              fderiv ℂ (fun z => p81ContactVector (h (r + 1)) z q) (Φ_poly t ε w)
                (fderiv ℂ (fun y => Φ_poly t ε y) w v) * ε ^ (r + 1) := by
            change fderiv ℂ (fun y => ((fun z => p81ContactVector (h (r + 1)) z q) ∘ Φ_poly t ε) y * ε ^ (r + 1)) w v = _
            rw [hmc.fderiv]
            simp [mul_comm]
          rw [hval, fderiv_eq_sum_p9D hvh]
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [fderiv_pi_apply_coord (hΦ_diff_y ε) v d]
          change fderiv ℂ (fun y => jetLift M (Φ t y d) ε) w v * _ = _
          rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΦ_hol t d) hw v ε]
        refine AnalyticAt.congr ?_ hch.symm
        refine Finset.analyticAt_fun_sum (Finset.range M) fun r hr => ?_
        have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
        have hvh_on : DifferentiableOn ℂ (fun z => p81ContactVector (h (r + 1)) z q) V := by
          have heq : (fun z => p81ContactVector (h (r + 1)) z q) =
              p9ContactField (h (r + 1)) (fun z => z q) :=
            funext fun z => (p9ContactField_coord (h (r + 1)) z q).symm
          rw [heq]
          exact p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn
        refine (Finset.analyticAt_fun_sum Finset.univ fun d _ => ?_).mul (analyticAt_id.pow (r + 1))
        have hpd := C_holo_osgood P9Pt V _ hV (p9D_differentiableOn_local hV hvh_on d) w hw
        exact (ha_lift _).mul (hpd.comp_of_eq hΦp_cur hΦp_0)
      have ha_A : AnalyticAt ℂ (fun ε => ∑ r ∈ Finset.range M, p9D 0 (h (r + 1)) (Φ_poly t ε w) * ε ^ (r + 1)) 0 :=
        Finset.analyticAt_fun_sum (Finset.range M) fun r hr =>
          ((C_holo_osgood P9Pt V _ hV
            (p9D_differentiableOn_local hV (hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))) 0)
            w hw).comp_of_eq hΦp_cur hΦp_0).mul (analyticAt_id.pow (r + 1))
      have ha_ω_fn : AnalyticAt ℂ (fun ε =>
          k5Alpha (Φ_poly t ε w) (fderiv ℂ (fun y => Φ_poly t ε y) w v)) 0 := by
        have hrew : (fun ε => k5Alpha (Φ_poly t ε w) (fderiv ℂ (fun y => Φ_poly t ε y) w v)) =
            fun ε => jetLift M (ft13JetDeriv M (fun y => Φ t y 0) w v) ε +
              jetLift M (Φ t w 2) ε * jetLift M (ft13JetDeriv M (fun y => Φ t y 1) w v) ε +
              jetLift M (Φ t w 3) ε * jetLift M (ft13JetDeriv M (fun y => Φ t y 4) w v) ε := by
          funext ε
          unfold k5Alpha
          rw [fderiv_pi_apply_coord (hΦ_diff_y ε) v 0, fderiv_pi_apply_coord (hΦ_diff_y ε) v 1,
            fderiv_pi_apply_coord (hΦ_diff_y ε) v 4]
          change fderiv ℂ (fun y => jetLift M (Φ t y 0) ε) w v +
              jetLift M (Φ t w 2) ε * fderiv ℂ (fun y => jetLift M (Φ t y 1) ε) w v +
              jetLift M (Φ t w 3) ε * fderiv ℂ (fun y => jetLift M (Φ t y 4) ε) w v = _
          rw [fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΦ_hol t 0) hw v ε,
            fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΦ_hol t 1) hw v ε,
            fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΦ_hol t 4) hw v ε]
        rw [hrew]
        exact ((ha_lift _).add ((ha_lift _).mul (ha_lift _))).add ((ha_lift _).mul (ha_lift _))
      have hcartan_near : (fun ε =>
          fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 0) w v +
          jetLift M (Φ t w 2) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 1) w v +
          jetLift M (Φ t w 3) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 4) w v +
          X_H ε (Φ_poly t ε w) 2 * jetLift M (ft13JetDeriv M (fun y => Φ t y 1) w v) ε +
          X_H ε (Φ_poly t ε w) 3 * jetLift M (ft13JetDeriv M (fun y => Φ t y 4) w v) ε) =ᶠ[𝓝 0]
          fun ε => (∑ r ∈ Finset.range M, p9D 0 (h (r + 1)) (Φ_poly t ε w) * ε ^ (r + 1)) *
            k5Alpha (Φ_poly t ε w) (fderiv ℂ (fun y => Φ_poly t ε y) w v) := by
        filter_upwards [hnear_w] with ε hε
        let y := Φ_poly t ε w
        let u := fderiv ℂ (fun z => Φ_poly t ε z) w v
        have hu1 : jetLift M (ft13JetDeriv M (fun z => Φ t z 1) w v) ε = u 1 := by
          dsimp only [u]
          rw [fderiv_pi_apply_coord (hΦ_diff_y ε) v 1]
          change _ = fderiv ℂ (fun z => jetLift M (Φ t z 1) ε) w v
          exact (fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΦ_hol t 1) hw v ε).symm
        have hu4 : jetLift M (ft13JetDeriv M (fun z => Φ t z 4) w v) ε = u 4 := by
          dsimp only [u]
          rw [fderiv_pi_apply_coord (hΦ_diff_y ε) v 4]
          change _ = fderiv ℂ (fun z => jetLift M (Φ t z 4) ε) w v
          exact (fderiv_jetLift_eq_jetLift_jetDeriv M hV (hΦ_hol t 4) hw v ε).symm
        have hdX_sum : ∀ q : Fin 5,
            fderiv ℂ (fun z => X_H ε (Φ_poly t ε z) q) w v =
              ∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u q * ε ^ (r + 1) := by
          intro q
          have hterm_d : ∀ r ∈ Finset.range M,
              DifferentiableAt ℂ (fun z => p81ContactVector (h (r + 1)) (Φ_poly t ε z) q * ε ^ (r + 1)) w := by
            intro r hr
            have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
            have hvh : DifferentiableAt ℂ (fun z => p81ContactVector (h (r + 1)) z q) y := by
              have heq : (fun z => p81ContactVector (h (r + 1)) z q) =
                  p9ContactField (h (r + 1)) (fun z => z q) :=
                funext fun z => (p9ContactField_coord (h (r + 1)) z q).symm
              rw [heq]
              exact (p9ContactField_differentiableOn_local hV hhh (differentiable_apply q).differentiableOn).differentiableAt
                (hV.mem_nhds hε)
            exact (hvh.comp w (hΦ_diff_y ε)).mul_const (ε ^ (r + 1))
          have hfd_sum : HasFDerivAt (fun z => X_H ε (Φ_poly t ε z) q)
              (∑ r ∈ Finset.range M,
                fderiv ℂ (fun z => p81ContactVector (h (r + 1)) (Φ_poly t ε z) q * ε ^ (r + 1)) w) w :=
            HasFDerivAt.fun_sum fun r hr => (hterm_d r hr).hasFDerivAt
          rw [hfd_sum.fderiv, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
          have hX_all : DifferentiableAt ℂ (p81ContactVector (h (r + 1))) y := by
            refine differentiableAt_pi.mpr fun d => ?_
            have heq : (fun z => p81ContactVector (h (r + 1)) z d) =
                p9ContactField (h (r + 1)) (fun z => z d) :=
              funext fun z => (p9ContactField_coord (h (r + 1)) z d).symm
            rw [heq]
            exact (p9ContactField_differentiableOn_local hV hhh (differentiable_apply d).differentiableOn).differentiableAt
              (hV.mem_nhds hε)
          have hvh : DifferentiableAt ℂ (fun z => p81ContactVector (h (r + 1)) z q) y :=
            differentiableAt_pi.mp hX_all q
          have hmc := (hvh.hasFDerivAt.comp w (hΦ_diff_y ε).hasFDerivAt).mul_const (ε ^ (r + 1))
          have hval : fderiv ℂ (fun z => p81ContactVector (h (r + 1)) (Φ_poly t ε z) q * ε ^ (r + 1)) w v =
              fderiv ℂ (fun z => p81ContactVector (h (r + 1)) z q) y u * ε ^ (r + 1) := by
            change fderiv ℂ (fun z => ((fun x => p81ContactVector (h (r + 1)) x q) ∘ Φ_poly t ε) z * ε ^ (r + 1)) w v = _
            rw [hmc.fderiv]
            simp [y, u, mul_comm]
          rw [hval, ← fderiv_pi_apply_coord hX_all u q]
        rw [hu1, hu4, hdX_sum 0, hdX_sum 1, hdX_sum 4, Finset.sum_mul]
        dsimp only [X_H, ft13FlowField]
        have hrew_lhs :
            (∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u 0 * ε ^ (r + 1)) +
            y 2 * (∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u 1 * ε ^ (r + 1)) +
            y 3 * (∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u 4 * ε ^ (r + 1)) +
            (∑ r ∈ Finset.range M, p81ContactVector (h (r + 1)) y 2 * ε ^ (r + 1)) * u 1 +
            (∑ r ∈ Finset.range M, p81ContactVector (h (r + 1)) y 3 * ε ^ (r + 1)) * u 4 =
            ∑ r ∈ Finset.range M,
              (k5Alpha y (fderiv ℂ (p81ContactVector (h (r + 1))) y u) +
                p81ContactVector (h (r + 1)) y 2 * u 1 +
                p81ContactVector (h (r + 1)) y 3 * u 4) * ε ^ (r + 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, k5Alpha]
          refine Finset.sum_congr rfl fun r _ => by ring
        change (∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u 0 * ε ^ (r + 1)) +
            y 2 * (∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u 1 * ε ^ (r + 1)) +
            y 3 * (∑ r ∈ Finset.range M, fderiv ℂ (p81ContactVector (h (r + 1))) y u 4 * ε ^ (r + 1)) +
            (∑ r ∈ Finset.range M, p81ContactVector (h (r + 1)) y 2 * ε ^ (r + 1)) * u 1 +
            (∑ r ∈ Finset.range M, p81ContactVector (h (r + 1)) y 3 * ε ^ (r + 1)) * u 4 =
          ∑ r ∈ Finset.range M, p9D 0 (h (r + 1)) y * ε ^ (r + 1) * k5Alpha y u
        rw [hrew_lhs]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hhh := hh (r + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
        rw [k5Alpha_fderiv_contactVector hV hhh hε u]
        ring
      have htr_cartan := contactJetTrunc_congr M hcartan_near
      have hω_tr : jetTrunc M (fun ε => k5Alpha (Φ_poly t ε w) (fderiv ℂ (fun y => Φ_poly t ε y) w v)) =
          ft13JetAlphaPullback M (Φ t) w v := (ft13_jetAlphaPullback_eq_trunc M hV (hΦ_hol t) hw v).symm
      rw [(C_6_jet_trunc_ring_hom M _ _ ha_A ha_ω_fn).2.1, ← hA_trunc, hω_tr] at htr_cartan
      have ha_t1 : AnalyticAt ℂ (fun ε => jetLift M (Φ t w 2) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 1) w v) 0 :=
        (ha_lift _).mul (ha_dX 1)
      have ha_t4 : AnalyticAt ℂ (fun ε => jetLift M (Φ t w 3) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 4) w v) 0 :=
        (ha_lift _).mul (ha_dX 4)
      have ha_x2 : AnalyticAt ℂ (fun ε => X_H ε (Φ_poly t ε w) 2 * jetLift M (ft13JetDeriv M (fun y => Φ t y 1) w v) ε) 0 :=
        (ha_X 2).mul (ha_lift _)
      have ha_x3 : AnalyticAt ℂ (fun ε => X_H ε (Φ_poly t ε w) 3 * jetLift M (ft13JetDeriv M (fun y => Φ t y 4) w v) ε) 0 :=
        (ha_X 3).mul (ha_lift _)
      have ha_s1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 0) w v +
          jetLift M (Φ t w 2) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 1) w v) 0 :=
        (ha_dX 0).add ha_t1
      have ha_s2 : AnalyticAt ℂ (fun ε => (fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 0) w v +
          jetLift M (Φ t w 2) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 1) w v) +
          jetLift M (Φ t w 3) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 4) w v) 0 :=
        ha_s1.add ha_t4
      have ha_s3 : AnalyticAt ℂ (fun ε => ((fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 0) w v +
          jetLift M (Φ t w 2) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 1) w v) +
          jetLift M (Φ t w 3) ε * fderiv ℂ (fun y => X_H ε (Φ_poly t ε y) 4) w v) +
          X_H ε (Φ_poly t ε w) 2 * jetLift M (ft13JetDeriv M (fun y => Φ t y 1) w v) ε) 0 :=
        ha_s2.add ha_x2
      rw [(C_6_jet_trunc_ring_hom M _ _ ha_s3 ha_x3).1,
        (C_6_jet_trunc_ring_hom M _ _ ha_s2 ha_x2).1,
        (C_6_jet_trunc_ring_hom M _ _ ha_s1 ha_t4).1,
        (C_6_jet_trunc_ring_hom M _ _ (ha_dX 0) ha_t1).1,
        (C_6_jet_trunc_ring_hom M _ _ (ha_lift _) (ha_dX 1)).2.1,
        (C_6_jet_trunc_ring_hom M _ _ (ha_lift _) (ha_dX 4)).2.1,
        (C_6_jet_trunc_ring_hom M _ _ (ha_X 2) (ha_lift _)).2.1,
        (C_6_jet_trunc_ring_hom M _ _ (ha_X 3) (ha_lift _)).2.1,
        C_6_jet_trunc_lift, C_6_jet_trunc_lift, C_6_jet_trunc_lift, C_6_jet_trunc_lift] at htr_cartan
      rw [hdt_ω, hspatial_ode 0, hspatial_ode 1, hspatial_ode 4, hode t w hw 2, hode t w hw 3]
      change _ = -A t w * ft13JetAlphaPullback M (Φ t) w v
      linear_combination -htr_cartan
    let P_cur : ℂ → JetAlgebra M := fun t => ft13JetExp M (I t w) * ω t
    have hI_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (I s w) k) :=
      (ft13_flowAntideriv_derivT M h g_A w 0).1
    have hexpI_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (ft13JetExp M (I s w)) k) := by
      intro k hk s
      have hrew : (fun u => jetCoeff M (ft13JetExp M (I u w)) k) =
          fun u => ∑ m ∈ Finset.range (M + 1), (m.factorial : ℂ)⁻¹ * jetCoeff M (I u w ^ m) k :=
        funext fun u => by
          unfold ft13JetExp
          rw [jetCoeff_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
      rw [hrew]
      exact DifferentiableAt.fun_sum fun m _ =>
        (differentiableAt_const _).mul ((ft13_jetDerivT_pow (fun j hj => hI_diff j hj s) m).1 k hk)
    have hP_diff : ∀ k ≤ M, Differentiable ℂ (fun s => jetCoeff M (P_cur s) k) := by
      intro k hk s
      have hrew : (fun u => jetCoeff M (P_cur u) k) =
          fun u => ∑ i ∈ Finset.range (k + 1),
            jetCoeff M (ft13JetExp M (I u w)) i * jetCoeff M (ω u) (k - i) :=
        funext fun u => jetCoeff_mul M _ _ hk
      rw [hrew]
      refine DifferentiableAt.fun_sum fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (hexpI_diff i (hi_le.trans hk) s).mul (hω_diff (k - i) (by omega) s)
    have hP_deriv : ∀ t : ℂ, ft13JetDerivT M P_cur t = 0 := by
      intro t
      dsimp only [P_cur]
      rw [ft13_jetDerivT_mul (fun k hk => hexpI_diff k hk t) (fun k hk => hω_diff k hk t),
        ft13_jetDerivT_exp (fun k hk => hI_diff k hk t) (fun s => hI_res s w),
        (ft13_flowAntideriv_derivT M h g_A w t).2, hω_ode t]
      ring
    have hP10 := ft13_jet_eq_of_derivT_eq_zero hP_diff hP_deriv 1
    have hI0 : I 0 w = 0 := by
      unfold I ft13FlowAntideriv
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [zero_pow (Nat.succ_ne_zero n)]
    have hω0 : ω 0 = algebraMap ℂ (JetAlgebra M) (k5Alpha w v) := by
      have hnhds : Φ 0 =ᶠ[𝓝 w] fun y q => algebraMap ℂ (JetAlgebra M) (y q) :=
        Filter.Eventually.of_forall fun y => funext fun q => ft13_flowOp_zero_t M h _ y
      dsimp only [ω]
      rw [ft13_jetAlphaPullback_congr M hnhds v]
      unfold ft13JetAlphaPullback
      rw [ft13_jetDeriv_algebraMap, ft13_jetDeriv_algebraMap, ft13_jetDeriv_algebraMap]
      have hfd : ∀ q : Fin 5, fderiv ℂ (fun y : P9Pt => y q) w v = v q := fun q => by
        have : (fun y : P9Pt => y q) = (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) := rfl
        rw [this, ContinuousLinearMap.fderiv]; rfl
      rw [hfd 0, hfd 1, hfd 4, ← map_mul, ← map_mul, ← map_add, ← map_add]
      rfl
    have hP1 : ft13JetExp M (I 1 w) * ω 1 = algebraMap ℂ (JetAlgebra M) (k5Alpha w v) := by
      simpa only [P_cur, hI0, ft13_jetExp_zero, one_mul, hω0] using hP10
    calc ω 1 = (ft13JetExp M (-I 1 w) * ft13JetExp M (I 1 w)) * ω 1 := by
          rw [ft13_jetExp_mul_neg (hI_res 1 w), one_mul]
      _ = ft13JetExp M (-I 1 w) * (ft13JetExp M (I 1 w) * ω 1) := by rw [mul_assoc]
      _ = μ w * algebraMap ℂ (JetAlgebra M) (k5Alpha w v) := by rw [hP1]

private theorem ft13_formalContact_fromLog [FT13ZeroLiftContactHyp T_5_flat_charts_contact] [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) {U V : Set P9Pt}
    (hU : IsOpen U) (hV : IsOpen V) (hov : U ⊆ k5Overlap i j) (hmaps : MapsTo (k5Transition i j) U V)
    (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) :
    FT13IsFormalContactMap M (generationPointFromLog M h i j) U := by
  let F_h : P9Pt → Fin 5 → JetAlgebra M := fun w q =>
    ft13FlowOp M h 1 (fun y => algebraMap ℂ (JetAlgebra M) (y q)) w
  let flat : P9Pt → Fin 5 → JetAlgebra M := fun z q =>
    algebraMap ℂ (JetAlgebra M) (k5Transition i j z q)
  have hF_hol : ∀ q, JetHolomorphicOn M (fun w => F_h w q) V := fun q =>
    ft13_flowOp_hol hV hh 1 (jetHolomorphicOn_algebraMap (differentiable_apply q).differentiableOn)
  have hflat_hol : ∀ q, JetHolomorphicOn M (fun z => flat z q) U := fun q =>
    jetHolomorphicOn_algebraMap fun z hz =>
      (differentiableAt_pi.mp (C_5_flat_charts_contact.1 i j z (hov hz)).1 q).differentiableWithinAt
  have hflat_body : ∀ z ∈ U, stagePointJetBody M (flat z) ∈ V := by
    intro z hz
    have hb : stagePointJetBody M (flat z) = k5Transition i j z :=
      funext fun q => (residue M).commutes (k5Transition i j z q)
    rw [hb]
    exact hmaps hz
  have hcomp_c := ft13_formalContact_comp hU hV hF_hol hflat_hol hflat_body
    (ft13_formalContact_flow M h hV hh) (ft13_formalContact_flat M i j hov)
  refine ft13_formalContact_congr hU hcomp_c fun z _ q => ?_
  exact congrFun (contactPointEval_constant C_5_jet_coeff_basic C_6_jet_trunc_lift M F_h
    (k5Transition i j z)) q

private theorem ft13_zeroLift_formalContact [FT13ZeroLiftContactHyp T_5_flat_charts_cocycle] [FT13ZeroLiftContactHyp T_5_flat_charts_contact] [FT13ZeroLiftContactHyp T_5_ideal_calculus] [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j)
    (i j : K5Chart) :
    FT13IsFormalContactMap (N + 1) ((ft13ZeroLift P previous).point i j)
      (sec5TubeOverlap δ R i j) := by
  let U := ft13ZeroLift P previous
  let S := sec5TubeOverlap δ R
  have hS_open : ∀ a b, IsOpen (S a b) := fun a b =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ R a b
  obtain ⟨hU_hol, _, hU_body, hU_inv, hU_ind, _⟩ :=
    ft13_zeroLift_props hP hPrev hInd hGauge hsub
  have hlog_diff : ∀ a b k, 1 ≤ k → k ≤ N + 1 → DifferentiableOn ℂ (U.logCoeff a b k) (S b a) := by
    intro a b k _ _
    by_cases hkn : k ≤ N
    · have hrew : U.logCoeff a b k = previous.logCoeff a b k := by
        funext z
        simp only [U, ft13ZeroLift, ft13ZeroLog, hkn, ↓reduceIte]
      rw [hrew]
      have hana : AnalyticOnNhd ℂ (previous.logCoeff a b k) (previous.overlap b a) := by
        have h0 := (C_5_ideal_calculus 5 k5NormalIdx (previous.overlap b a) (hPrev.2.1 b a).1)
        exact (h0.1 _).mp (h0.2.1 0 _ (h0.2.1 1 _ (h0.2.1 2 _ (hGauge a b k))))
      exact hana.differentiableOn.mono (hsub b a)
    · have hrew : U.logCoeff a b k = fun _ => 0 := by
        funext z
        simp only [U, ft13ZeroLift, ft13ZeroLog, hkn, ↓reduceIte, Pi.zero_apply]
      rw [hrew]
      exact differentiableOn_const 0
  have hS_maps : ∀ a b, MapsTo (k5Transition a b) (S a b) (S b a) := by
    intro a b z hz
    have hback := C_5_flat_charts_cocycle.2.1 a b z hz.2.1
    exact ⟨hz.2.2, hback.1, hback.2.symm ▸ hz.1⟩
  have hind_case : ∀ a b, P.independent a b → FT13IsFormalContactMap (N + 1) (U.point a b) (S a b) := by
    intro a b hab
    have hfc := ft13_formalContact_fromLog (N + 1) (U.logCoeff a b) a b
      (hS_open a b) (hS_open b a) (fun _ hz => hz.2.1) (hS_maps a b) (hlog_diff a b)
    exact ft13_formalContact_congr (hS_open a b) hfc fun z hz q => (hU_ind a b hab z hz q).symm
  by_cases hij : i = j
  · subst hij
    refine ft13_formalContact_congr (hS_open i i)
      (ft13_formalContact_flat (N + 1) i i (fun _ hz => hz.2.1)) fun z _ q => ?_
    have htr : k5Transition i i z = z := (C_5_flat_charts_cocycle.1 i z).2.1
    rw [htr]
    change algebraMap ℂ (JetAlgebra (N + 1)) (z q) = U.point i i z q
    dsimp only [U, ft13ZeroLift]
    simp only [↓reduceIte]
  · by_cases hpi : P.independent i j
    · exact hind_case i j hpi
    · have hpj : P.independent j i := not_not.mp ((hP.2.2.1 i j hij).not.mp hpi)
      exact ft13_formalContact_inv (hS_open j i) (hS_open i j) (hU_hol j i) (hU_hol i j)
        (fun z hz => by rw [hU_body i j z hz]; exact hS_maps i j hz)
        (hind_case j i hpj) (hU_inv i j)

private theorem ft13_zeroLift_contactTriple [FT13ZeroLiftContactHyp T_5_flat_charts_cocycle] [FT13ZeroLiftContactHyp T_5_flat_charts_contact] [FT13ZeroLiftContactHyp T_5_ideal_calculus] [FT13ZeroLiftContactHyp T_5_jet_coeff_basic] [FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftContactHyp T_6_jet_trunc_lift] [FT13ZeroLiftContactHyp T_6_jet_trunc_residue] [FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftContactHyp T_holo_osgood] [FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1] [FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j)
    (i j k : K5Chart) {x : P9Pt}
    (hx_ij : x ∈ sec5TubeOverlap δ R i j) (hx_ik : x ∈ sec5TubeOverlap δ R i k)
    (hy_jk : k5Transition i j x ∈ sec5TubeOverlap δ R j k) :
    let U := ft13ZeroLift P previous
    sec5TrialTripleDisplacement N U i j k x =
      -p81ContactVector (sec5TrialTripleHamiltonian N U i j k) (k5Transition i k x) := by
  intro U
  let S := sec5TubeOverlap δ R
  have hS_open : ∀ a b, IsOpen (S a b) := fun a b =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ R a b
  obtain ⟨hU_hol, _, hU_body, hU_inv, _, htriple_hi⟩ :=
    ft13_zeroLift_props hP hPrev hInd hGauge hsub
  have hfc := fun a b => ft13_zeroLift_formalContact hP hPrev hInd hGauge hsub a b
  let W : Set P9Pt := S k i ∩ S k j ∩ (k5Transition k i) ⁻¹' (S i j)
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (k5Transition k i) (S k i) := fun p hp =>
      (C_5_flat_charts_contact.1 k i p hp.2.1).1.continuousAt.continuousWithinAt
    have h1 : IsOpen (S k i ∩ (k5Transition k i) ⁻¹' (S i j)) :=
      hcont.isOpen_inter_preimage (hS_open k i) (hS_open i j)
    have hrew : W = (S k i ∩ (k5Transition k i) ⁻¹' (S i j)) ∩ S k j := by
      ext p; simp only [W, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hrew]
    exact h1.inter (hS_open k j)
  let W_src : Set P9Pt := S i j ∩ S i k ∩ (k5Transition i j) ⁻¹' (S j k)
  have hWsrc_open : IsOpen W_src := by
    have hcont : ContinuousOn (k5Transition i j) (S i j) := fun p hp =>
      (C_5_flat_charts_contact.1 i j p hp.2.1).1.continuousAt.continuousWithinAt
    have h1 : IsOpen (S i j ∩ (k5Transition i j) ⁻¹' (S j k)) :=
      hcont.isOpen_inter_preimage (hS_open i j) (hS_open j k)
    have hrew : W_src = (S i j ∩ (k5Transition i j) ⁻¹' (S j k)) ∩ S i k := by
      ext p; simp only [W_src, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hrew]
    exact h1.inter (hS_open i k)
  have hW_to_src : ∀ w ∈ W, k5Transition k i w ∈ W_src := by
    intro w ⟨⟨hw_ki, hw_kj⟩, hw_ij⟩
    have hback_ki := C_5_flat_charts_cocycle.2.1 k i w hw_ki.2.1
    have hback_kj := C_5_flat_charts_cocycle.2.1 k j w hw_kj.2.1
    have hki_ik : k5Transition k i w ∈ S i k := ⟨hw_ki.2.2, hback_ki.1, hback_ki.2.symm ▸ hw_ki.1⟩
    have hcomp := (C_5_flat_charts_cocycle.2.2.1 k i j w hw_ki.2.1 hw_ij.2.1).2.1
    have hkj_jk : k5Transition k j w ∈ S j k := ⟨hw_kj.2.2, hback_kj.1, hback_kj.2.symm ▸ hw_kj.1⟩
    exact ⟨⟨hw_ij, hki_ik⟩, by change k5Transition i j (k5Transition k i w) ∈ S j k; rw [hcomp]; exact hkj_jk⟩
  let z₀ : P9Pt := k5Transition i k x
  have hz₀_W : z₀ ∈ W := by
    have hback_ik := C_5_flat_charts_cocycle.2.1 i k x hx_ik.2.1
    have hcomp_ijk := (C_5_flat_charts_cocycle.2.2.1 i j k x hx_ij.2.1 hy_jk.2.1).2.1
    have hback_jk := C_5_flat_charts_cocycle.2.1 j k (k5Transition i j x) hy_jk.2.1
    have hz₀_ki : z₀ ∈ S k i := ⟨hx_ik.2.2, hback_ik.1, hback_ik.2.symm ▸ hx_ik.1⟩
    have hz₀_kj : z₀ ∈ S k j := by
      rw [show z₀ = k5Transition j k (k5Transition i j x) from hcomp_ijk.symm]
      exact ⟨hy_jk.2.2, hback_jk.1, hback_jk.2.symm ▸ hy_jk.1⟩
    exact ⟨⟨hz₀_ki, hz₀_kj⟩, by change k5Transition k i z₀ ∈ S i j; rw [hback_ik.2]; exact hx_ij⟩
  let Ψ_12 := generationPointComp (N + 1) (U.point j k) (U.point i j)
  have hΨ12_hol : ∀ q, JetHolomorphicOn (N + 1) (fun y => Ψ_12 y q) W_src := fun q =>
    ft13_generationPointComp_hol (N + 1) (U.point j k) (U.point i j) hWsrc_open (hS_open j k)
      (fun d m => (hU_hol i j d m).mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (hU_hol j k) (fun y hy => by rw [hU_body i j y hy.1.1]; exact hy.2) q
  have hΨ12_fc : FT13IsFormalContactMap (N + 1) Ψ_12 W_src :=
    ft13_formalContact_comp hWsrc_open (hS_open j k) (hU_hol j k)
      (fun d m => (hU_hol i j d m).mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (fun y hy => by rw [hU_body i j y hy.1.1]; exact hy.2)
      (hfc j k) (ft13_formalContact_mono (Set.inter_subset_left.trans Set.inter_subset_left) (hfc i j))
  let T := generationPointComp (N + 1) Ψ_12 (U.point k i)
  have hT_fc : FT13IsFormalContactMap (N + 1) T W :=
    ft13_formalContact_comp hW_open hWsrc_open hΨ12_hol
      (fun d m => (hU_hol k i d m).mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (fun w hw => by rw [hU_body k i w hw.1.1]; exact hW_to_src w hw)
      hΨ12_fc (ft13_formalContact_mono (Set.inter_subset_left.trans Set.inter_subset_left) (hfc k i))
  let V : P9Pt → P9Pt := fun w => sec5TrialTripleDisplacement N U i j k (k5Transition k i w)
  have hV_diff : ∀ q : Fin 5, DifferentiableOn ℂ (fun w => V w q) W := by
    intro q
    have hV0_diff : DifferentiableOn ℂ (fun y => sec5TrialTripleDisplacement N U i j k y q) W_src := by
      have hrew : (fun y => sec5TrialTripleDisplacement N U i j k y q) = fun y =>
          jetCoeff (N + 1) (Ψ_12 y q) (N + 1) - jetCoeff (N + 1) (U.point i k y q) (N + 1) :=
        funext fun y => jetCoeff_sub (N + 1) _ _ (N + 1)
      rw [hrew]
      exact (hΨ12_hol q (N + 1)).sub
        ((hU_hol i k q (N + 1)).mono (Set.inter_subset_left.trans Set.inter_subset_right))
    have hki_diff : DifferentiableOn ℂ (k5Transition k i) W := fun w hw =>
      (C_5_flat_charts_contact.1 k i w hw.1.1.2.1).1.differentiableWithinAt
    exact hV0_diff.comp hki_diff hW_to_src
  have hT_eq : ∀ w ∈ W, ∀ q : Fin 5,
      T w q = algebraMap ℂ (JetAlgebra (N + 1)) (w q) + V w q • highestGenerator N := by
    intro w hw q
    have houter := sec5HighestPointOuterLaw_proof C_holo_osgood C_5_jet_coeff_basic
      C_6_jet_trunc_lift C_6_jet_trunc_residue C_6_jet_trunc_ring_hom N
    have hV0_diff : DifferentiableOn ℂ (fun y => sec5TrialTripleDisplacement N U i j k y q) W_src := by
      have hrew : (fun y => sec5TrialTripleDisplacement N U i j k y q) = fun y =>
          jetCoeff (N + 1) (Ψ_12 y q) (N + 1) - jetCoeff (N + 1) (U.point i k y q) (N + 1) :=
        funext fun y => jetCoeff_sub (N + 1) _ _ (N + 1)
      rw [hrew]
      exact (hΨ12_hol q (N + 1)).sub
        ((hU_hol i k q (N + 1)).mono (Set.inter_subset_left.trans Set.inter_subset_right))
    have hV0_ana : AnalyticAt ℂ (fun y => sec5TrialTripleDisplacement N U i j k y q)
        (stagePointJetBody (N + 1) (U.point k i w)) := by
      rw [hU_body k i w hw.1.1]
      exact C_holo_osgood P9Pt W_src _ hWsrc_open hV0_diff _ (hW_to_src w hw)
    have ho := houter Ψ_12 (U.point i k) (fun y => sec5TrialTripleDisplacement N U i j k y)
      W_src hWsrc_open hΨ12_hol
      (fun d m => (hU_hol i k d m).mono (Set.inter_subset_left.trans Set.inter_subset_right))
      (U.point k i w) (by rw [hU_body k i w hw.1.1]; exact hW_to_src w hw)
      (fun y hy d => htriple_hi i j k y hy.1.1 hy.1.2 hy.2 d) q hV0_ana
    rw [hU_body k i w hw.1.1] at ho
    have hinv_ik : stagePointJetEval (N + 1) (U.point i k) (U.point k i w) q =
        algebraMap ℂ (JetAlgebra (N + 1)) (w q) := hU_inv k i w hw.1.1 q
    change stagePointJetEval (N + 1) Ψ_12 (U.point k i w) q = _
    rw [← hinv_ik]
    exact eq_add_of_sub_eq' ho
  obtain ⟨μ, _, _, hμ_eq⟩ := hT_fc
  have hT_nhds : T =ᶠ[𝓝 z₀] fun w q => algebraMap ℂ (JetAlgebra (N + 1)) (w q) +
      V w q • highestGenerator N := by
    filter_upwards [hW_open.mem_nhds hz₀_W] with w hw
    exact funext fun q => hT_eq w hw q
  have h1_hi : jetCoeff (N + 1) (highestGenerator N) (N + 1) = 1 := by
    simpa [highestGenerator] using (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl
  have hhi_sq : highestGenerator N * highestGenerator N = 0 := by
    change parameter (N + 1) ^ (N + 1) * parameter (N + 1) ^ (N + 1) = 0
    rw [← pow_add]
    exact parameter_pow_eq_zero_of_gt (N + 1) (N + 1 + (N + 1)) (by omega)
  have hderiv_T : ∀ q : Fin 5, ∀ v : P9Pt,
      ft13JetDeriv (N + 1) (fun w => T w q) z₀ v =
        algebraMap ℂ (JetAlgebra (N + 1)) (v q) +
          fderiv ℂ (fun w => V w q) z₀ v • highestGenerator N := by
    intro q v
    have hq_nhds : (fun w => T w q) =ᶠ[𝓝 z₀]
        fun w => algebraMap ℂ (JetAlgebra (N + 1)) (w q) + V w q • highestGenerator N := by
      filter_upwards [hT_nhds] with w hw
      exact congrFun hw q
    rw [ft13_jetDeriv_congr (N + 1) hq_nhds v]
    apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
    intro r hr
    rw [jetCoeff_jetDeriv (N + 1) _ z₀ v hr, (C_5_jet_coeff_basic (N + 1)).1,
      (C_5_jet_coeff_basic (N + 1)).2.2.2.1, (C_5_jet_coeff_basic (N + 1)).2.1]
    have hcoeff_fn : (fun w => jetCoeff (N + 1)
        (algebraMap ℂ (JetAlgebra (N + 1)) (w q) + V w q • highestGenerator N) r) =
        fun w => (if r = 0 then w q else 0) +
          V w q * (if r = N + 1 then 1 else 0) := by
      funext w
      rw [(C_5_jet_coeff_basic (N + 1)).1, (C_5_jet_coeff_basic (N + 1)).2.2.2.1,
        (C_5_jet_coeff_basic (N + 1)).2.1]
      congr 2
      simpa [highestGenerator] using (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) r le_rfl
    have hhi_r : jetCoeff (N + 1) (highestGenerator N) r = if r = N + 1 then 1 else 0 := by
      simpa [highestGenerator] using (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) r le_rfl
    rw [hcoeff_fn, hhi_r]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, Nat.zero_ne_add_one, mul_zero, add_zero]
      have : (fun w : P9Pt => w q) = (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ) := rfl
      rw [this, ContinuousLinearMap.fderiv]; rfl
    · by_cases hrN : r = N + 1
      · subst hrN
        simp only [hr0, ↓reduceIte, zero_add, mul_one]
      · simp only [hr0, hrN, ↓reduceIte, mul_zero, add_zero, fderiv_const_apply]; rfl
  have htop_law : ∀ v : P9Pt,
      (fderiv ℂ (fun w => V w 0) z₀ v + z₀ 2 * fderiv ℂ (fun w => V w 1) z₀ v +
        z₀ 3 * fderiv ℂ (fun w => V w 4) z₀ v) + V z₀ 2 * v 1 + V z₀ 3 * v 4 =
        jetCoeff (N + 1) (μ z₀) (N + 1) * k5Alpha z₀ v := by
    intro v
    have hpull := hμ_eq z₀ hz₀_W v
    unfold ft13JetAlphaPullback at hpull
    rw [hderiv_T 0 v, hderiv_T 1 v, hderiv_T 4 v, hT_eq z₀ hz₀_W 2, hT_eq z₀ hz₀_W 3] at hpull
    have hexpand :
        (algebraMap ℂ (JetAlgebra (N + 1)) (v 0) + fderiv ℂ (fun w => V w 0) z₀ v • highestGenerator N) +
        (algebraMap ℂ (JetAlgebra (N + 1)) (z₀ 2) + V z₀ 2 • highestGenerator N) *
          (algebraMap ℂ (JetAlgebra (N + 1)) (v 1) + fderiv ℂ (fun w => V w 1) z₀ v • highestGenerator N) +
        (algebraMap ℂ (JetAlgebra (N + 1)) (z₀ 3) + V z₀ 3 • highestGenerator N) *
          (algebraMap ℂ (JetAlgebra (N + 1)) (v 4) + fderiv ℂ (fun w => V w 4) z₀ v • highestGenerator N) =
        algebraMap ℂ (JetAlgebra (N + 1)) (k5Alpha z₀ v) +
          ((fderiv ℂ (fun w => V w 0) z₀ v + z₀ 2 * fderiv ℂ (fun w => V w 1) z₀ v +
            z₀ 3 * fderiv ℂ (fun w => V w 4) z₀ v) + V z₀ 2 * v 1 + V z₀ 3 * v 4) •
            highestGenerator N := by
      simp only [Algebra.smul_def, k5Alpha, map_add, map_mul]
      linear_combination
        (algebraMap ℂ (JetAlgebra (N + 1)) (V z₀ 2) * algebraMap ℂ _ (fderiv ℂ (fun w => V w 1) z₀ v) +
          algebraMap ℂ _ (V z₀ 3) * algebraMap ℂ _ (fderiv ℂ (fun w => V w 4) z₀ v)) * hhi_sq
    rw [hexpand] at hpull
    have hcoeff := congrArg (fun a => jetCoeff (N + 1) a (N + 1)) hpull
    rw [(C_5_jet_coeff_basic (N + 1)).1, (C_5_jet_coeff_basic (N + 1)).2.2.2.1] at hcoeff
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add] at hcoeff
    rw [(C_5_jet_coeff_basic (N + 1)).2.1, h1_hi, mul_one,
      mul_comm (μ z₀), ← Algebra.smul_def, (C_5_jet_coeff_basic (N + 1)).2.1, mul_comm (k5Alpha z₀ v)] at hcoeff
    exact hcoeff
  let h_ham : P9Pt → ℂ := sec5TrialTripleHamiltonian N U i j k
  have hh_deriv : ∀ v : P9Pt,
      -fderiv ℂ h_ham z₀ v =
        (fderiv ℂ (fun w => V w 0) z₀ v + z₀ 2 * fderiv ℂ (fun w => V w 1) z₀ v +
          z₀ 3 * fderiv ℂ (fun w => V w 4) z₀ v) + v 2 * V z₀ 1 + v 3 * V z₀ 4 := by
    intro v
    have h2 : HasFDerivAt (fun w : P9Pt => w 2) (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) z₀ :=
      (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).hasFDerivAt
    have h3 : HasFDerivAt (fun w : P9Pt => w 3) (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) z₀ :=
      (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).hasFDerivAt
    have hd0 := ((hV_diff 0).differentiableAt (hW_open.mem_nhds hz₀_W)).hasFDerivAt
    have hd1 := ((hV_diff 1).differentiableAt (hW_open.mem_nhds hz₀_W)).hasFDerivAt
    have hd4 := ((hV_diff 4).differentiableAt (hW_open.mem_nhds hz₀_W)).hasFDerivAt
    have hsum := ((hd0.add (h2.mul hd1)).add (h3.mul hd4)).neg
    have hval := congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) hsum.fderiv
    change fderiv ℂ h_ham z₀ v =
      -((fderiv ℂ (fun w => V w 0) z₀ v + (z₀ 2 • fderiv ℂ (fun w => V w 1) z₀ v + V z₀ 1 • v 2)) +
        (z₀ 3 • fderiv ℂ (fun w => V w 4) z₀ v + V z₀ 4 • v 3)) at hval
    simp only [smul_eq_mul] at hval
    linear_combination -hval
  let c : ℂ := jetCoeff (N + 1) (μ z₀) (N + 1)
  have hbasis : ∀ v : P9Pt,
      -fderiv ℂ h_ham z₀ v = c * k5Alpha z₀ v - V z₀ 2 * v 1 - V z₀ 3 * v 4 +
        v 2 * V z₀ 1 + v 3 * V z₀ 4 := fun v => by
    have h1 := hh_deriv v
    have h2 := htop_law v
    linear_combination h1 + h2
  have he0 : -p9D 0 h_ham z₀ = c := by
    simpa [p9D, k5Alpha, Pi.single_apply] using hbasis (Pi.single 0 1)
  have he1 : -p9D 1 h_ham z₀ = c * z₀ 2 - V z₀ 2 := by
    simpa [p9D, k5Alpha, Pi.single_apply] using hbasis (Pi.single 1 1)
  have he2 : -p9D 2 h_ham z₀ = V z₀ 1 := by
    simpa [p9D, k5Alpha, Pi.single_apply] using hbasis (Pi.single 2 1)
  have he3 : -p9D 3 h_ham z₀ = V z₀ 4 := by
    simpa [p9D, k5Alpha, Pi.single_apply] using hbasis (Pi.single 3 1)
  have he4 : -p9D 4 h_ham z₀ = c * z₀ 3 - V z₀ 3 := by
    simpa [p9D, k5Alpha, Pi.single_apply] using hbasis (Pi.single 4 1)
  have hVz₀ : V z₀ = sec5TrialTripleDisplacement N U i j k x := by
    dsimp only [V, z₀]
    rw [(C_5_flat_charts_cocycle.2.1 i k x hx_ik.2.1).2]
  rw [← hVz₀]
  funext q
  change V z₀ q = -p81ContactVector h_ham z₀ q
  fin_cases q
  · change V z₀ 0 = -(h_ham z₀ - z₀ 2 * p9D 2 h_ham z₀ - z₀ 3 * p9D 3 h_ham z₀)
    have hdef : h_ham z₀ = -(V z₀ 0 + z₀ 2 * V z₀ 1 + z₀ 3 * V z₀ 4) := rfl
    linear_combination hdef + z₀ 2 * he2 + z₀ 3 * he3
  · change V z₀ 1 = -p9D 2 h_ham z₀
    exact he2.symm
  · change V z₀ 2 = -(z₀ 2 * p9D 0 h_ham z₀ - p9D 1 h_ham z₀)
    linear_combination he1 - z₀ 2 * he0
  · change V z₀ 3 = -(z₀ 3 * p9D 0 h_ham z₀ - p9D 4 h_ham z₀)
    linear_combination he4 - z₀ 3 * he0
  · change V z₀ 4 = -p9D 3 h_ham z₀
    exact he3.symm

@[expose] public section

theorem S_5_ft13_zero_lift_contact_v1_v1
    (h_1 : T_5_flat_charts_cocycle)
    (h_2 : T_5_flat_charts_contact)
    (h_3 : T_5_ideal_calculus)
    (h_4 : T_5_jet_coeff_basic)
    (h_5 : T_6_amp_coeff_spatial_deriv)
    (h_6 : T_6_jet_coeff_trunc_formula)
    (h_7 : T_6_jet_multivariate_comp_vec)
    (h_8 : T_6_jet_trunc_lift)
    (h_9 : T_6_jet_trunc_residue)
    (h_10 : T_6_jet_trunc_ring_hom)
    (h_11 : T_holo_osgood)
    (h_12 : T_5_ft13_repair_gluing_v1)
    (h_13 : T_5_ft13_zero_lift_base_v1) :
    T_5_ft13_zero_lift_contact_v1 := by
  have : FT13ZeroLiftContactHyp T_5_flat_charts_cocycle := ⟨h_1⟩
  have : FT13ZeroLiftContactHyp T_5_flat_charts_contact := ⟨h_2⟩
  have : FT13ZeroLiftContactHyp T_5_ideal_calculus := ⟨h_3⟩
  have : FT13ZeroLiftContactHyp T_5_jet_coeff_basic := ⟨h_4⟩
  have : FT13ZeroLiftContactHyp T_6_amp_coeff_spatial_deriv := ⟨h_5⟩
  have : FT13ZeroLiftContactHyp T_6_jet_coeff_trunc_formula := ⟨h_6⟩
  have : FT13ZeroLiftContactHyp T_6_jet_multivariate_comp_vec := ⟨h_7⟩
  have : FT13ZeroLiftContactHyp T_6_jet_trunc_lift := ⟨h_8⟩
  have : FT13ZeroLiftContactHyp T_6_jet_trunc_residue := ⟨h_9⟩
  have : FT13ZeroLiftContactHyp T_6_jet_trunc_ring_hom := ⟨h_10⟩
  have : FT13ZeroLiftContactHyp T_holo_osgood := ⟨h_11⟩
  have : FT13ZeroLiftContactHyp T_5_ft13_repair_gluing_v1 := ⟨h_12⟩
  have : FT13ZeroLiftContactHyp T_5_ft13_zero_lift_base_v1 := ⟨h_13⟩
  exact fun {N P} => ft13_zeroLift_contactTriple (N := N) (P := P)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
