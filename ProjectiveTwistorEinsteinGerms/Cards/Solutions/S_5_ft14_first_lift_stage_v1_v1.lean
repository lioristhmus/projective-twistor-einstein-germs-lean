module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_first_lift_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_realize
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_cech_differential_vectors
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_exp_transfer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_support
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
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

open Amplitude Metric Filter Set
open scoped Topology BigOperators

private class FT14FirstLiftHyp (P : Prop) : Prop where
  out : P

private abbrev C_3_1_cech_domain_geometry [FT14FirstLiftHyp T_3_1_cech_domain_geometry] : T_3_1_cech_domain_geometry := FT14FirstLiftHyp.out (P := T_3_1_cech_domain_geometry)
private abbrev C_3_1_cech_normal_realize [FT14FirstLiftHyp T_3_1_cech_normal_realize] : T_3_1_cech_normal_realize := FT14FirstLiftHyp.out (P := T_3_1_cech_normal_realize)
private abbrev C_3_1_residue_contour_rep_independent [FT14FirstLiftHyp T_3_1_residue_contour_rep_independent] : T_3_1_residue_contour_rep_independent := FT14FirstLiftHyp.out (P := T_3_1_residue_contour_rep_independent)
private abbrev C_3_1_residue_correspondence [FT14FirstLiftHyp T_3_1_residue_correspondence] : T_3_1_residue_correspondence := FT14FirstLiftHyp.out (P := T_3_1_residue_correspondence)
private abbrev C_3_1_residue_encoder_supported [FT14FirstLiftHyp T_3_1_residue_encoder_supported] : T_3_1_residue_encoder_supported := FT14FirstLiftHyp.out (P := T_3_1_residue_encoder_supported)
private abbrev C_3_1_residue_factorial_iff_exp [FT14FirstLiftHyp T_3_1_residue_factorial_iff_exp] : T_3_1_residue_factorial_iff_exp := FT14FirstLiftHyp.out (P := T_3_1_residue_factorial_iff_exp)
private abbrev C_5_1_contact_cech_differential_vectors [FT14FirstLiftHyp T_5_1_contact_cech_differential_vectors] : T_5_1_contact_cech_differential_vectors := FT14FirstLiftHyp.out (P := T_5_1_contact_cech_differential_vectors)
private abbrev C_5_derived_dual_exp_transfer [FT14FirstLiftHyp T_5_derived_dual_exp_transfer] : T_5_derived_dual_exp_transfer := FT14FirstLiftHyp.out (P := T_5_derived_dual_exp_transfer)
private abbrev C_5_derived_dual_support [FT14FirstLiftHyp T_5_derived_dual_support] : T_5_derived_dual_support := FT14FirstLiftHyp.out (P := T_5_derived_dual_support)
private abbrev C_5_flat_charts_cocycle [FT14FirstLiftHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT14FirstLiftHyp.out (P := T_5_flat_charts_cocycle)
private abbrev C_5_flat_charts_contact [FT14FirstLiftHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT14FirstLiftHyp.out (P := T_5_flat_charts_contact)
private abbrev C_5_ideal_calculus [FT14FirstLiftHyp T_5_ideal_calculus] : T_5_ideal_calculus := FT14FirstLiftHyp.out (P := T_5_ideal_calculus)
private abbrev C_5_ideal_pullback [FT14FirstLiftHyp T_5_ideal_pullback] : T_5_ideal_pullback := FT14FirstLiftHyp.out (P := T_5_ideal_pullback)
private abbrev C_5_jet_coeff_basic [FT14FirstLiftHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT14FirstLiftHyp.out (P := T_5_jet_coeff_basic)
private abbrev C_6_jet_coeff_trunc_formula [FT14FirstLiftHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := FT14FirstLiftHyp.out (P := T_6_jet_coeff_trunc_formula)
private abbrev C_holo_osgood [FT14FirstLiftHyp T_holo_osgood] : T_holo_osgood := FT14FirstLiftHyp.out (P := T_holo_osgood)
private theorem sec5TubeOverlap_open [FT14FirstLiftHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  fun _ => (FT14FirstLiftHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem ft13_tube_of_finiteContactStage [FT14FirstLiftHyp T_5_ft13_zero_lift_base_v1] :
    ∀ {N : ℕ} {C : GenerationStage N}, IsFiniteContactStage C →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j) :=
  (FT14FirstLiftHyp.out (P := T_5_ft13_zero_lift_base_v1)).1
private theorem ft13_generationPointFromLog_body [FT14FirstLiftHyp T_5_ft13_zero_lift_base_v1] :
    ∀ (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt),
    stagePointJetBody M (generationPointFromLog M h i j z) = k5Transition i j z :=
  (FT14FirstLiftHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.1
private theorem ft13_generationPointFromLog_hol [FT14FirstLiftHyp T_5_ft13_zero_lift_base_v1] :
    ∀ {i j : K5Chart} (M : ℕ) (h : ℕ → P9Pt → ℂ) {U V : Set P9Pt},
    IsOpen V → U ⊆ k5Overlap i j → MapsTo (k5Transition i j) U V →
    (∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) → ∀ (q : Fin 5),
    JetHolomorphicOn M (fun z => generationPointFromLog M h i j z q) U :=
  (FT14FirstLiftHyp.out (P := T_5_ft13_zero_lift_base_v1)).2.2.2.2.1

private def flNormalDivisionArray (right : Bool) (c : ℕ → ℕ → ℕ → ℂ) (n a j : ℕ) : ℂ :=
  if right then (if a = n then c (n + 1) (n + 1) j else 0)
  else (if a ≤ n then c (n + 1) a j else 0)

private theorem flNormalDivisionBound {m : ℤ} {c : ℕ → ℕ → ℕ → ℂ} (hc : CechNormalArray m c)
    (right : Bool) : CechNormalArray (m - 1) (flNormalDivisionArray right c) := by
  obtain ⟨sup, A, B, hA, hB, bound⟩ := hc
  constructor
  · intro n a j bad
    cases right
    · simp only [flNormalDivisionArray, Bool.false_eq_true, ite_false]
      split
      next h =>
        apply sup
        intro h'
        apply bad
        exact ⟨h, by have hangle := h'.2; push_cast at hangle; omega⟩
      next => rfl
    · simp only [flNormalDivisionArray, ite_true]
      split
      next h =>
        apply sup
        intro h'
        apply bad
        exact ⟨by omega, by have hangle := h'.2; push_cast at hangle; omega⟩
      next => rfl
  · refine ⟨A * B, B, mul_nonneg hA hB.le, hB, ?_⟩
    intro n a j
    have step (v : ℕ) : ‖c (n + 1) v j‖ ≤ A * B * B ^ n := by
      calc
        _ ≤ A * B ^ (n + 1) := bound _ _ _
        _ = _ := by rw [pow_succ]; ring
    cases right <;> simp only [flNormalDivisionArray, Bool.false_eq_true, ite_false, ite_true]
    all_goals split
    all_goals first | exact step _ | simpa using mul_nonneg (mul_nonneg hA hB.le) (pow_nonneg hB.le n)

private theorem flNormalDivisionTerm (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (n : ℕ) (p : CechPt) :
    cechNormalTerm m c (n + 1) p =
      p.1 0 * cechNormalTerm (m - 1) (flNormalDivisionArray false c) n p +
      p.1 1 * cechNormalTerm (m - 1) (flNormalDivisionArray true c) n p := by
  have cnt : cechJCount m (n + 1) = cechJCount (m - 1) n := by
    unfold cechJCount
    congr 1
    push_cast
    ring
  unfold cechNormalTerm
  rw [cnt, Finset.sum_range_succ _ (n + 1)]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have h := Finset.mem_range.mp ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have de : n + 1 - a = n - a + 1 := by omega
    simp [flNormalDivisionArray, show a ≤ n by omega, cechNormalMonomial, cechFiberMonomial, de, pow_succ]
    ring
  · conv_rhs => enter [2]; rw [Finset.sum_eq_single n (fun b _ hn => by simp [flNormalDivisionArray, hn]) (by simp)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [flNormalDivisionArray, cechNormalMonomial, cechFiberMonomial, pow_succ]
    ring

private theorem flNormalDivisionSeries {m : ℤ} (hm : -1 ≤ m) (c : ℕ → ℕ → ℕ → ℂ) (p : CechPt)
    (s : ∀ b : Bool, Summable (fun n => cechNormalTerm (m - 1) (flNormalDivisionArray b c) n p)) :
    cechNormalSeries m c p =
      p.1 0 * cechNormalSeries (m - 1) (flNormalDivisionArray false c) p +
      p.1 1 * cechNormalSeries (m - 1) (flNormalDivisionArray true c) p := by
  have zero : cechNormalTerm m c 0 p = 0 := by
    have h : cechJCount m 0 = 0 := by unfold cechJCount; omega
    simp [cechNormalTerm, h]
  have tail := ((s false).hasSum.mul_left (p.1 0)).add ((s true).hasSum.mul_left (p.1 1))
  simp only [← flNormalDivisionTerm] at tail
  unfold cechNormalSeries
  apply HasSum.tsum_eq
  apply (hasSum_nat_add_iff' 1).1
  simpa [cechNormalSeries, zero] using tail

private def flNormalBaseCoords (w : P9Base) : CechPt := (![w 0, w 1], w 2)

private theorem flNormalBaseCoords_analytic (w : P9Base) : AnalyticAt ℂ flNormalBaseCoords w := by
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i <;> exact (ContinuousLinearMap.proj _ : P9Base →L[ℂ] ℂ).analyticAt w
  · exact (ContinuousLinearMap.proj 2 : P9Base →L[ℂ] ℂ).analyticAt w

private theorem flNormalSeriesBaseIdeal [FT14FirstLiftHyp T_3_1_cech_domain_geometry] [FT14FirstLiftHyp T_3_1_cech_normal_realize] [FT14FirstLiftHyp T_holo_osgood] (d : ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) (hc : CechNormalArray ((d : ℤ) - 2) c) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 1 < ρ ∧
      (∀ p ∈ cechOverlapDomain δ ρ, Summable (fun n => cechNormalTerm ((d : ℤ) - 2) c n p)) ∧
      ∀ U ⊆ flNormalBaseCoords ⁻¹' cechOverlapDomain δ ρ,
        (fun w => cechNormalSeries ((d : ℤ) - 2) c (flNormalBaseCoords w)) ∈
          k5GenIdeal {0, 1} U d := by
  induction d generalizing c with
  | zero =>
    obtain ⟨δ, ρ, rep, converges⟩ := C_3_1_cech_normal_realize _ c hc
    refine ⟨δ, ρ, rep.1, rep.2.1, fun p hp => (converges p hp).summable, ?_⟩
    intro U sub w hw
    exact (C_holo_osgood _ _ _ (C_3_1_cech_domain_geometry δ ρ).2.1 rep.2.2 _ (sub hw)).comp
      (flNormalBaseCoords_analytic w)
  | succ n ih =>
    let m : ℤ := ((n + 1 : ℕ) : ℤ) - 2
    have weight : m - 1 = (n : ℤ) - 2 := by dsimp [m]; omega
    have arrays (b : Bool) : CechNormalArray ((n : ℤ) - 2) (flNormalDivisionArray b c) :=
      weight ▸ flNormalDivisionBound hc b
    obtain ⟨δ, ρ, rep, converges⟩ := C_3_1_cech_normal_realize m c hc
    obtain ⟨a, s, ha, hs, sa, ga⟩ := ih _ (arrays false)
    obtain ⟨b, t, hb, ht, sb, gb⟩ := ih _ (arrays true)
    let e := min δ (min a b)
    let R := min ρ (min s t)
    have left : cechOverlapDomain e R ⊆ cechOverlapDomain a s :=
      ((C_3_1_cech_domain_geometry a s).2.2.2.1 e R ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))).2
    have right : cechOverlapDomain e R ⊆ cechOverlapDomain b t :=
      ((C_3_1_cech_domain_geometry b t).2.2.2.1 e R ((min_le_right _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))).2
    have parent := ((C_3_1_cech_domain_geometry δ ρ).2.2.2.1 e R (min_le_left _ _) (min_le_left _ _)).2
    refine ⟨e, R, lt_min rep.1 (lt_min ha hb), lt_min rep.2.1 (lt_min hs ht),
      fun p hp => (converges p (parent hp)).summable, ?_⟩
    intro U sub
    let g (j : Fin 3) (w : P9Base) := cechNormalSeries ((n : ℤ) - 2)
      (flNormalDivisionArray (if j = 0 then false else true) c) (flNormalBaseCoords w)
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa [g] using ga U (fun _ h => left (sub h))
      · simpa [g] using gb U (fun _ h => right (sub h))
    · intro w hw
      have sums (v : Bool) :
          Summable (fun k => cechNormalTerm (m - 1) (flNormalDivisionArray v c) k (flNormalBaseCoords w)) := by
        rw [weight]
        cases v
        · exact sa _ (left (sub hw))
        · exact sb _ (right (sub hw))
      have eq := flNormalDivisionSeries (m := m) (by dsimp [m]; omega) c (flNormalBaseCoords w) sums
      rw [weight] at eq
      simpa [g, flNormalBaseCoords, m] using eq

private theorem flEncoderMatch (m : ℤ) (F : CechPt → ℂ) (c : ℕ → ℕ → ℕ → ℂ)
    {δ ρ d r : ℝ} (hd : 0 < d) (hr : 1 < r) (dd : d ≤ δ) (rr : r ≤ ρ)
    (g h : CechPt → ℂ) (dg : DifferentiableOn ℂ g (cechChartDomain d r))
    (dh : DifferentiableOn ℂ h (cechChartDomain d r))
    (hs : ∀ z ∈ cechOverlapDomain d r, HasSum (fun n => cechNormalTerm m c n z) (F z - cechDiff m g h z)) :
    CechCohomologous m δ ρ F d r (cechNormalSeries m c) := by
  refine ⟨d, r, hd, hr, dd, le_rfl, rr, le_rfl, g, h, dg, dh, ?_⟩
  intro z hz
  have eq : cechNormalSeries m c z = F z - cechDiff m g h z := (hs z hz).tsum_eq
  change F z - cechNormalSeries m c z = cechDiff m g h z
  rw [eq]; abel

private theorem flOriginalQuarticBases [FT14FirstLiftHyp T_3_1_cech_domain_geometry] [FT14FirstLiftHyp T_3_1_cech_normal_realize] [FT14FirstLiftHyp T_3_1_residue_contour_rep_independent] [FT14FirstLiftHyp T_3_1_residue_correspondence] [FT14FirstLiftHyp T_3_1_residue_encoder_supported] [FT14FirstLiftHyp T_3_1_residue_factorial_iff_exp] [FT14FirstLiftHyp T_5_derived_dual_exp_transfer] [FT14FirstLiftHyp T_5_derived_dual_support] [FT14FirstLiftHyp T_holo_osgood] (a : OriginalInputRep) (ha : IsOriginalInput a) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 1 < ρ ∧
      let Z := flNormalBaseCoords ⁻¹' cechOverlapDomain δ ρ
      IsOpen Z ∧
      (fun w => residueEncoderPlus (generationPlus a) (flNormalBaseCoords w)) ∈ k5BaseIdeal Z 4 ∧
      (fun w => derivedDualClass (residueMinusArray (generationMinus a)) (flNormalBaseCoords w)) ∈
        k5BaseIdeal Z 4 := by
  obtain ⟨U, hU, d, r, hd, hr, dd, rr, g, h, dg, dh, hs⟩ :=
    C_3_1_residue_correspondence.1.1 _ _ _ ha.1
  obtain ⟨V, hV, e, s, he, hh, ed, sr, g', h', dg', dh', ht⟩ :=
    C_3_1_residue_correspondence.2.1 _ _ _ ha.2
  have plus := flEncoderMatch 2 _ _ hd hr dd rr g h dg dh hs
  have minus := flEncoderMatch (-6) _ _ he hh ed sr g' h' dg' dh' ht
  obtain ⟨_, _, _, recU⟩ := C_3_1_residue_contour_rep_independent.1.2 U hU _ _ _ d r ha.1 plus
  obtain ⟨_, _, _, recV⟩ := C_3_1_residue_contour_rep_independent.2.2 V hV _ _ _ e s ha.2 minus
  have p : generationPlus a = U := funext recU
  have n : generationMinus a = V := funext recV
  have pos : CechNormalArray 2 (residuePlusArray U) :=
    ⟨C_3_1_residue_encoder_supported.1 U, (C_3_1_residue_factorial_iff_exp.1 U).mp hU⟩
  obtain ⟨A, B, hA, hB, bound⟩ := (C_3_1_residue_factorial_iff_exp.2 V).mp hV
  have hs' := C_3_1_residue_encoder_supported.2 V
  have neg : CechNormalArray 2 (derivedDualArray (residueMinusArray V)) :=
    ⟨C_5_derived_dual_support.1 _ hs', A, 2 * max B 1, hA, by positivity,
      C_5_derived_dual_exp_transfer.1 _ A B hB hs' bound⟩
  obtain ⟨s, rp, hsp, hrp, _, factorP⟩ := flNormalSeriesBaseIdeal 4 _ pos
  obtain ⟨t, rn, htn, hrn, _, factorN⟩ := flNormalSeriesBaseIdeal 4 _ neg
  let δ := min s t
  let ρ := min rp rn
  let Z := flNormalBaseCoords ⁻¹' cechOverlapDomain δ ρ
  have op : IsOpen Z := (C_3_1_cech_domain_geometry δ ρ).2.1.preimage
    (continuous_iff_continuousAt.mpr fun w => (flNormalBaseCoords_analytic w).continuousAt)
  have insideP := ((C_3_1_cech_domain_geometry s rp).2.2.2.1 δ ρ (min_le_left _ _) (min_le_left _ _)).2
  have insideN := ((C_3_1_cech_domain_geometry t rn).2.2.2.1 δ ρ (min_le_right _ _) (min_le_right _ _)).2
  refine ⟨δ, ρ, lt_min hsp htn, lt_min hrp hrn, op, ?_, ?_⟩
  · rw [p]
    exact fun w hw => ⟨Z, op, hw, Set.Subset.rfl, factorP Z (fun _ h => insideP h)⟩
  · rw [n]
    exact fun w hw => ⟨Z, op, hw, Set.Subset.rfl, factorN Z (fun _ h => insideN h)⟩

private def flSpinLinearRead (s : Bool) (z : ℂ) (L : ℂ × ℂ) : ℂ :=
  if s then z * L.1 + L.2 else L.1 + z * L.2

private def flSpinNorthAngle (s : Bool) (z : ℂ) : ℂ := if s then z⁻¹ else z

private def flSpinNorthWeight (s : Bool) (z : ℂ) : ℂ := if s then z else (1 : ℂ)

private def flSpinChartIndex (s : Bool) : ℂ := if s then 1 else 0

private def flAmbientSpinFoot (neg : Bool) (σ : P1P1Chart) (z : P9Pt) : P9Base :=
  if neg then
    let e := -z 0 - z 2 * z 1 - z 4 * z 3
    let u := if σ.2 then z 3 else e
    let v := if σ.2 then e else z 3
    ![if σ.1 then u / z 2 else u, if σ.1 then v / z 2 else v, flSpinNorthAngle σ.1 (z 2)]
  else
    let u := if σ.1 then z 1 else z 0
    let v := if σ.1 then z 0 else z 1
    ![if σ.2 then u / z 4 else u, if σ.2 then v / z 4 else v, flSpinNorthAngle σ.2 (z 4)]

private def flOriginalSpinPair (a : OriginalInputRep) (neg : Bool) (z : P9Base) : ℂ × ℂ :=
  if neg then
    let G := fun w : P9Base => derivedDualClass (residueMinusArray (generationMinus a)) (![w 0, w 1], w 2)
    (-p9BaseD 1 G z, p9BaseD 0 G z)
  else
    let F := fun w : P9Base => residueEncoderPlus (generationPlus a) (![w 0, w 1], w 2)
    (p9BaseD 1 F z, -p9BaseD 0 F z)

private def flAmbientCochain (a : OriginalInputRep) (σ τ : P1P1Chart) (z : P9Pt) : ℂ :=
  (flSpinChartIndex τ.2 - flSpinChartIndex σ.2) * flSpinNorthWeight σ.2 (z 4) *
    flSpinLinearRead σ.1 (z 2) (flOriginalSpinPair a false (flAmbientSpinFoot false σ z)) +
  (flSpinChartIndex τ.1 - flSpinChartIndex σ.1) * flSpinNorthWeight σ.1 (z 2) *
    flSpinLinearRead σ.2 (z 4) (flOriginalSpinPair a true (flAmbientSpinFoot true σ z))

private def flLogH (a : OriginalInputRep) (i j : K5Chart) (z : P9Pt) : ℂ :=
  flAmbientCochain a j.swap i.swap z

private def flSpinFootRegular (neg : Bool) (i : P1P1Chart) (U : Set P9Pt) : Prop :=
  ∀ z ∈ U, (if neg then i.1 else i.2) = true → (if neg then z 2 else z 4) ≠ 0

private theorem flAmbientFootIdeal [FT14FirstLiftHyp T_5_ideal_calculus] [FT14FirstLiftHyp T_5_ideal_pullback] (neg : Bool) (i : P1P1Chart) (U : Set P9Pt) (V : Set P9Base)
    (op : IsOpen U) (ov : IsOpen V) (nz : flSpinFootRegular neg i U)
    (into : MapsTo (flAmbientSpinFoot neg i) U V)
    (n : ℕ) (f : P9Base → ℂ) (hf : f ∈ k5BaseIdeal V n) :
    (fun z => f (flAmbientSpinFoot neg i z)) ∈ k5Ideal U n := by
  obtain ⟨zero, _, combine, product, gen, _, _, _, _, congr, _, _⟩ :=
    C_5_ideal_calculus 5 k5NormalIdx U op
  let X := fun (k : Fin 5) (z : P9Pt) => z k
  have ax (k : Fin 5) : AnalyticOnNhd ℂ (X k) U :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticOnNhd U
  let E := fun z : P9Pt => -z 0 - z 2 * z 1 - z 4 * z 3
  have aE : AnalyticOnNhd ℂ E U :=
    ((ax 0).neg.fun_sub ((ax 2).mul (ax 1))).fun_sub ((ax 4).mul (ax 3))
  have x0 := gen 0 (by decide : (0 : Fin 5) ∈ k5NormalIdx)
  have x1 := gen 1 (by decide : (1 : Fin 5) ∈ k5NormalIdx)
  have x3 := gen 3 (by decide : (3 : Fin 5) ∈ k5NormalIdx)
  have e1 : E ∈ k5Ideal U 1 := by
    have a := product 0 1 _ _ ((zero _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) x0
    have b := product 0 1 _ _ ((zero _).2 (ax 2)) x1
    have c := product 0 1 _ _ ((zero _).2 (ax 4)) x3
    exact congr 1 _ E (combine 1 _ _ (combine 1 _ _ a b).2 c).2 fun z _ => by
      change -1 * z 0 - z 2 * z 1 - z 4 * z 3 = _
      simp [E]
  have divide (H : P9Pt → ℂ) (k : Fin 5) (ih : H ∈ k5Ideal U 1) (hk : ∀ z ∈ U, z k ≠ 0) :
      (fun z => H z / z k) ∈ k5Ideal U 1 := by
    have unit : AnalyticOnNhd ℂ (fun z : P9Pt => (z k)⁻¹) U := fun z hz => (ax k z hz).inv (hk z hz)
    exact congr 1 _ _ (product 0 1 _ _ ((zero _).2 unit) ih) fun z _ => by
      simp [div_eq_mul_inv, mul_comm]
  apply C_5_ideal_pullback 5 3 k5NormalIdx {0, 1} U V (flAmbientSpinFoot neg i) op ov into _ _ n f hf
  · intro z hz
    apply analyticAt_pi_iff.mpr
    intro k
    obtain ⟨i₁, i₂⟩ := i
    cases neg <;> cases i₁ <;> cases i₂ <;> fin_cases k <;>
      simp only [flAmbientSpinFoot, flSpinNorthAngle, Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact ax _ z hz | exact aE z hz | exact (ax _ z hz).inv (nz z hz rfl)
            | exact (ax _ z hz).div (ax _ z hz) (nz z hz rfl)
            | exact (aE z hz).div (ax _ z hz) (nz z hz rfl)
  · intro k hk
    have idx : k = 0 ∨ k = 1 := by simpa using hk
    obtain ⟨i₁, i₂⟩ := i
    rcases idx with rfl | rfl <;> cases neg <;> cases i₁ <;> cases i₂ <;>
      first | exact x0 | exact x1 | exact x3 | exact e1
            | exact divide _ _ x0 (fun z hz => nz z hz rfl)
            | exact divide _ _ x1 (fun z hz => nz z hz rfl)
            | exact divide _ _ x3 (fun z hz => nz z hz rfl)
            | exact divide _ _ e1 (fun z hz => nz z hz rfl)

private def flRawFoot (b : Bool) (i : P1P1Chart) (z : P9Pt) : CechPt :=
  let e := -z 0 - z 2 * z 1 - z 4 * z 3
  if b then (if i.2 then ![z 3, e] else ![e, z 3], z 2)
  else (if i.1 then ![z 1, z 0] else ![z 0, z 1], z 4)

private theorem flNorthFoot (b : Bool) (i : P1P1Chart) (z : P9Pt) :
    flNormalBaseCoords (flAmbientSpinFoot b i z) =
      (if (if b then i.1 else i.2) then cechSouthCoord (flRawFoot b i z) else flRawFoot b i z) := by
  obtain ⟨i₁, i₂⟩ := i
  cases b <;> cases i₁ <;> cases i₂ <;> apply Prod.ext
  all_goals first | rfl | (funext d; fin_cases d <;> rfl)

private theorem flInverseBound (b : Bool) (i j : P1P1Chart) (z : P9Pt) (r R : ℝ)
    (hz : z ∈ sec5TubeOverlap r R i.swap j.swap) (jump : if b then i.1 ≠ j.1 else i.2 ≠ j.2) :
    (flRawFoot b i z).2 ≠ 0 ∧ ‖(flRawFoot b i z).2‖ < R ∧ ‖(flRawFoot b i z).2⁻¹‖ < R := by
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  cases b <;> cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    first | exact False.elim (jump rfl)
          | exact ⟨hz.2.1.1 (by decide), hz.1.2.2.2.2, hz.2.2.2.2.2.2⟩
          | exact ⟨hz.2.1.2 (by decide), hz.1.2.2.2.1, hz.2.2.2.2.2.1⟩

private theorem flAmbientFootTubeBounds [FT14FirstLiftHyp T_3_1_cech_domain_geometry] {δ R : ℝ} (hd : 0 < δ) (hr : 1 < R) :
    ∃ s : ℝ, 0 < s ∧ ∀ (b : Bool) (i j : P1P1Chart), (if b then i.1 ≠ j.1 else i.2 ≠ j.2) →
      MapsTo (flNormalBaseCoords ∘ flAmbientSpinFoot b i)
        (sec5TubeOverlap s R i.swap j.swap) (cechOverlapDomain δ R) := by
  let B := δ / (1 + R)
  let s := B / (1 + 2 * R)
  have r := zero_lt_one.trans hr
  have bpos : 0 < B := div_pos hd (by linarith)
  have spos : 0 < s := div_pos bpos (by linarith)
  have first : B * (1 + R) = δ := div_mul_cancel₀ _ (by linarith)
  have second : s * (1 + 2 * R) = B := div_mul_cancel₀ _ (by linarith)
  have small : s < B := by nlinarith [mul_pos spos r]
  have Bδ : B < δ := by nlinarith [mul_pos bpos r]
  refine ⟨s, spos, ?_⟩
  intro b i j jump z hz
  let p := flRawFoot b i z
  have bounds := flInverseBound b i j z s R hz jump
  have dual : ‖-z 0 - z 2 * z 1 - z 4 * z 3‖ < B := by
    have q := norm_sub_le (-z 0 - z 2 * z 1) (z 4 * z 3)
    have a := norm_sub_le (-z 0) (z 2 * z 1)
    rw [norm_neg, norm_mul] at a
    rw [norm_mul] at q
    have m := mul_le_mul hz.1.2.2.2.1.le hz.1.2.1.le (norm_nonneg _) r.le
    have n := mul_le_mul hz.1.2.2.2.2.le hz.1.2.2.1.le (norm_nonneg _) r.le
    nlinarith [hz.1.1]
  have normal (l : Fin 2) : ‖p.1 l‖ < B := by
    obtain ⟨i₁, i₂⟩ := i
    cases b <;> cases i₁ <;> cases i₂ <;> fin_cases l <;>
      first | exact dual | exact hz.1.1.trans small | exact hz.1.2.1.trans small
            | exact hz.1.2.2.1.trans small
  have member : p ∈ cechOverlapDomain δ R := by
    refine ⟨⟨(pi_norm_lt_iff hd).2 (fun l => (normal l).trans Bδ), bounds.2.1⟩, bounds.1,
      ⟨(pi_norm_lt_iff hd).2 ?_, bounds.2.2⟩⟩
    intro l
    change ‖p.1 l / p.2‖ < δ
    rw [div_eq_mul_inv, norm_mul]
    have le := mul_le_mul (normal l).le bounds.2.2.le (norm_nonneg _) bpos.le
    nlinarith
  change flNormalBaseCoords (flAmbientSpinFoot b i z) ∈ _
  rw [flNorthFoot]
  by_cases hc : (if b then i.1 else i.2) = true
  · rw [ite_eq_left hc]
    exact ((C_3_1_cech_domain_geometry δ R).2.2.1 p member).1
  · rw [ite_eq_right hc]
    exact member

private theorem flZeroCubicGauge [FT14FirstLiftHyp T_5_ideal_calculus] {U : Set P9Pt} (op : IsOpen U) :
    (fun _ : P9Pt => (0 : ℂ)) ∈ k5CubicGauge U := by
  obtain ⟨c0, _, _, mul, gen, _, _, _, _, congr, _, _⟩ := C_5_ideal_calculus 5 k5NormalIdx U op
  have z0 := (c0 _).2 (analyticOnNhd_const (v := (0 : ℂ)))
  have x := gen 0 (by decide : (0 : Fin 5) ∈ k5NormalIdx)
  have a := mul 1 1 _ _ x x
  have b := mul 2 1 _ _ a x
  exact congr 3 _ _ (mul 0 3 _ _ z0 b) fun _ _ => by simp

private theorem flLinearReadCubic [FT14FirstLiftHyp T_5_ideal_calculus] {U : Set P9Pt} (op : IsOpen U)
    (s f : Bool) (d k : Fin 5) (a : ℂ) (L : P9Pt → ℂ × ℂ)
    (h₁ : (fun z => (L z).1) ∈ k5Ideal U 3) (h₂ : (fun z => (L z).2) ∈ k5Ideal U 3) :
    (fun z => a * flSpinNorthWeight f (z k) * flSpinLinearRead s (z d) (L z)) ∈ k5Ideal U 3 := by
  obtain ⟨zero, _, add, mul, _, _, _, _, _, _, _, _⟩ := C_5_ideal_calculus 5 k5NormalIdx U op
  have coord (j : Fin 5) : AnalyticOnNhd ℂ (fun z : P9Pt => z j) U :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticOnNhd U
  have weight : AnalyticOnNhd ℂ (fun z : P9Pt => a * flSpinNorthWeight f (z k)) U := by
    cases f
    · exact (analyticOnNhd_const (v := a * (1 : ℂ)) : AnalyticOnNhd ℂ (fun _ : P9Pt => a * 1) U)
    · exact (analyticOnNhd_const (v := a) : AnalyticOnNhd ℂ (fun _ : P9Pt => a) U).mul (coord k)
  have linear : (fun z => flSpinLinearRead s (z d) (L z)) ∈ k5Ideal U 3 := by
    cases s
    · exact (add 3 _ _ h₁ (mul 0 3 _ _ ((zero _).2 (coord d)) h₂)).1
    · exact (add 3 _ _ (mul 0 3 _ _ ((zero _).2 (coord d)) h₁) h₂).1
  exact mul 0 3 _ _ ((zero _).2 weight) linear

private theorem flAmbientCubicHamiltonians [FT14FirstLiftHyp T_5_ideal_calculus] [FT14FirstLiftHyp T_5_ideal_pullback] (a : OriginalInputRep) (V : Set P9Base) (ov : IsOpen V)
    (hp : (fun w => residueEncoderPlus (generationPlus a) (flNormalBaseCoords w)) ∈ k5BaseIdeal V 4)
    (hn : (fun w => derivedDualClass (residueMinusArray (generationMinus a)) (flNormalBaseCoords w)) ∈
      k5BaseIdeal V 4)
    (i j : P1P1Chart) (U : Set P9Pt) (op : IsOpen U)
    (site : ∀ b : Bool, (if b then i.1 ≠ j.1 else i.2 ≠ j.2) →
      flSpinFootRegular b i U ∧ MapsTo (flAmbientSpinFoot b i) U V) :
    flAmbientCochain a i j ∈ k5CubicGauge U := by
  obtain ⟨c0, _, add, mul, _, _, _, _, _, congr, _, _⟩ := C_5_ideal_calculus 5 k5NormalIdx U op
  obtain ⟨_, _, _, _, _, _, _, diff, _, _, _, _⟩ := C_5_ideal_calculus 3 {0, 1} V ov
  have negI (H : P9Pt → ℂ) (h : H ∈ k5Ideal U 3) : (fun z => -H z) ∈ k5Ideal U 3 :=
    congr 3 _ _ (mul 0 3 _ _ ((c0 _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) h)
      fun z _ => by change -1 * H z = -H z; ring
  have zeroI : (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal U 3 := flZeroCubicGauge op
  let p := fun z => flOriginalSpinPair a false (flAmbientSpinFoot false i z)
  let n := fun z => flOriginalSpinPair a true (flAmbientSpinFoot true i z)
  let pos := fun z : P9Pt => (flSpinChartIndex j.2 - flSpinChartIndex i.2) *
    flSpinNorthWeight i.2 (z 4) * flSpinLinearRead i.1 (z 2) (p z)
  let neg := fun z : P9Pt => (flSpinChartIndex j.1 - flSpinChartIndex i.1) *
    flSpinNorthWeight i.1 (z 2) * flSpinLinearRead i.2 (z 4) (n z)
  have hpos : pos ∈ k5Ideal U 3 := by
    by_cases same : i.2 = j.2
    · simpa only [pos, same, sub_self, zero_mul] using zeroI
    obtain ⟨ok, mapped⟩ := site false same
    exact flLinearReadCubic op i.1 i.2 2 4 _ p
      (flAmbientFootIdeal false i U V op ov ok mapped 3 _ (diff 3 _ 1 hp))
      (negI _ (flAmbientFootIdeal false i U V op ov ok mapped 3 _ (diff 3 _ 0 hp)))
  have hneg : neg ∈ k5Ideal U 3 := by
    by_cases same : i.1 = j.1
    · simpa only [neg, same, sub_self, zero_mul] using zeroI
    obtain ⟨ok, mapped⟩ := site true same
    exact flLinearReadCubic op i.2 i.1 4 2 _ n
      (negI _ (flAmbientFootIdeal true i U V op ov ok mapped 3 _ (diff 3 _ 1 hn)))
      (flAmbientFootIdeal true i U V op ov ok mapped 3 _ (diff 3 _ 0 hn))
  exact (add 3 pos neg hpos hneg).1

private theorem flCubicNativeEdges [FT14FirstLiftHyp T_3_1_cech_domain_geometry] [FT14FirstLiftHyp T_3_1_cech_normal_realize] [FT14FirstLiftHyp T_3_1_residue_contour_rep_independent] [FT14FirstLiftHyp T_3_1_residue_correspondence] [FT14FirstLiftHyp T_3_1_residue_encoder_supported] [FT14FirstLiftHyp T_3_1_residue_factorial_iff_exp] [FT14FirstLiftHyp T_5_derived_dual_exp_transfer] [FT14FirstLiftHyp T_5_derived_dual_support] [FT14FirstLiftHyp T_5_flat_charts_contact] [FT14FirstLiftHyp T_5_ideal_calculus] [FT14FirstLiftHyp T_5_ideal_pullback] [FT14FirstLiftHyp T_holo_osgood] [FT14FirstLiftHyp T_5_ft13_repair_gluing_v1] (a : OriginalInputRep) (ha : IsOriginalInput a) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ i j : K5Chart,
      flLogH a i j ∈ k5CubicGauge (sec5TubeOverlap δ R j i) := by
  obtain ⟨d, R, hd, hr, op, hp, hn⟩ := flOriginalQuarticBases a ha
  obtain ⟨δ, pos, sites⟩ := flAmbientFootTubeBounds hd hr
  refine ⟨δ, R, pos, hr, ?_⟩
  intro i j
  apply flAmbientCubicHamiltonians a _ op hp hn j.swap i.swap _
    (sec5TubeOverlap_open C_5_flat_charts_contact δ R j i)
  intro b jump
  refine ⟨?_, sites b j.swap i.swap jump⟩
  intro z h _
  cases b
  · exact h.2.1.1 jump
  · exact h.2.1.2 jump

private theorem flGenIdealMono {d : ℕ} (S : Finset (Fin d)) {U V : Set (Fin d → ℂ)}
    (hVU : V ⊆ U) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ),
      h ∈ k5GenIdeal S U n → h ∈ k5GenIdeal S V n
  | 0, _, hh => fun x hx => hh x (hVU hx)
  | n + 1, _, hh => by
    obtain ⟨f, hf, heq⟩ := hh
    exact ⟨f, fun i hi => flGenIdealMono S hVU n (f i) (hf i hi), heq.mono hVU⟩

private theorem flCubicGaugeMono {U V : Set P9Pt} (hV : IsOpen V) (hVU : V ⊆ U)
    {h : P9Pt → ℂ} (hh : h ∈ k5CubicGauge U) : h ∈ k5CubicGauge V := by
  intro x hx
  obtain ⟨W, hW, hxW, _, hhW⟩ := hh x (hVU hx)
  exact ⟨W ∩ V, hW.inter hV, ⟨hxW, hx⟩, Set.inter_subset_right,
    flGenIdealMono k5NormalIdx Set.inter_subset_left 3 h hhW⟩

private theorem fl_logH_diag (a : OriginalInputRep) (i : K5Chart) (z : P9Pt) :
    flLogH a i i z = 0 := by
  simp [flLogH, flAmbientCochain]

private theorem fl_logH_incoming_plus (a : OriginalInputRep) (z : P9Pt) :
    flLogH a (true, false) (false, false) z = generationInitialPlus a z := by
  simp [flLogH, flAmbientCochain, flAmbientSpinFoot, flSpinNorthAngle, flSpinNorthWeight,
    flSpinChartIndex, flSpinLinearRead, flOriginalSpinPair, generationInitialPlus,
    p9PosLift, p9PosChart, sub_eq_add_neg]

private theorem fl_logH_incoming_minus (a : OriginalInputRep) (z : P9Pt) :
    flLogH a (false, true) (false, false) z = generationInitialMinus a z := by
  simp [flLogH, flAmbientCochain, flAmbientSpinFoot, flSpinNorthAngle, flSpinNorthWeight,
    flSpinChartIndex, flSpinLinearRead, flOriginalSpinPair, generationInitialMinus,
    p9NegLift, p9NegChart, sub_eq_add_neg]

private theorem fl_ambientSpinFoot_flipKappa (neg : Bool) (c : K5Chart) (z : P9Pt) (hz2 : z 2 ≠ 0) :
    flAmbientSpinFoot neg (c.1, !c.2).swap (k5FlipKappa z) = flAmbientSpinFoot neg c.swap z := by
  obtain ⟨c₁, c₂⟩ := c
  cases neg <;> cases c₁ <;> cases c₂ <;> funext d <;> fin_cases d <;>
    simp [flAmbientSpinFoot, flSpinNorthAngle, k5FlipKappa]
  all_goals field_simp [hz2]
  all_goals ring

private theorem fl_ambientSpinFoot_flipPi (neg : Bool) (c : K5Chart) (z : P9Pt) (hz4 : z 4 ≠ 0) :
    flAmbientSpinFoot neg (!c.1, c.2).swap (k5FlipPi z) = flAmbientSpinFoot neg c.swap z := by
  obtain ⟨c₁, c₂⟩ := c
  cases neg <;> cases c₁ <;> cases c₂ <;> funext d <;> fin_cases d <;>
    simp [flAmbientSpinFoot, flSpinNorthAngle, k5FlipPi]
  all_goals field_simp [hz4]
  all_goals ring

private theorem fl_ambientSpinFoot_inv (neg : Bool) (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ k5Overlap i j) :
    flAmbientSpinFoot neg j.swap (k5Transition i j z) = flAmbientSpinFoot neg i.swap z := by
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  obtain ⟨h1, h2⟩ := hz
  unfold k5Transition
  dsimp only
  by_cases hc2 : i₂ = j₂
  · subst hc2
    by_cases hc1 : i₁ = j₁
    · subst hc1; simp
    · have hj1 : j₁ = !i₁ := by cases i₁ <;> cases j₁ <;> simp_all
      subst hj1
      simp only [ite_true, ite_false, Bool.eq_not_self]
      exact fl_ambientSpinFoot_flipPi neg (i₁, i₂) z (h1 (by cases i₁ <;> simp))
  · have hj2 : j₂ = !i₂ := by cases i₂ <;> cases j₂ <;> simp_all
    subst hj2
    have hz2 : z 2 ≠ 0 := h2 (by cases i₂ <;> simp)
    by_cases hc1 : i₁ = j₁
    · subst hc1
      simp only [ite_true, ite_false, Bool.eq_not_self]
      exact fl_ambientSpinFoot_flipKappa neg (i₁, i₂) z hz2
    · have hj1 : j₁ = !i₁ := by cases i₁ <;> cases j₁ <;> simp_all
      subst hj1
      have hz4 : (k5FlipKappa z) 4 ≠ 0 := h1 (by cases i₁ <;> simp)
      simp only [ite_false, Bool.eq_not_self]
      rw [fl_ambientSpinFoot_flipPi neg (i₁, !i₂) (k5FlipKappa z) hz4,
        fl_ambientSpinFoot_flipKappa neg (i₁, i₂) z hz2]

private theorem fl_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem fl_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem fl_weight_trans (s t : Bool) (u : ℂ) (hu : s ≠ t → u ≠ 0) :
    (if s = t then (1 : ℂ) else u⁻¹) * flSpinNorthWeight s u =
      flSpinNorthWeight t (if s = t then u else u⁻¹) := by
  cases s <;> cases t <;> simp_all [flSpinNorthWeight]

private theorem fl_read_trans (s t : Bool) (u : ℂ) (hu : s ≠ t → u ≠ 0) (L : ℂ × ℂ) :
    (if s = t then (1 : ℂ) else u⁻¹) * flSpinLinearRead s u L =
      flSpinLinearRead t (if s = t then u else u⁻¹) L := by
  cases s <;> cases t <;> simp_all [flSpinLinearRead]
  all_goals field_simp [*]

private theorem fl_logH_cocycle [FT14FirstLiftHyp T_5_flat_charts_cocycle] (a : OriginalInputRep) (i j k : K5Chart) (y : P9Pt)
    (hy : y ∈ k5Overlap k j) :
    flLogH a j k y + contactSectionPush j k (flLogH a i j) y - flLogH a i k y = 0 := by
  have hback := C_5_flat_charts_cocycle.2.1 k j y hy
  set x : P9Pt := k5Transition k j y
  have hx_jk : x ∈ k5Overlap j k := hback.1
  have hxy : k5Transition j k x = y := hback.2
  have hfootF : flAmbientSpinFoot false j.swap x = flAmbientSpinFoot false k.swap y := by
    rw [← hxy, fl_ambientSpinFoot_inv false j k x hx_jk]
  have hfootT : flAmbientSpinFoot true j.swap x = flAmbientSpinFoot true k.swap y := by
    rw [← hxy, fl_ambientSpinFoot_inv true j k x hx_jk]
  have hy4 : y 4 = if j.1 = k.1 then x 4 else (x 4)⁻¹ := by
    rw [← hxy, fl_k5Transition_4]
  have hy2 : y 2 = if j.2 = k.2 then x 2 else (x 2)⁻¹ := by
    rw [← hxy, fl_k5Transition_2]
  have hw1 := fl_weight_trans j.1 k.1 (x 4) hx_jk.1
  have hw2 := fl_weight_trans j.2 k.2 (x 2) hx_jk.2
  have hr2 := fl_read_trans j.2 k.2 (x 2) hx_jk.2
    (flOriginalSpinPair a false (flAmbientSpinFoot false k.swap y))
  have hr1 := fl_read_trans j.1 k.1 (x 4) hx_jk.1
    (flOriginalSpinPair a true (flAmbientSpinFoot true k.swap y))
  rw [← hy4] at hw1 hr1
  rw [← hy2] at hw2 hr2
  have hpush : contactSectionPush j k (flLogH a i j) y =
      (flSpinChartIndex i.1 - flSpinChartIndex j.1) * flSpinNorthWeight k.1 (y 4) *
        flSpinLinearRead k.2 (y 2) (flOriginalSpinPair a false (flAmbientSpinFoot false k.swap y)) +
      (flSpinChartIndex i.2 - flSpinChartIndex j.2) * flSpinNorthWeight k.2 (y 2) *
        flSpinLinearRead k.1 (y 4) (flOriginalSpinPair a true (flAmbientSpinFoot true k.swap y)) := by
    change k5Multiplier j k x * flLogH a i j x = _
    unfold k5Multiplier flLogH flAmbientCochain
    rw [hfootF, hfootT]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← hw1, ← hw2, ← hr1, ← hr2]
    ring
  rw [hpush]
  simp only [flLogH, flAmbientCochain, Prod.swap]
  ring

private theorem fl_firstPointLog [FT14FirstLiftHyp T_5_jet_coeff_basic] (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 5) :
    generationPointFromLog 1 h i j z q =
      algebraMap ℂ (JetAlgebra 1) (k5Transition i j z q) -
        algebraMap ℂ (JetAlgebra 1) (p81ContactVector (h 1) (k5Transition i j z) q) *
          parameter 1 := by
  have c0 : (fun w : P9Pt => jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (w q)) 0) =
      (fun w => w q) := funext fun w => by simpa only [ite_true] using (C_5_jet_coeff_basic 1).2.2.2.1 (w q) 0
  have hcomp : p9ContactField (h 1) (fun w => w q) (k5Transition i j z) =
      p81ContactVector (h 1) (k5Transition i j z) q := by
    have read (m : Fin 5) : p9D m (fun w => w q) (k5Transition i j z) =
        (Pi.single m (1 : ℂ) : P9Pt) q :=
      congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single m 1))
        ((hasFDerivAt_apply (𝕜 := ℂ) q (k5Transition i j z)).fderiv)
    simp only [p9ContactField, read]
    fin_cases q <;> simp [p81ContactVector]
  have nil : parameter 1 ^ 2 = 0 := parameter_pow_succ 1
  simp only [generationPointFromLog, generationLogAction, Finset.sum_range_succ,
    Finset.sum_range_zero, Function.iterate_zero, Function.iterate_one, id_eq, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add, add_zero, one_mul,
    map_one, map_neg, neg_one_mul, nil, mul_zero, c0, hcomp]
  ring

private theorem fl_jetCoeff_firstPoint [FT14FirstLiftHyp T_5_jet_coeff_basic] (a b : ℂ) (m : ℕ) :
    jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) m =
      if m = 0 then a else if m = 1 then -b else 0 := by
  have hsub : algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1 =
      algebraMap ℂ (JetAlgebra 1) a + (-b) • parameter 1 := by
    rw [sub_eq_add_neg, ← Algebra.smul_def, neg_smul]
  rw [hsub, (C_5_jet_coeff_basic 1).1, (C_5_jet_coeff_basic 1).2.1,
    (C_5_jet_coeff_basic 1).2.2.2.1 a m]
  have hp : jetCoeff 1 (parameter 1) m = if m = 1 then 1 else 0 := by
    have h1 := (C_5_jet_coeff_basic 1).2.2.2.2.1 1 m (le_refl 1)
    simpa only [pow_one] using h1
  rw [hp]
  split_ifs <;> (try omega) <;> ring

private theorem fl_jetLift_firstPoint [FT14FirstLiftHyp T_5_jet_coeff_basic] (a b ε : ℂ) :
    jetLift 1 (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) ε =
      a - ε * b := by
  have heval : jetLift 1
      (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) ε =
      ∑ l ∈ Finset.range 2,
        jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) l *
          ε ^ l := by
    refine Polynomial.eval_eq_sum_range' (n := 2) (Nat.lt_add_one_iff.mpr ?_) ε
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun k hk => (C_5_jet_coeff_basic 1).2.2.1 _ k hk
  rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    fl_jetCoeff_firstPoint, fl_jetCoeff_firstPoint]
  simp
  ring

private theorem fl_p9D_analyticAt {h : P9Pt → ℂ} {y : P9Pt} (hh : AnalyticAt ℂ h y) (m : Fin 5) :
    AnalyticAt ℂ (p9D m h) y :=
  let ev : (P9Pt →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ))
  (ev.analyticAt (fderiv ℂ h y)).comp (f := fderiv ℂ h) hh.fderiv

private theorem fl_p81ContactVector_analyticAt {h : P9Pt → ℂ} {y : P9Pt} (hh : AnalyticAt ℂ h y)
    (d : Fin 5) : AnalyticAt ℂ (fun w => p81ContactVector h w d) y := by
  have hc : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) y :=
    fun m => (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt y
  have hd : ∀ m : Fin 5, AnalyticAt ℂ (p9D m h) y := fun m => fl_p9D_analyticAt hh m
  fin_cases d
  · exact (hh.sub ((hc 2).mul (hd 2))).sub ((hc 3).mul (hd 3))
  · exact hd 2
  · exact ((hc 2).mul (hd 0)).sub (hd 1)
  · exact ((hc 3).mul (hd 0)).sub (hd 4)
  · exact hd 3

private theorem fl_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have hne : ∀ (P : Prop) (d : Fin 5), IsOpen {x : P9Pt | P → x d ≠ 0} := fun P d => by
    by_cases h : P
    · simpa [h] using isOpen_ne.preimage (continuous_apply d)
    · simp [h]
  exact (hne (i.1 ≠ j.1) 4).inter (hne (i.2 ≠ j.2) 2)

private theorem fl_point_comp [FT14FirstLiftHyp T_5_1_contact_cech_differential_vectors] [FT14FirstLiftHyp T_5_flat_charts_cocycle] [FT14FirstLiftHyp T_5_flat_charts_contact] [FT14FirstLiftHyp T_5_jet_coeff_basic] [FT14FirstLiftHyp T_6_jet_coeff_trunc_formula] (a : OriginalInputRep)
    (H : K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hH1 : ∀ i j, H i j 1 = flLogH a i j)
    {i j k : K5Chart} {z : P9Pt}
    (hz_ij : z ∈ k5Overlap i j) (hx_jk : k5Transition i j z ∈ k5Overlap j k)
    (hAn_ij : AnalyticAt ℂ (flLogH a i j) (k5Transition i j z))
    (hAn_jk : AnalyticAt ℂ (flLogH a j k) (k5Transition i k z))
    (hAn_ik : AnalyticAt ℂ (flLogH a i k) (k5Transition i k z)) (d : Fin 5) :
    generationPointComp 1
      (fun w q => generationPointFromLog 1 (H j k) j k w q)
      (fun w q => generationPointFromLog 1 (H i j) i j w q) z d =
      generationPointFromLog 1 (H i k) i k z d := by
  set x : P9Pt := k5Transition i j z
  have hcoc := C_5_flat_charts_cocycle.2.2.1 i j k z hz_ij hx_jk
  set y : P9Pt := k5Transition i k z
  have hxy : k5Transition j k x = y := hcoc.2.1
  have hy_kj : y ∈ k5Overlap k j := by
    rw [← hxy]; exact (C_5_flat_charts_cocycle.2.1 j k x hx_jk).1
  have hAn_jk' : AnalyticAt ℂ (flLogH a j k) (k5Transition j k x) := by rwa [hxy]
  have hAn_ik' : AnalyticAt ℂ (flLogH a i k) (k5Transition j k x) := by rwa [hxy]
  have hev : (fun w => flLogH a j k w + contactSectionPush j k (flLogH a i j) w - flLogH a i k w)
      =ᶠ[𝓝 (k5Transition j k x)] (fun _ => (0 : ℂ)) := by
    rw [hxy]
    exact Filter.eventually_of_mem ((fl_isOpen_k5Overlap k j).mem_nhds hy_kj)
      fun w hw => fl_logH_cocycle a i j k w hw
  have hvec := C_5_1_contact_cech_differential_vectors j k x hx_jk
    (flLogH a i j) (flLogH a j k) (flLogH a i k) (fun _ => 0)
    hAn_ij.differentiableAt hAn_jk'.differentiableAt hAn_ik'.differentiableAt hev
  have hvec0 : p81ContactVector (fun _ : P9Pt => (0 : ℂ)) (k5Transition j k x) = 0 := by
    funext q; fin_cases q <;> simp [p81ContactVector, p9D]
  dsimp only at hvec
  rw [hvec0, hxy] at hvec
  have hvec_d : fderiv ℂ (k5Transition j k) x (p81ContactVector (flLogH a i j) x) d +
      p81ContactVector (flLogH a j k) y d = p81ContactVector (flLogH a i k) y d := by
    have h0 := congrFun hvec d
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h0
    linear_combination h0
  -- Express `generationPointComp 1` explicitly as `jetTrunc 1 F`
  let v₁ : P9Pt := p81ContactVector (flLogH a i j) x
  let u : ℂ → P9Pt := fun ε => x - ε • v₁
  let F : ℂ → ℂ := fun ε =>
    k5Transition j k (u ε) d - ε * p81ContactVector (flLogH a j k) (k5Transition j k (u ε)) d
  have hcomp_eq : generationPointComp 1
      (fun w q => generationPointFromLog 1 (H j k) j k w q)
      (fun w q => generationPointFromLog 1 (H i j) i j w q) z d = jetTrunc 1 F := by
    unfold generationPointComp
    congr 1
    funext ε
    have hu_eq : (fun s => jetLift 1 (generationPointFromLog 1 (H i j) i j z s) ε) = u ε := by
      funext s
      rw [fl_firstPointLog, hH1 i j, fl_jetLift_firstPoint]
      rfl
    rw [hu_eq]
    dsimp only
    rw [fl_firstPointLog, hH1 j k, fl_jetLift_firstPoint]
  have hu0 : u 0 = x := by simp [u]
  have hu_deriv : HasDerivAt u (-v₁) 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) x).fun_sub ((hasDerivAt_id (0 : ℂ)).smul_const v₁)
    simpa [u] using h1
  have hT_diff : DifferentiableAt ℂ (k5Transition j k) x :=
    (C_5_flat_charts_contact.1 j k x hx_jk).1
  have hTu : HasDerivAt (fun ε => k5Transition j k (u ε)) (fderiv ℂ (k5Transition j k) x (-v₁)) 0 := by
    have h1 : HasFDerivAt (k5Transition j k) (fderiv ℂ (k5Transition j k) x) (u 0) := by
      rw [hu0]; exact hT_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hu_deriv
  have hTu_d : HasDerivAt (fun ε => k5Transition j k (u ε) d)
      (-(fderiv ℂ (k5Transition j k) x v₁ d)) 0 := by
    have h1 := ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).hasFDerivAt
      (x := k5Transition j k (u 0))).comp_hasDerivAt 0 hTu
    change HasDerivAt (fun ε => k5Transition j k (u ε) d)
      ((fderiv ℂ (k5Transition j k) x (-v₁)) d) 0 at h1
    rwa [map_neg, Pi.neg_apply] at h1
  have hg_diff : DifferentiableAt ℂ
      (fun ε => p81ContactVector (flLogH a j k) (k5Transition j k (u ε)) d) 0 := by
    have h1 : DifferentiableAt ℂ (fun w : P9Pt => p81ContactVector (flLogH a j k) w d)
        (k5Transition j k (u 0)) := by
      rw [hu0, hxy]
      exact (fl_p81ContactVector_analyticAt hAn_jk d).differentiableAt
    exact DifferentiableAt.comp
      (g := fun w : P9Pt => p81ContactVector (flLogH a j k) w d)
      (f := fun ε : ℂ => k5Transition j k (u ε)) 0 h1 hTu.differentiableAt
  have hmul : HasDerivAt
      (fun ε => ε * p81ContactVector (flLogH a j k) (k5Transition j k (u ε)) d)
      (p81ContactVector (flLogH a j k) y d) 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).fun_mul hg_diff.hasDerivAt
    simpa [hu0, hxy] using h1
  have hF_deriv : HasDerivAt F (-p81ContactVector (flLogH a i k) y d) 0 := by
    have h1 := hTu_d.fun_sub hmul
    have heq : -(fderiv ℂ (k5Transition j k) x v₁ d) - p81ContactVector (flLogH a j k) y d =
        -p81ContactVector (flLogH a i k) y d := by
      dsimp only [v₁]; rw [← hvec_d]; ring
    rwa [heq] at h1
  have hF0 : F 0 = y d := by simp [F, hu0, hxy]
  rw [hcomp_eq, fl_firstPointLog, hH1 i k]
  apply (C_5_jet_coeff_basic 1).2.2.2.2.2
  intro m hm
  rw [C_6_jet_coeff_trunc_formula, fl_jetCoeff_firstPoint]
  simp only [hm, ↓reduceIte]
  interval_cases m
  · simp [ampTaylorCoeff, hF0]; rfl
  · simp [ampTaylorCoeff, hF_deriv.deriv]; rfl

private theorem ft14_firstLiftStage_of_invariant [FT14FirstLiftHyp T_3_1_cech_domain_geometry] [FT14FirstLiftHyp T_3_1_cech_normal_realize] [FT14FirstLiftHyp T_3_1_residue_contour_rep_independent] [FT14FirstLiftHyp T_3_1_residue_correspondence] [FT14FirstLiftHyp T_3_1_residue_encoder_supported] [FT14FirstLiftHyp T_3_1_residue_factorial_iff_exp] [FT14FirstLiftHyp T_5_1_contact_cech_differential_vectors] [FT14FirstLiftHyp T_5_derived_dual_exp_transfer] [FT14FirstLiftHyp T_5_derived_dual_support] [FT14FirstLiftHyp T_5_flat_charts_cocycle] [FT14FirstLiftHyp T_5_flat_charts_contact] [FT14FirstLiftHyp T_5_ideal_calculus] [FT14FirstLiftHyp T_5_ideal_pullback] [FT14FirstLiftHyp T_5_jet_coeff_basic] [FT14FirstLiftHyp T_6_jet_coeff_trunc_formula] [FT14FirstLiftHyp T_holo_osgood] [FT14FirstLiftHyp T_5_ft13_repair_gluing_v1] [FT14FirstLiftHyp T_5_ft13_zero_lift_base_v1]
    {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} (hIn : IsGenerationInput a)
    {p : GenerationParam k} (hp : p ∈ a.base)
    (C₀ : GenerationStage 0) (R₀ : SourceStageReadout)
    (hInv : IsFT14MoserStageInvariant P a p C₀ R₀) :
    FT13FirstLiftStage P (a.input p) C₀ := by
  have ha : IsOriginalInput (a.input p) := hIn.2.2.2.2.1 p hp
  obtain ⟨δ₀, R_0, hδ₀, hR₀, _, hov₀⟩ := ft13_tube_of_finiteContactStage hInv.1.2.1
  obtain ⟨δ₁, R₁, hδ₁, hR₁, hcg₁⟩ := flCubicNativeEdges (a.input p) ha
  let δ := min δ₀ δ₁
  let R := min R_0 R₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hR : 1 < R := lt_min hR₀ hR₁
  have htube_sub : ∀ {s t s' t' : ℝ}, s ≤ s' → t ≤ t' → k5Tube s t ⊆ k5Tube s' t' :=
    fun hs ht _ hz => ⟨hz.1.trans_le hs, hz.2.1.trans_le hs, hz.2.2.1.trans_le hs,
      hz.2.2.2.1.trans_le ht, hz.2.2.2.2.trans_le ht⟩
  have hov_sub : ∀ {s t s' t' : ℝ}, s ≤ s' → t ≤ t' → ∀ i j,
      sec5TubeOverlap s t i j ⊆ sec5TubeOverlap s' t' i j :=
    fun hs ht _ _ _ hz => ⟨htube_sub hs ht hz.1, hz.2.1, htube_sub hs ht hz.2.2⟩
  have hsub0 : ∀ i j, sec5TubeOverlap δ R i j ⊆ C₀.overlap i j := fun i j =>
    (hov_sub (min_le_left _ _) (min_le_left _ _) i j).trans (hov₀ i j)
  have hsub1 : ∀ i j, sec5TubeOverlap δ R i j ⊆ sec5TubeOverlap δ₁ R₁ i j := fun i j =>
    hov_sub (min_le_right _ _) (min_le_right _ _) i j
  have hop : ∀ i j, IsOpen (sec5TubeOverlap δ R i j) :=
    fun i j => sec5TubeOverlap_open C_5_flat_charts_contact δ R i j
  let H : K5Chart → K5Chart → ℕ → P9Pt → ℂ := fun i j n =>
    if n = 0 then C₀.logCoeff i j 0 else if n = 1 then flLogH (a.input p) i j else 0
  have hH1 : ∀ i j, H i j 1 = flLogH (a.input p) i j := fun _ _ => rfl
  have hH_cg : ∀ i j n, H i j n ∈ k5CubicGauge (sec5TubeOverlap δ R j i) := by
    intro i j n
    cases n with
    | zero =>
      exact flCubicGaugeMono (hop j i) (hsub0 j i) (hInv.1.2.2.2 i j 0)
    | succ m =>
      cases m with
      | zero =>
        exact flCubicGaugeMono (hop j i) (hsub1 j i) (hcg₁ i j)
      | succ _ =>
        exact flZeroCubicGauge (hop j i)
  have hH1_an : ∀ i j, AnalyticOnNhd ℂ (flLogH (a.input p) i j) (sec5TubeOverlap δ R j i) := by
    intro i j
    obtain ⟨hzero, hdown, _⟩ := C_5_ideal_calculus 5 k5NormalIdx (sec5TubeOverlap δ R j i) (hop j i)
    exact (hzero _).1 (hdown 0 _ (hdown 1 _ (hdown 2 _ (hH_cg i j 1))))
  let C : GenerationStage 1 :=
    { sec5JunkStage 1 with
      chart := fun _ => k5Tube δ R
      overlap := sec5TubeOverlap δ R
      logCoeff := H
      point := fun i j z q => generationPointFromLog 1 (H i j) i j z q
      trialDefect := 0 }
  have hdiag : ∀ i z q, C.point i i z q = algebraMap ℂ (JetAlgebra 1) (z q) := by
    intro i z q
    change generationPointFromLog 1 (H i i) i i z q = _
    rw [fl_firstPointLog, hH1 i i]
    have h0 : flLogH (a.input p) i i = fun _ => (0 : ℂ) := funext (fl_logH_diag (a.input p) i)
    have hv0 : p81ContactVector (fun _ : P9Pt => (0 : ℂ)) (k5Transition i i z) q = 0 := by
      fin_cases q <;> simp [p81ContactVector, p9D]
    rw [h0, hv0, (C_5_flat_charts_cocycle.1 i z).2.1]
    simp
  have hbody : ∀ i j z, (fun q => residue 1 (C.point i j z q)) = k5Transition i j z :=
    fun i j z => ft13_generationPointFromLog_body 1 (H i j) i j z
  have hcomp_all : ∀ i j l, ∀ z ∈ sec5TubeOverlap δ R i j,
      k5Transition i j z ∈ sec5TubeOverlap δ R j l → ∀ d,
        generationPointComp 1 (C.point j l) (C.point i j) z d = C.point i l z d := by
    intro i j l z hz hjl d
    have hback_ji : k5Transition i j z ∈ sec5TubeOverlap δ R j i :=
      ⟨hz.2.2, (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).1,
        (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).2.symm ▸ hz.1⟩
    have hcoc := C_5_flat_charts_cocycle.2.2.1 i j l z hz.2.1 hjl.2.1
    have hback_lj : k5Transition i l z ∈ sec5TubeOverlap δ R l j := by
      rw [← hcoc.2.1]
      exact ⟨hjl.2.2, (C_5_flat_charts_cocycle.2.1 j l _ hjl.2.1).1,
        (C_5_flat_charts_cocycle.2.1 j l _ hjl.2.1).2.symm ▸ hjl.1⟩
    have hz_il : z ∈ sec5TubeOverlap δ R i l := ⟨hz.1, hcoc.1, hcoc.2.1 ▸ hjl.2.2⟩
    have hback_li : k5Transition i l z ∈ sec5TubeOverlap δ R l i :=
      ⟨hz_il.2.2, (C_5_flat_charts_cocycle.2.1 i l z hz_il.2.1).1,
        (C_5_flat_charts_cocycle.2.1 i l z hz_il.2.1).2.symm ▸ hz_il.1⟩
    exact fl_point_comp (a.input p) H hH1 hz.2.1 hjl.2.1
      (hH1_an i j _ hback_ji) (hH1_an j l _ hback_lj) (hH1_an i l _ hback_li) d
  have hfin : IsFiniteContactStage C := by
    refine ⟨⟨δ, R, hδ, hR, fun _ => Set.Subset.rfl⟩,
      fun i j => ⟨hop i j, fun _ hz => hz.1⟩,
      fun i => ⟨?_, fun z _ q => hdiag i z q⟩,
      fun _ _ _ hx _ hov htr => ⟨hx, hov, htr⟩,
      fun i j q => ?_,
      fun i j z hz => ?_,
      fun i j l z hz hjl => ?_⟩
    · ext z
      have hid := C_5_flat_charts_cocycle.1 i z
      exact ⟨fun h => h.1, fun h => ⟨h, hid.1, hid.2.1.symm ▸ h⟩⟩
    · refine ft13_generationPointFromLog_hol 1 (H i j) (U := sec5TubeOverlap δ R i j) (hop j i)
        (fun _ hz => hz.2.1)
        (fun z hz => ⟨hz.2.2, (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).1,
          (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).2.symm ▸ hz.1⟩)
        (fun m hm1 hm2 => ?_) q
      have hm : m = 1 := by omega
      subst hm
      exact (hH1_an i j).differentiableOn
    · rw [hbody]
      have hback : k5Transition i j z ∈ sec5TubeOverlap δ R j i :=
        ⟨hz.2.2, (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).1,
          (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).2.symm ▸ hz.1⟩
      exact ⟨hback, fun d => (hcomp_all i j i z hz hback d).trans (hdiag i z d)⟩
    · rw [hbody] at hjl
      have hcoc := C_5_flat_charts_cocycle.2.2.1 i j l z hz.2.1 hjl.2.1
      exact ⟨⟨hz.1, hcoc.1, hcoc.2.1 ▸ hjl.2.2⟩, fun d => hcomp_all i j l z hz hjl d⟩
  have hunrep : IsUnrepairedSourceLift P (a.input p) C₀ C C := by
    refine ⟨fun _ _ => Set.Subset.rfl, ?_, ?_, fun _ _ _ _ _ _ => rfl,
      fun i j z hz q => (hfin.2.2.2.2.2.1 i j z hz).2 q, ?_⟩
    · intro i j _ z _
      refine ⟨fun h => absurd rfl h, fun n hn => ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hn
      rfl
    · intro _
      exact ⟨fun z _ => fl_logH_incoming_plus (a.input p) z,
        fun z _ => fl_logH_incoming_minus (a.input p) z⟩
    · intro i j l x hx _ hjl
      have hcomp := hcomp_all i j l x hx hjl
      have hzero : jetCoeff 1 (0 : JetAlgebra 1) 1 = 0 := by
        simpa using (C_5_jet_coeff_basic 1).2.2.2.1 0 1
      change (0 : ℂ) = -k5Alpha _ _
      simp only [hcomp, sub_self, hzero, k5Alpha, mul_zero, add_zero, neg_zero]
  exact ⟨C, hfin, hunrep, rfl, hH_cg⟩

@[expose] public section

theorem S_5_ft14_first_lift_stage_v1_v1
    (h_1 : T_3_1_cech_domain_geometry)
    (h_2 : T_3_1_cech_normal_realize)
    (h_3 : T_3_1_residue_contour_rep_independent)
    (h_4 : T_3_1_residue_correspondence)
    (h_5 : T_3_1_residue_encoder_supported)
    (h_6 : T_3_1_residue_factorial_iff_exp)
    (h_7 : T_5_1_contact_cech_differential_vectors)
    (h_8 : T_5_derived_dual_exp_transfer)
    (h_9 : T_5_derived_dual_support)
    (h_10 : T_5_flat_charts_cocycle)
    (h_11 : T_5_flat_charts_contact)
    (h_12 : T_5_ideal_calculus)
    (h_13 : T_5_ideal_pullback)
    (h_14 : T_5_jet_coeff_basic)
    (h_15 : T_6_jet_coeff_trunc_formula)
    (h_19 : T_holo_osgood)
    (h_20 : T_5_ft13_repair_gluing_v1)
    (h_21 : T_5_ft13_zero_lift_base_v1) :
    T_5_ft14_first_lift_stage_v1 := by
  have : FT14FirstLiftHyp T_3_1_cech_domain_geometry := ⟨h_1⟩
  have : FT14FirstLiftHyp T_3_1_cech_normal_realize := ⟨h_2⟩
  have : FT14FirstLiftHyp T_3_1_residue_contour_rep_independent := ⟨h_3⟩
  have : FT14FirstLiftHyp T_3_1_residue_correspondence := ⟨h_4⟩
  have : FT14FirstLiftHyp T_3_1_residue_encoder_supported := ⟨h_5⟩
  have : FT14FirstLiftHyp T_3_1_residue_factorial_iff_exp := ⟨h_6⟩
  have : FT14FirstLiftHyp T_5_1_contact_cech_differential_vectors := ⟨h_7⟩
  have : FT14FirstLiftHyp T_5_derived_dual_exp_transfer := ⟨h_8⟩
  have : FT14FirstLiftHyp T_5_derived_dual_support := ⟨h_9⟩
  have : FT14FirstLiftHyp T_5_flat_charts_cocycle := ⟨h_10⟩
  have : FT14FirstLiftHyp T_5_flat_charts_contact := ⟨h_11⟩
  have : FT14FirstLiftHyp T_5_ideal_calculus := ⟨h_12⟩
  have : FT14FirstLiftHyp T_5_ideal_pullback := ⟨h_13⟩
  have : FT14FirstLiftHyp T_5_jet_coeff_basic := ⟨h_14⟩
  have : FT14FirstLiftHyp T_6_jet_coeff_trunc_formula := ⟨h_15⟩
  have : FT14FirstLiftHyp T_holo_osgood := ⟨h_19⟩
  have : FT14FirstLiftHyp T_5_ft13_repair_gluing_v1 := ⟨h_20⟩
  have : FT14FirstLiftHyp T_5_ft13_zero_lift_base_v1 := ⟨h_21⟩
  exact fun {k P a} => ft14_firstLiftStage_of_invariant (k := k) (P := P) (a := a)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
