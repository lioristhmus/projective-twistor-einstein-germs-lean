module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_repair_lift_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_degree_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_series_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_first_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_second_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-D Card D2 (`T_5_9_repair_lift_filtration_v1`)

1. **`P.liftCorrection` filtration**: uses `IsP59RepairPresentation` to rewrite `P.liftCorrection`
   as `appendixCGuardedReadFixedLift P 3 (appendixCComputedClassPrimitives P lower 3 m h)`.
   - Inside the open guard overlap `appendixCAngularLiftOverlap 3 i j`, `T_c_1_local_primitive` and
     `T_c_1_ray_moore_penrose` give `WScalar0 3 (m + 1)`, and `hitBase (P.physicalChart i)
     (generationFlatToPhysical (k5Transition j i w))` lies in `k5Ideal W 1`, so Clause (4) of
     `T_5_9_normal_ideal_jet_calculus_v1` puts both terms in `k5Ideal W (m + 1)`.
   - At any point `w₀ ∈ U \ appendixCAngularLiftOverlap 3 i j`, the complement of the guard
     overlap meets every ball around `w₀` in a nonempty open set where `P.liftCorrection m h i j = 0`,
     so by complex analytic continuation (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`)
     `P.liftCorrection m h i j = 0` on a ball around `w₀`, hence locally in `k5Ideal`.
2. **`P.repair` tube-cocycle filtration**: uses `IsFixedSec5CochainOperations` linearity to set
   `h := r₁ - r₂`, obtains the uniform `δ''` and `C_bd` from `IsP59RepairPresentation`, applies
   Clause (3) of `T_5_9_normal_ideal_jet_calculus_v1` + `T_5_ft13_repair_degree_bounds_v1` at
   `M = 0` to kill all terms with `n + 3 < d + 1`, applies Clause (4) + Clause (5) to put every term
   with `n + 3 ≥ d + 1` into `k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)`, and closes the series
   by Clause (2) of `T_5_9_normal_ideal_jet_calculus_v1`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Metric Set Filter
open scoped NNReal Topology

/-! ## Part 1: `P.liftCorrection` filtration -/

private theorem p59_c1_homogeneous_partial : C1HomogeneousPartial := by
  intro k i p hp
  have hp' : p.IsHomogeneous k := hp
  refine ⟨?_, fun hk => ?_⟩
  · show pderiv i p ∈ d5Hom (k - 1)
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = k := by
      by_contra h
      exact (mem_support_iff.mp hd) (hp'.coeff_eq_zero h)
    rw [pderiv_monomial]
    rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, map_zero]
      exact Submodule.zero_mem _
    · show IsHomogeneous _ (k - 1)
      refine isHomogeneous_monomial _ ?_
      have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hpos
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at h
      omega
  · subst hk
    have hc : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous Index).mpr hp')
    show pderiv i p = 0
    rw [hc, pderiv_C]

private theorem p59_c1_computed_wscalar
    (hLoc : T_c_1_local_primitive) (hMP : T_c_1_ray_moore_penrose.{0})
    (P : GenerationPresentation) (m : ℕ) (c : D5C m) :
    WScalar0 (3 : ℝ) (m + 1) (appendixCComputedClassPrimitives P p59_c1_homogeneous_partial 3 m c) := by
  have hpiv : ∀ s q, appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 := fun s q => by
    simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]
  have hrayC : ∀ s a, Continuous (fun q => appendixCUnitChartRay P s q a) := fun s a => by
    have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
        Continuous (fun q => p1Spinor b (f q) j) := by
      unfold p1Spinor
      split <;> first | exact continuous_const | exact hf
    exact (spin _ _ _ continuous_fst.neg).mul (spin _ _ _ continuous_snd.neg)
  have hinC : ∀ s e, Continuous (fun q => (appendixCClassRayInput P m c s q).1.coeff e) := by
    intro s e
    let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change Continuous (fun q => read (appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q))
    simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_)
    exact ((hrayC s i).mul (hrayC s j)).mul continuous_const
  have hA_cont : ∀ s e, ContinuousOn (fun q => (appendixCClassMoorePenrose P p59_c1_homogeneous_partial m c s q).coeff e)
      (sphere (0 : ℂ) (3 : ℝ≥0) ×ˢ sphere (0 : ℂ) (3 : ℝ≥0)) := fun s e =>
    ((hMP p59_c1_homogeneous_partial).2.1 m (appendixCUnitChartRay P s)
      (appendixCUnitChartPivot P s) (hpiv s) (hrayC s) (appendixCClassRayInput P m c s)
      (hinC s) e).continuousOn
  have hdA : ∀ s, ∀ q ∈ p1p1ChartDomain (3 : ℝ≥0),
      wRayD (appendixCUnitChartRay P s q) (appendixCClassMoorePenrose P p59_c1_homogeneous_partial m c s q) =
        ((m : ℂ) + 1) • appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q :=
    fun s q _ => (hMP p59_c1_homogeneous_partial).1 m (appendixCUnitChartRay P s q)
      (appendixCUnitChartPivot P s) (hpiv s q) (appendixCClassRayInput P m c s q)
  exact (hLoc.1 P (3 : ℝ≥0) (by norm_num) 1 m (appendixCFischerClassSection m c)
    (appendixCClassMoorePenrose P p59_c1_homogeneous_partial m c) hA_cont hdA).1

private theorem p59_isOpen_k5Overlap (j i : K5Chart) : IsOpen (k5Overlap j i) := by
  have h1 : IsOpen {w : P9Pt | j.1 ≠ i.1 → w 4 ≠ 0} := by
    by_cases h : j.1 ≠ i.1
    · simpa [h] using isOpen_ne.preimage (continuous_apply 4)
    · simp [h]
  have h2 : IsOpen {w : P9Pt | j.2 ≠ i.2 → w 2 ≠ 0} := by
    by_cases h : j.2 ≠ i.2
    · simpa [h] using isOpen_ne.preimage (continuous_apply 2)
    · simp [h]
  exact h1.inter h2

private theorem p59_isOpen_angularLiftOverlap (hCon : T_5_flat_charts_contact)
    (R : ℝ) (i j : K5Chart) : IsOpen (appendixCAngularLiftOverlap R i j) := by
  have hdom : IsOpen (p1p1ChartDomain R) := by
    have heq : p1p1ChartDomain R = ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R := by
      ext q; simp [p1p1ChartDomain, p1p1Domain, Metric.mem_ball, dist_zero_right]
    rw [heq]; exact isOpen_ball.prod isOpen_ball
  have hov : IsOpen (k5Overlap j i) := p59_isOpen_k5Overlap j i
  have htr_cont : ContinuousOn (fun w : P9Pt => ((k5Transition j i w) 2, (k5Transition j i w) 4))
      (k5Overlap j i) := by
    have hc : ContinuousOn (k5Transition j i) (k5Overlap j i) :=
      fun w hw => (hCon.1 j i w hw).1.continuousAt.continuousWithinAt
    exact ((continuous_apply 2).comp_continuousOn hc).prodMk
      ((continuous_apply 4).comp_continuousOn hc)
  have h3 : IsOpen {w : P9Pt | w ∈ k5Overlap j i ∧
      ((k5Transition j i w) 2, (k5Transition j i w) 4) ∈ p1p1ChartDomain R} :=
    htr_cont.isOpen_inter_preimage hov hdom
  have h2 : IsOpen {w : P9Pt | (w 2, w 4) ∈ p1p1ChartDomain R} :=
    hdom.preimage ((continuous_apply 2).prodMk (continuous_apply 4))
  have heq : appendixCAngularLiftOverlap R i j =
      {w : P9Pt | (w 2, w 4) ∈ p1p1ChartDomain R} ∩
      {w : P9Pt | w ∈ k5Overlap j i ∧
        ((k5Transition j i w) 2, (k5Transition j i w) 4) ∈ p1p1ChartDomain R} := by
    ext w; simp [appendixCAngularLiftOverlap]; tauto
  rw [heq]
  exact h2.inter h3

private theorem p59_k5Transition_coord2_eq (j i : K5Chart) (w : P9Pt) (h : j.2 = i.2) :
    k5Transition j i w 2 = w 2 := by
  rcases j with ⟨j₁, j₂⟩; rcases i with ⟨i₁, i₂⟩
  cases j₁ <;> cases j₂ <;> cases i₁ <;> cases i₂ <;> simp at h <;>
    simp [k5Transition, k5FlipPi]

private theorem p59_k5Transition_coord2_ne (j i : K5Chart) (w : P9Pt) (h : j.2 ≠ i.2) :
    k5Transition j i w 2 = (w 2)⁻¹ := by
  rcases j with ⟨j₁, j₂⟩; rcases i with ⟨i₁, i₂⟩
  cases j₁ <;> cases j₂ <;> cases i₁ <;> cases i₂ <;> simp at h <;>
    simp [k5Transition, k5FlipPi, k5FlipKappa]

private theorem p59_k5Transition_coord4_eq (j i : K5Chart) (w : P9Pt) (h : j.1 = i.1) :
    k5Transition j i w 4 = w 4 := by
  rcases j with ⟨j₁, j₂⟩; rcases i with ⟨i₁, i₂⟩
  cases j₁ <;> cases j₂ <;> cases i₁ <;> cases i₂ <;> simp at h <;>
    simp [k5Transition, k5FlipKappa]

private theorem p59_k5Transition_coord4_ne (j i : K5Chart) (w : P9Pt) (h : j.1 ≠ i.1) :
    k5Transition j i w 4 = (w 4)⁻¹ := by
  rcases j with ⟨j₁, j₂⟩; rcases i with ⟨i₁, i₂⟩
  cases j₁ <;> cases j₂ <;> cases i₁ <;> cases i₂ <;> simp at h <;>
    simp [k5Transition, k5FlipPi, k5FlipKappa]

private theorem p59_not_mem_angularLiftOverlap_has_open_compl_near
    (i j : K5Chart) {w₀ : P9Pt} (hw₀ : w₀ ∉ appendixCAngularLiftOverlap (3 : ℝ) i j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₁ ∈ ball w₀ ε, ∀ᶠ w in 𝓝 w₁, w ∉ appendixCAngularLiftOverlap (3 : ℝ) i j := by
  have hopen2gt : IsOpen {b : P9Pt | (3 : ℝ) < ‖b 2‖} :=
    isOpen_lt continuous_const (continuous_apply 2).norm
  have hopen4gt : IsOpen {b : P9Pt | (3 : ℝ) < ‖b 4‖} :=
    isOpen_lt continuous_const (continuous_apply 4).norm
  have hopen2lt : IsOpen {b : P9Pt | ‖b 2‖ < (3 : ℝ)⁻¹} :=
    isOpen_lt (continuous_apply 2).norm continuous_const
  have hopen4lt : IsOpen {b : P9Pt | ‖b 4‖ < (3 : ℝ)⁻¹} :=
    isOpen_lt (continuous_apply 4).norm continuous_const
  by_cases hov : w₀ ∈ k5Overlap j i
  · have hw₀' : ¬ (w₀ ∈ k5Overlap j i ∧
        ((‖w₀ 2‖ < (3 : ℝ) ∧ ‖w₀ 4‖ < (3 : ℝ)) ∧
          (‖(k5Transition j i w₀) 2‖ < (3 : ℝ) ∧ ‖(k5Transition j i w₀) 4‖ < (3 : ℝ)))) := by
      intro h
      exact hw₀ ⟨h.1, ⟨⟨h.2.1.1, False.elim⟩, ⟨h.2.1.2, False.elim⟩⟩,
        ⟨⟨h.2.2.1, False.elim⟩, ⟨h.2.2.2, False.elim⟩⟩⟩
    simp only [hov, true_and, not_and_or, not_lt] at hw₀'
    have hbump : ∀ (idx : Fin 5) (hge : (3 : ℝ) ≤ ‖w₀ idx‖),
        ∃ w₁ ∈ ball w₀ ε, (3 : ℝ) < ‖w₁ idx‖ := by
      intro idx hge
      have hne : w₀ idx ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
      let t : ℝ := ε / (2 * ‖w₀ idx‖)
      have ht : 0 < t := by positivity
      let w₁ : P9Pt := Function.update w₀ idx ((1 + (t : ℂ)) * w₀ idx)
      have hdist : dist w₁ w₀ < ε := by
        rw [dist_eq_norm]
        refine (pi_norm_lt_iff hε).mpr fun k => ?_
        by_cases hk : k = idx
        · subst hk
          simp only [Pi.sub_apply, w₁, Function.update_self]
          have : (1 + (t : ℂ)) * w₀ k - w₀ k = (t : ℂ) * w₀ k := by ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
          dsimp [t]
          field_simp [norm_ne_zero_iff.mpr hne]
          linarith
        · simp [w₁, Function.update, hk, hε]
      refine ⟨w₁, Metric.mem_ball.mpr hdist, ?_⟩
      simp only [w₁, Function.update_self, norm_mul]
      have h1t : ‖(1 : ℂ) + (t : ℂ)‖ = 1 + t := by
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [h1t]
      nlinarith [norm_pos_iff.mpr hne]
    have hshrink : ∀ (idx : Fin 5) (hpos : 0 < ‖w₀ idx‖) (hle : ‖w₀ idx‖ ≤ (3 : ℝ)⁻¹),
        ∃ w₁ ∈ ball w₀ ε, 0 < ‖w₁ idx‖ ∧ ‖w₁ idx‖ < (3 : ℝ)⁻¹ := by
      intro idx hpos hle
      let s : ℝ := min (1 / 2 : ℝ) (ε / (2 * ‖w₀ idx‖))
      have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
      have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let w₁ : P9Pt := Function.update w₀ idx (((1 - s : ℝ) : ℂ) * w₀ idx)
      have hdist : dist w₁ w₀ < ε := by
        rw [dist_eq_norm]
        refine (pi_norm_lt_iff hε).mpr fun k => ?_
        by_cases hk : k = idx
        · subst hk
          simp only [Pi.sub_apply, w₁, Function.update_self]
          have : ((1 - s : ℝ) : ℂ) * w₀ k - w₀ k = (-((s : ℝ) : ℂ)) * w₀ k := by push_cast; ring
          rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          have hse : s * ‖w₀ k‖ ≤ (ε / (2 * ‖w₀ k‖)) * ‖w₀ k‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          have hcancel : (ε / (2 * ‖w₀ k‖)) * ‖w₀ k‖ = ε / 2 := by
            field_simp [hpos.ne']
          linarith
        · simp [w₁, Function.update, hk, hε]
      refine ⟨w₁, Metric.mem_ball.mpr hdist, ?_, ?_⟩
      · simp only [w₁, Function.update_self, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s)]
        exact mul_pos (by linarith) hpos
      · simp only [w₁, Function.update_self, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s)]
        nlinarith
    rcases hw₀' with (h2 | h4) | (hz2 | hz4)
    · obtain ⟨w₁, hw₁, hgt⟩ := hbump 2 h2
      refine ⟨w₁, hw₁, ?_⟩
      filter_upwards [hopen2gt.mem_nhds hgt] with w hw
      intro hmem; exact not_lt_of_ge (show (3 : ℝ) < ‖w 2‖ from hw).le hmem.2.1.1.1
    · obtain ⟨w₁, hw₁, hgt⟩ := hbump 4 h4
      refine ⟨w₁, hw₁, ?_⟩
      filter_upwards [hopen4gt.mem_nhds hgt] with w hw
      intro hmem; exact not_lt_of_ge (show (3 : ℝ) < ‖w 4‖ from hw).le hmem.2.1.2.1
    · by_cases h2f : j.2 = i.2
      · rw [p59_k5Transition_coord2_eq j i w₀ h2f] at hz2
        obtain ⟨w₁, hw₁, hgt⟩ := hbump 2 hz2
        refine ⟨w₁, hw₁, ?_⟩
        filter_upwards [hopen2gt.mem_nhds hgt] with w hw
        intro hmem; exact not_lt_of_ge (show (3 : ℝ) < ‖w 2‖ from hw).le hmem.2.1.1.1
      · rw [p59_k5Transition_coord2_ne j i w₀ h2f, norm_inv] at hz2
        have hpos2 : 0 < ‖w₀ 2‖ := norm_pos_iff.mpr (hov.2 h2f)
        have hle2 : ‖w₀ 2‖ ≤ (3 : ℝ)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
          rw [inv_eq_one_div, le_div_iff₀ hpos2] at hz2; linarith
        obtain ⟨w₁, hw₁, _, hlt2⟩ := hshrink 2 hpos2 hle2
        refine ⟨w₁, hw₁, ?_⟩
        filter_upwards [hopen2lt.mem_nhds hlt2] with w hw
        intro hmem
        have hne : w 2 ≠ 0 := hmem.1.2 h2f
        have hlt3 := hmem.2.2.1.1
        rw [p59_k5Transition_coord2_ne j i w h2f, norm_inv, inv_eq_one_div,
          div_lt_iff₀ (norm_pos_iff.mpr hne)] at hlt3
        have hw' : ‖w 2‖ < (3 : ℝ)⁻¹ := hw
        rw [inv_eq_one_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)] at hw'
        linarith
    · by_cases h1f : j.1 = i.1
      · rw [p59_k5Transition_coord4_eq j i w₀ h1f] at hz4
        obtain ⟨w₁, hw₁, hgt⟩ := hbump 4 hz4
        refine ⟨w₁, hw₁, ?_⟩
        filter_upwards [hopen4gt.mem_nhds hgt] with w hw
        intro hmem; exact not_lt_of_ge (show (3 : ℝ) < ‖w 4‖ from hw).le hmem.2.1.2.1
      · rw [p59_k5Transition_coord4_ne j i w₀ h1f, norm_inv] at hz4
        have hpos4 : 0 < ‖w₀ 4‖ := norm_pos_iff.mpr (hov.1 h1f)
        have hle4 : ‖w₀ 4‖ ≤ (3 : ℝ)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
          rw [inv_eq_one_div, le_div_iff₀ hpos4] at hz4; linarith
        obtain ⟨w₁, hw₁, _, hlt4⟩ := hshrink 4 hpos4 hle4
        refine ⟨w₁, hw₁, ?_⟩
        filter_upwards [hopen4lt.mem_nhds hlt4] with w hw
        intro hmem
        have hne : w 4 ≠ 0 := hmem.1.1 h1f
        have hlt3 := hmem.2.2.2.1
        rw [p59_k5Transition_coord4_ne j i w h1f, norm_inv, inv_eq_one_div,
          div_lt_iff₀ (norm_pos_iff.mpr hne)] at hlt3
        have hw' : ‖w 4‖ < (3 : ℝ)⁻¹ := hw
        rw [inv_eq_one_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)] at hw'
        linarith
  · refine ⟨w₀, mem_ball_self hε, ?_⟩
    have hov' : ¬ ((j.1 ≠ i.1 → w₀ 4 ≠ 0) ∧ (j.2 ≠ i.2 → w₀ 2 ≠ 0)) := hov
    simp only [not_and_or, Classical.not_imp, not_ne_iff] at hov'
    rcases hov' with ⟨h1f, h40⟩ | ⟨h2f, h20⟩
    · have hlt : ‖w₀ 4‖ < (3 : ℝ)⁻¹ := by rw [h40, norm_zero]; positivity
      filter_upwards [hopen4lt.mem_nhds hlt] with w hw
      intro hmem
      have hne : w 4 ≠ 0 := hmem.1.1 h1f
      have hlt3 := hmem.2.2.2.1
      rw [p59_k5Transition_coord4_ne j i w h1f, norm_inv, inv_eq_one_div,
        div_lt_iff₀ (norm_pos_iff.mpr hne)] at hlt3
      have hw' : ‖w 4‖ < (3 : ℝ)⁻¹ := hw
      rw [inv_eq_one_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)] at hw'
      linarith
    · have hlt : ‖w₀ 2‖ < (3 : ℝ)⁻¹ := by rw [h20, norm_zero]; positivity
      filter_upwards [hopen2lt.mem_nhds hlt] with w hw
      intro hmem
      have hne : w 2 ≠ 0 := hmem.1.2 h2f
      have hlt3 := hmem.2.2.1.1
      rw [p59_k5Transition_coord2_ne j i w h2f, norm_inv, inv_eq_one_div,
        div_lt_iff₀ (norm_pos_iff.mpr hne)] at hlt3
      have hw' : ‖w 2‖ < (3 : ℝ)⁻¹ := hw
      rw [inv_eq_one_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)] at hw'
      linarith

private theorem p59_k5Transition_normal_mem_ideal (hId : T_5_ideal_calculus)
    {W : Set P9Pt} (hW : IsOpen W) {j i : K5Chart} (hWov : W ⊆ k5Overlap j i)
    {q : Fin 5} (hq : q ∈ k5NormalIdx) :
    (fun w => k5Transition j i w q) ∈ k5Ideal W 1 := by
  obtain ⟨c0, _, addSub, mul, gen, _, _, _, _, congr, _, _⟩ := hId 5 k5NormalIdx W hW
  have x0 := gen 0 (by decide : (0 : Fin 5) ∈ k5NormalIdx)
  have x1 := gen 1 (by decide : (1 : Fin 5) ∈ k5NormalIdx)
  have x3 := gen 3 (by decide : (3 : Fin 5) ∈ k5NormalIdx)
  have an2 : AnalyticOnNhd ℂ (fun w : P9Pt => w 2) W :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticOnNhd W
  have an4 : AnalyticOnNhd ℂ (fun w : P9Pt => w 4) W :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).analyticOnNhd W
  have hneg : ∀ {f : P9Pt → ℂ}, f ∈ k5Ideal W 1 → (fun w => -f w) ∈ k5Ideal W 1 := fun {f} hf =>
    congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) hf)
      fun _ _ => by simp
  have hdiv : ∀ {f : P9Pt → ℂ} {idx : Fin 5}, f ∈ k5Ideal W 1 → (∀ w ∈ W, w idx ≠ 0) →
      (fun w => f w / w idx) ∈ k5Ideal W 1 := fun {f idx} hf hne => by
    have han : AnalyticOnNhd ℂ (fun w : P9Pt => (w idx)⁻¹) W := fun w hw =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) idx).analyticAt w).inv (hne w hw)
    exact congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 han) hf) fun _ _ => by
      simp [div_eq_mul_inv, mul_comm]
  have hcomb : (fun w : P9Pt => -(w 0 + w 2 * w 1 + w 4 * w 3)) ∈ k5Ideal W 1 := by
    have t1 : (fun w : P9Pt => w 2 * w 1) ∈ k5Ideal W 1 :=
      congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 an2) x1) fun _ _ => rfl
    have t2 : (fun w : P9Pt => w 4 * w 3) ∈ k5Ideal W 1 :=
      congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 an4) x3) fun _ _ => rfl
    exact congr 1 _ _ (hneg ((addSub 1 _ _ (addSub 1 _ _ x0 t1).1 t2).1)) fun _ _ => rfl
  obtain ⟨j₁, j₂⟩ := j
  obtain ⟨i₁, i₂⟩ := i
  have hne4 : j₁ ≠ i₁ → ∀ w ∈ W, w 4 ≠ 0 := fun h w hw => (hWov hw).1 h
  have hne2 : j₂ ≠ i₂ → ∀ w ∈ W, w 2 ≠ 0 := fun h w hw => (hWov hw).2 h
  have hq3 : q = 0 ∨ q = 1 ∨ q = 3 := by simpa [k5NormalIdx] using hq
  rcases hq3 with rfl | rfl | rfl <;>
    cases j₁ <;> cases j₂ <;> cases i₁ <;> cases i₂ <;>
    simp only [k5Transition, k5FlipPi, k5FlipKappa, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | exact x0
    | exact x1
    | exact x3
    | exact hcomb
    | exact hdiv x0 (hne4 (by decide))
    | exact hdiv x1 (hne4 (by decide))
    | exact hdiv x3 (hne2 (by decide))
    | (have hne2' := hne2 (by decide)
       have t1 : (fun w : P9Pt => (w 2)⁻¹ * w 0) ∈ k5Ideal W 1 :=
         congr 1 _ _ (hdiv x0 hne2') fun _ _ => by simp [div_eq_mul_inv, mul_comm]
       have t2 : (fun w : P9Pt => w 4 * (w 3 / w 2)) ∈ k5Ideal W 1 :=
         congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 an4) (hdiv x3 hne2')) fun _ _ => rfl
       exact congr 1 _ _ (hneg ((addSub 1 _ _ (addSub 1 _ _ x1 t1).1 t2).1)) fun _ _ => rfl)

private theorem p59_liftCorrection_mem_ideal
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus) (hLoc : T_c_1_local_primitive)
    (hMP : T_c_1_ray_moore_penrose.{0}) (hCon : T_5_flat_charts_contact)
    (hCoc : T_5_flat_charts_cocycle) (hOsg : T_holo_osgood)
    {P : GenerationPresentation} (hP : IsP59RepairPresentation P)
    (m : ℕ) (_hm : 2 ≤ m) (h : D5C m) (i j : K5Chart) (U : Set P9Pt)
    (hU : IsOpen U) (hAn : AnalyticOnNhd ℂ (P.liftCorrection m h i j) U) :
    P.liftCorrection m h i j ∈ k5Ideal U (m + 1) := by
  have hLiftEq : P.liftCorrection m h i j =
      appendixCGuardedReadFixedLift P (3 : ℝ≥0)
        (appendixCComputedClassPrimitives P p59_c1_homogeneous_partial 3 m h) i j :=
    congrFun (congrFun (congrFun (congrFun (hP.2.2.2.1 p59_c1_homogeneous_partial) m) h) i) j
  refine (hId 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.2 (m + 1) _ fun w₀ hw₀ => ?_
  by_cases hmem : w₀ ∈ appendixCAngularLiftOverlap (3 : ℝ) i j
  · let W : Set P9Pt := U ∩ appendixCAngularLiftOverlap (3 : ℝ) i j
    have hW_open : IsOpen W := hU.inter (p59_isOpen_angularLiftOverlap hCon (3 : ℝ) i j)
    refine ⟨W, hW_open, ⟨hw₀, hmem⟩, inter_subset_left, ?_⟩
    have hW_ov : W ⊆ k5Overlap j i := fun _ hw => hw.2.1
    have hWS := p59_c1_computed_wscalar hLoc hMP P m h
    let a := appendixCComputedClassPrimitives P p59_c1_homogeneous_partial 3 m h
    let cut : P9Pt → Index → ℂ := fun w =>
      hitBase (P.physicalChart i) (generationFlatToPhysical (k5Transition j i w))
    have htr2_an : AnalyticOnNhd ℂ (fun w => k5Transition j i w 2) W :=
      hOsg P9Pt W (fun u => k5Transition j i u 2) hW_open fun u hu =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).hasFDerivAt.comp u
          (hCon.1 j i u (hW_ov hu)).1.hasFDerivAt).differentiableAt.differentiableWithinAt
    have htr4_an : AnalyticOnNhd ℂ (fun w => k5Transition j i w 4) W :=
      hOsg P9Pt W (fun u => k5Transition j i u 4) hW_open fun u hu =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).hasFDerivAt.comp u
          (hCon.1 j i u (hW_ov hu)).1.hasFDerivAt).differentiableAt.differentiableWithinAt
    have hcut_id : ∀ α : Index, (fun w => cut w α) ∈ k5Ideal W 1 := by
      intro α
      obtain ⟨c0, _, addSub, mul, _, _, _, _, _, congr, _, _⟩ := hId 5 k5NormalIdx W hW_open
      have hz0 := p59_k5Transition_normal_mem_ideal hId hW_open hW_ov (by decide : (0 : Fin 5) ∈ k5NormalIdx)
      have hz1 := p59_k5Transition_normal_mem_ideal hId hW_open hW_ov (by decide : (1 : Fin 5) ∈ k5NormalIdx)
      have hz3 := p59_k5Transition_normal_mem_ideal hId hW_open hW_ov (by decide : (3 : Fin 5) ∈ k5NormalIdx)
      have hzeroW : (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal W 1 := by
        intro x hx; exact ⟨W, hW_open, hx, Subset.rfl, fun _ _ => 0, fun _ _ => analyticOnNhd_const, fun _ _ => by simp⟩
      have hneg3 : (fun w => -(k5Transition j i w 3)) ∈ k5Ideal W 1 :=
        congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) hz3)
          fun _ _ => by simp
      have hz043 : (fun w => k5Transition j i w 0 + k5Transition j i w 4 * k5Transition j i w 3) ∈ k5Ideal W 1 :=
        congr 1 _ _ (addSub 1 _ _ hz0 (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 htr4_an) hz3)).1 fun _ _ => rfl
      let σ := P.physicalChart i
      by_cases h0 : α = (p1Hat σ.1, p1Hat σ.2)
      · exact congr 1 _ _ hzeroW fun w _ => by
          dsimp only [cut, hitBase]; rw [ite_eq_left h0]
      by_cases h1 : α = (p1Other σ.1, p1Hat σ.2)
      · exact congr 1 _ _ hneg3 fun w _ => by
          dsimp only [cut, hitBase, generationFlatToPhysical]; rw [ite_eq_right h0, ite_eq_left h1]; rfl
      by_cases h2 : α = (p1Hat σ.1, p1Other σ.2)
      · exact congr 1 _ _ hz1 fun w _ => by
          dsimp only [cut, hitBase, generationFlatToPhysical]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; rfl
      · exact congr 1 _ _ hz043 fun w _ => by
          dsimp only [cut, hitBase, generationFlatToPhysical]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; rfl
    have hdom_open : IsOpen (p1p1ChartDomain (3 : ℝ)) := by
      have heq : p1p1ChartDomain (3 : ℝ) = ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) 3 := by
        ext q; simp [p1p1ChartDomain, p1p1Domain, Metric.mem_ball, dist_zero_right]
      rw [heq]; exact isOpen_ball.prod isOpen_ball
    have hq_j_an : AnalyticOnNhd ℂ (fun w : P9Pt => (w 2, w 4)) W := fun w _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt w).prod
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).analyticAt w)
    have htr_an : AnalyticOnNhd ℂ (fun w : P9Pt => ((k5Transition j i w) 2, (k5Transition j i w) 4)) W :=
      fun w hw => (htr2_an w hw).prod (htr4_an w hw)
    have ht1 : (fun w => eval (cut w) (a i.swap ((k5Transition j i w) 2, (k5Transition j i w) 4))) ∈
        k5Ideal W (m + 1) :=
      hCalc.2.2.2.1 W hW_open (m + 1)
        (fun w => a i.swap ((k5Transition j i w) 2, (k5Transition j i w) 4)) cut
        (fun w hw => hWS.2 i.swap _ hw.2.2.2)
        (fun e w hw => AnalyticAt.comp
          (g := fun q : ℂ × ℂ => (a i.swap q).coeff e)
          (f := fun u : P9Pt => ((k5Transition j i u) 2, (k5Transition j i u) 4))
          (hOsg (ℂ × ℂ) (p1p1ChartDomain (3 : ℝ)) (fun q => (a i.swap q).coeff e)
            hdom_open (hWS.1 e i.swap) _ hw.2.2.2)
          (htr_an w hw))
        hcut_id
    have ht2 : (fun w => eval (cut w) (a j.swap (w 2, w 4))) ∈ k5Ideal W (m + 1) :=
      hCalc.2.2.2.1 W hW_open (m + 1) (fun w => a j.swap (w 2, w 4)) cut
        (fun w hw => hWS.2 j.swap _ hw.2.2.1)
        (fun e w hw => AnalyticAt.comp
          (g := fun q : ℂ × ℂ => (a j.swap q).coeff e)
          (f := fun u : P9Pt => (u 2, u 4))
          (hOsg (ℂ × ℂ) (p1p1ChartDomain (3 : ℝ)) (fun q => (a j.swap q).coeff e)
            hdom_open (hWS.1 e j.swap) _ hw.2.2.1)
          (hq_j_an w hw))
        hcut_id
    have hmult_an : AnalyticOnNhd ℂ (fun w => k5Multiplier i j (k5Transition j i w)) W := by
      intro w hw
      have hback : k5Transition j i w ∈ k5Overlap i j := (hCoc.2.1 j i w (hW_ov hw)).1
      have hf1 : AnalyticAt ℂ (fun u => if i.1 = j.1 then (1 : ℂ) else (k5Transition j i u 4)⁻¹) w := by
        by_cases h1 : i.1 = j.1
        · simp only [h1, ↓reduceIte]; exact analyticAt_const
        · simp only [h1, ↓reduceIte]; exact (htr4_an w hw).inv (hback.1 h1)
      have hf2 : AnalyticAt ℂ (fun u => if i.2 = j.2 then (1 : ℂ) else (k5Transition j i u 2)⁻¹) w := by
        by_cases h2 : i.2 = j.2
        · simp only [h2, ↓reduceIte]; exact analyticAt_const
        · simp only [h2, ↓reduceIte]; exact (htr2_an w hw).inv (hback.2 h2)
      exact hf1.mul hf2
    obtain ⟨c0, _, addSub, mul, _, _, _, _, _, congr, _, _⟩ := hId 5 k5NormalIdx W hW_open
    have hprod := zero_add (m + 1) ▸ mul 0 (m + 1) _ _ ((c0 _).2 hmult_an) ht1
    have hcomb := (addSub (m + 1) _ _ hprod ht2).2
    refine congr (m + 1) _ (P.liftCorrection m h i j) hcomb fun w hw => ?_
    rw [hLiftEq, appendixCGuardedReadFixedLift, ite_eq_left (by simpa using hw.2)]
    rfl
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
    obtain ⟨w₁, hw₁, hev0⟩ := p59_not_mem_angularLiftOverlap_has_open_compl_near i j hmem hε
    have hzero_ball : EqOn (P.liftCorrection m h i j) 0 (ball w₀ ε) := by
      refine (hAn.mono hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball w₀ ε).isPreconnected hw₁ ?_
      filter_upwards [hev0] with w hw
      rw [hLiftEq, appendixCGuardedReadFixedLift, ite_eq_right (by simpa using hw)]
      rfl
    refine ⟨ball w₀ ε, isOpen_ball, mem_ball_self hε, hball, ?_⟩
    exact (hId 5 k5NormalIdx (ball w₀ ε) isOpen_ball).2.2.2.2.2.2.2.2.2.1 (m + 1)
      (fun _ => 0) (P.liftCorrection m h i j)
      (by intro x hx; exact ⟨ball w₀ ε, isOpen_ball, hx, Subset.rfl,
        (by
          have h0 : ∀ k, (fun _ : P9Pt => (0 : ℂ)) ∈ k5GenIdeal k5NormalIdx (ball w₀ ε) k := by
            intro k; induction k with
            | zero => exact analyticOnNhd_const
            | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩
          exact h0 (m + 1))⟩)
      hzero_ball.symm

/-! ## Part 2: `P.repair` tube-cocycle filtration -/

private theorem p59_ideal_zero_d2 {U : Set P9Pt} (hU : IsOpen U) (m : ℕ) :
    (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem p59_finsupp_degree_eq_sum (e : Index →₀ ℕ) : e.degree = ∑ α : Index, e α :=
  Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)

private theorem p59_finsupp_weight_one_eq_degree (e : Index →₀ ℕ) :
    (Finsupp.weight (R := ℕ) 1) e = e.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype e (fun i c => c • (1 : Index → ℕ) i) (fun _ => by simp),
    p59_finsupp_degree_eq_sum]
  simp

private theorem p59_finsupp_single_one_ne (α β : Index) (h : β ≠ α) :
    (Finsupp.single α (1 : ℕ)) β = 0 := by
  rw [Finsupp.single_apply]
  split_ifs with heq
  · subst heq; exact absurd rfl h
  · rfl

private theorem p59_d5_coeff_add (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P + Q).coeff e = P.coeff e + Q.coeff e :=
  map_add ((Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap) P Q

private theorem p59_d5_coeff_sub (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P - Q).coeff e = P.coeff e - Q.coeff e :=
  map_sub ((Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap) P Q

private theorem p59_poly_coeff_diff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x + Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x + Q x).coeff e) = fun x => (P x).coeff e + (Q x).coeff e :=
    funext fun x => p59_d5_coeff_add (P x) (Q x) e
  rw [heq]; exact (hP e).fun_add (hQ e)

private theorem p59_poly_coeff_diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x - Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x - Q x).coeff e) = fun x => (P x).coeff e - (Q x).coeff e :=
    funext fun x => p59_d5_coeff_sub (P x) (Q x) e
  rw [heq]; exact (hP e).fun_sub (hQ e)

private theorem p59_poly_coeff_diff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → ℂ} {P : E → D5Poly}
    (hf : DifferentiableOn ℂ f U)
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (f x • P x).coeff e) U := fun e => by
  have heq : (fun x => (f x • P x).coeff e) = fun x => f x * (P x).coeff e :=
    funext fun x => by simp only [coeff_smul, smul_eq_mul]
  rw [heq]; exact hf.fun_mul (hP e)

private theorem p59_poly_coeff_diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x * Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x * Q x).coeff e) =
      fun x => ∑ d ∈ Finset.antidiagonal e, (P x).coeff d.1 * (Q x).coeff d.2 :=
    funext fun x => MvPolynomial.coeff_mul (P x) (Q x) e
  rw [heq]; exact DifferentiableOn.fun_sum fun d _ => (hP d.1).fun_mul (hQ d.2)

private theorem p59_poly_coeff_diff_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) (k : ℕ) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x ^ k).coeff e) U := by
  induction k with
  | zero => intro e; simpa only [pow_zero] using differentiableOn_const ((1 : D5Poly).coeff e)
  | succ k ih => simpa only [pow_succ] using p59_poly_coeff_diff_mul ih hP

private theorem p59_poly_coeff_diff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {U : Set E} {P : ι → E → D5Poly}
    (hP : ∀ i ∈ s, ∀ e, DifferentiableOn ℂ (fun x => (P i x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (∏ i ∈ s, P i x).coeff e) U := by
  induction s using Finset.induction_on with
  | empty => intro e; simpa only [Finset.prod_empty] using differentiableOn_const ((1 : D5Poly).coeff e)
  | @insert a s ha ih =>
    have hmul := p59_poly_coeff_diff_mul (hP a (Finset.mem_insert_self a s))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))
    intro e; simpa only [Finset.prod_insert ha] using hmul e

private theorem p59_pderiv_coeff_eq (α : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (pderiv α P).coeff d = ((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h0 : e α = 0
    · have hne : e ≠ d + Finsupp.single α 1 := fun h => by
        have := congrArg (fun f : Index →₀ ℕ => f α) h; simp [h0] at this
      simp [h0, hne]
    · have hiff : e - Finsupp.single α 1 = d ↔ e = d + Finsupp.single α 1 := by
        constructor
        · intro h; ext β; have hβ := congrArg (fun f : Index →₀ ℕ => f β) h
          by_cases hβα : β = α
          · subst hβα; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hβ ⊢; omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, p59_finsupp_single_one_ne α β hβα,
              tsub_zero, add_zero] at hβ ⊢; exact hβ
        · intro h; rw [h]; ext β
          by_cases hβα : β = α
          · subst hβα; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, p59_finsupp_single_one_ne α β hβα,
              add_zero, tsub_zero]
      by_cases he : e = d + Finsupp.single α 1
      · have hsub : e - Finsupp.single α 1 = d := hiff.mpr he
        have hea : e α = d α + 1 := by rw [he]; simp
        rw [hsub, hea, he]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · have hsub : e - Finsupp.single α 1 ≠ d := fun h => he (hiff.mp h)
        simp [he, hsub]
  | add P Q ihP ihQ => rw [map_add, p59_d5_coeff_add, p59_d5_coeff_add, ihP, ihQ]; ring

private theorem p59_wRayD_coeff_eq (k : Index → ℂ) (P : D5Poly) (d : Index →₀ ℕ) :
    (wRayD k P).coeff d =
      ∑ α : Index, k α * (((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1)) := by
  change (∑ α : Index, k α • pderiv α P).coeff d = _
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul, p59_pderiv_coeff_eq]

private theorem p59_wSliceI_coeff_eq (a : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (wSliceI a P).coeff d =
      if d a = 0 then 0 else ((d a : ℂ)⁻¹) * P.coeff (d - Finsupp.single a 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : wSliceI a (monomial e c) =
        (((e a : ℂ) + 1)⁻¹) • monomial (e + Finsupp.single a 1) c := by
      unfold wSliceI
      change (Finsupp.lsum ℂ fun f : Index →₀ ℕ =>
        (((f a : ℂ) + 1)⁻¹) • monomial (f + Finsupp.single a 1)) (Finsupp.single e c) = _
      rw [Finsupp.lsum_single]; rfl
    rw [hmon, coeff_smul, coeff_monomial, coeff_monomial, smul_eq_mul]
    by_cases hda : d a = 0
    · have hne : e + Finsupp.single a 1 ≠ d := fun h => by
        have := congrArg (fun f : Index →₀ ℕ => f a) h; simp [hda] at this
      simp [hda, hne]
    · have hiff : e + Finsupp.single a 1 = d ↔ e = d - Finsupp.single a 1 := by
        constructor
        · intro h; rw [← h]; ext β
          by_cases hβa : β = a
          · subst hβa; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, p59_finsupp_single_one_ne a β hβa,
              add_zero, tsub_zero]
        · intro h; rw [h]; ext β
          by_cases hβa : β = a
          · subst hβa; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, p59_finsupp_single_one_ne a β hβa,
              tsub_zero, add_zero]
      by_cases he : e = d - Finsupp.single a 1
      · have hadd : e + Finsupp.single a 1 = d := hiff.mpr he
        have hea : (e a : ℂ) + 1 = (d a : ℂ) := by
          have : e a + 1 = d a := by rw [← hadd]; simp
          exact_mod_cast this
        rw [hadd, hea, he]; simp only [hda, ↓reduceIte]
      · have hadd : e + Finsupp.single a 1 ≠ d := fun h => he (hiff.mp h)
        simp [hda, hadd, he]
  | add P Q ihP ihQ => rw [map_add, p59_d5_coeff_add, p59_d5_coeff_add, ihP, ihQ]; split_ifs <;> ring

private theorem p59_wShear_hom {m : ℕ} (a : Index) (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wShear a k P ∈ d5Hom m := by
  have heq : P = ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
      P.coeff e • monomial e 1 := by
    ext d; rw [coeff_sum]
    by_cases hd : d.degree = m
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [coeff_monomial, hed]
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd) hnot
    · rw [hP.coeff_eq_zero hd]; symm
      refine Finset.sum_eq_zero fun e he => ?_
      have hed : e ≠ d := fun h => hd (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he)
      simp [coeff_monomial, hed]
  rw [heq, map_sum]
  refine (d5Hom m).sum_mem fun e he => ?_
  rw [map_smul]; refine (d5Hom m).smul_mem _ ?_
  have hmon : monomial e (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ e α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_prod]
  have hdeg : ∑ α : Index, e α = m := by
    rw [← p59_finsupp_degree_eq_sum e]
    exact (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
  rw [← hdeg]
  have hlin : ∀ α : Index, (wShear a k (X α : D5Poly)) ∈ d5Hom 1 := fun α => by
    simp only [wShear, aeval_X]
    split_ifs
    · exact isHomogeneous_X ℂ a
    · exact (isHomogeneous_X ℂ α).add
        (by simpa [zero_add] using (isHomogeneous_C _ (k α)).mul (isHomogeneous_X ℂ a))
  have hprod_hom : ∀ (s : Finset Index),
      (∏ α ∈ s, (wShear a k (X α : D5Poly)) ^ e α) ∈ d5Hom (∑ α ∈ s, e α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact isHomogeneous_one Index ℂ
    | @insert α s hα ih =>
      rw [Finset.prod_insert hα, Finset.sum_insert hα]
      have hpow : (wShear a k (X α : D5Poly)) ^ e α ∈ d5Hom (e α) := by
        change ((wShear a k (X α : D5Poly)) ^ e α).IsHomogeneous (e α)
        simpa [one_mul] using (hlin α).pow (e α)
      exact hpow.mul ih
  simpa only [map_pow] using hprod_hom Finset.univ

private theorem p59_wSliceI_hom {m : ℕ} (a : Index) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wSliceI a P ∈ d5Hom (m + 1) := by
  intro d hd
  rw [p59_wSliceI_coeff_eq] at hd
  split_ifs at hd with hda
  · exact absurd rfl hd
  · have hdeg : (d - Finsupp.single a 1).degree = m :=
      p59_finsupp_weight_one_eq_degree _ ▸ hP (right_ne_zero_of_mul hd)
    have hd_deg : d.degree = (d - Finsupp.single a 1).degree + 1 := by
      rw [p59_finsupp_degree_eq_sum d, p59_finsupp_degree_eq_sum (d - Finsupp.single a 1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ β ∈ Finset.univ.erase a, d β =
          ∑ β ∈ Finset.univ.erase a, ((d - Finsupp.single a 1 : Index →₀ ℕ) β) :=
        Finset.sum_congr rfl fun β hβ => by
          simp only [Finsupp.tsub_apply, p59_finsupp_single_one_ne a β (Finset.ne_of_mem_erase hβ), tsub_zero]
      rw [hrest]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [p59_finsupp_weight_one_eq_degree]; omega

private theorem p59_wRayD_hom {m : ℕ} (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom (m + 1)) :
    wRayD k P ∈ d5Hom m := by
  intro d hd
  rw [p59_wRayD_coeff_eq] at hd
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hdeg : (d + Finsupp.single α 1).degree = m + 1 :=
    p59_finsupp_weight_one_eq_degree _ ▸ hP (right_ne_zero_of_mul (right_ne_zero_of_mul hα))
  have hadd : (d + Finsupp.single α 1).degree = d.degree + 1 := by
    rw [p59_finsupp_degree_eq_sum d, p59_finsupp_degree_eq_sum (d + Finsupp.single α 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have hrest : ∑ β ∈ Finset.univ.erase α, ((d + Finsupp.single α 1 : Index →₀ ℕ) β) =
        ∑ β ∈ Finset.univ.erase α, d β :=
      Finset.sum_congr rfl fun β hβ => by
        simp only [Finsupp.add_apply, p59_finsupp_single_one_ne α β (Finset.ne_of_mem_erase hβ), add_zero]
    rw [hrest]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  rw [p59_finsupp_weight_one_eq_degree]; omega

private theorem p59_poly_aeval_hom_coeff_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {m : ℕ} {P : E → D5Poly} {g : E → Index → D5Poly}
    (hP_hom : ∀ x ∈ U, P x ∈ d5Hom m)
    (hP_diff : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hg_diff : ∀ α e, DifferentiableOn ℂ (fun x => (g x α).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (aeval (g x) (P x)).coeff e) U := by
  intro e
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hfun : DifferentiableOn ℂ (fun x => ∑ d ∈ S, (P x).coeff d *
      (∏ α : Index, g x α ^ d α).coeff e) U :=
    DifferentiableOn.fun_sum fun d _ => (hP_diff d).mul
      (p59_poly_coeff_diff_finset_prod Finset.univ (fun α _ => p59_poly_coeff_diff_pow (hg_diff α) (d α)) e)
  refine hfun.congr fun x hx => ?_
  have hPx : P x = ∑ d ∈ S, (P x).coeff d • monomial d (1 : ℂ) := by
    ext d'; rw [coeff_sum]
    by_cases hd' : d'.degree = m
    · rw [Finset.sum_eq_single d']
      · simp
      · intro d _ hdd'; simp [coeff_monomial, hdd']
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd') hnot
    · rw [(hP_hom x hx).coeff_eq_zero hd']; symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ d' := fun h =>
        hd' (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp hd)
      simp [coeff_monomial, hne]
  conv_lhs => rw [hPx]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hmon : monomial d (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ d α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [map_smul, coeff_smul, smul_eq_mul, hmon, map_prod]
  simp only [map_pow, aeval_X]

private theorem p59_wNullFrame_differentiable (σ : P1P1Chart) (α : Index) :
    Differentiable ℂ (fun p : ℂ × ℂ => wNullFrame σ p α) := by
  have hspin : ∀ (s : Bool) (i : Fin 2) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => wSpin s (f p) i) := fun s i f hf => by
    unfold wSpin
    split_ifs
    · exact differentiable_const 1
    · exact hf
  exact (hspin σ.1 α.1 Prod.fst differentiable_fst).mul
    (hspin σ.2 α.2 Prod.snd differentiable_snd)

private theorem p59_contactPolynomialLift_coeff_diff {r : ℝ} {n : ℕ} {b : WChart0}
    (hb : WScalar0 r n b) (σ : P1P1Chart) (e : Index →₀ ℕ) :
    DifferentiableOn ℂ (fun p => (contactPolynomialLift n b σ p).coeff e) (p1p1ChartDomain r) := by
  let U := p1p1ChartDomain r
  let a := wPivot σ
  let k : ℂ × ℂ → Index → ℂ := fun p => wNullFrame σ p
  have hk_diff : ∀ α, DifferentiableOn ℂ (fun p => k p α) U := fun α =>
    (p59_wNullFrame_differentiable σ α).differentiableOn
  have hshear_g : ∀ (s : ℂ), ∀ α d, DifferentiableOn ℂ (fun p =>
      ((if α = a then (X a : D5Poly) else X α + C (s * k p α) * X a)).coeff d) U := by
    intro s α d
    split_ifs
    · exact differentiableOn_const _
    · refine p59_poly_coeff_diff_add (fun _ => differentiableOn_const _)
        (p59_poly_coeff_diff_mul (fun e' => ?_) (fun _ => differentiableOn_const _)) d
      by_cases he0 : e' = 0
      · subst he0; simpa only [coeff_zero_C] using (hk_diff α).const_mul s
      · simp only [coeff_C, Ne.symm he0, ↓reduceIte]; exact differentiableOn_const (0 : ℂ)
  have h1_hom : ∀ p ∈ U, wShear a (k p) (b σ p) ∈ d5Hom n := fun p hp =>
    p59_wShear_hom a (k p) (hb.2 σ p hp)
  have h1_diff : ∀ d, DifferentiableOn ℂ (fun p => (wShear a (k p) (b σ p)).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff (fun p hp => hb.2 σ p hp) (fun d => hb.1 d σ)
      (by simpa [one_mul] using hshear_g 1)
  have h2_hom : ∀ p ∈ U, wSliceI a (wShear a (k p) (b σ p)) ∈ d5Hom (n + 1) := fun p hp =>
    p59_wSliceI_hom a (h1_hom p hp)
  have h2_diff : ∀ d, DifferentiableOn ℂ (fun p => (wSliceI a (wShear a (k p) (b σ p))).coeff d) U := by
    intro d
    have heq : (fun p => (wSliceI a (wShear a (k p) (b σ p))).coeff d) =
        fun p => if d a = 0 then 0 else ((d a : ℂ)⁻¹) * (wShear a (k p) (b σ p)).coeff (d - Finsupp.single a 1) :=
      funext fun p => p59_wSliceI_coeff_eq a _ d
    rw [heq]
    by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h1_diff _).const_mul ((d a : ℂ)⁻¹)
  have h3_hom : ∀ p ∈ U, wSliceI a (wSliceI a (wShear a (k p) (b σ p))) ∈ d5Hom (n + 2) :=
    fun p hp => p59_wSliceI_hom a (h2_hom p hp)
  have h3_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (wSliceI a (wSliceI a (wShear a (k p) (b σ p)))).coeff d) U := by
    intro d
    have heq : (fun p => (wSliceI a (wSliceI a (wShear a (k p) (b σ p)))).coeff d) =
        fun p => if d a = 0 then 0 else
          ((d a : ℂ)⁻¹) * (wSliceI a (wShear a (k p) (b σ p))).coeff (d - Finsupp.single a 1) :=
      funext fun p => p59_wSliceI_coeff_eq a _ d
    rw [heq]
    by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h2_diff _).const_mul ((d a : ℂ)⁻¹)
  have h4_hom : ∀ p ∈ U, wRayI2 a (k p) (b σ p) ∈ d5Hom (n + 2) := fun p hp =>
    p59_wShear_hom a (-k p) (h3_hom p hp)
  have h4_diff : ∀ d, DifferentiableOn ℂ (fun p => (wRayI2 a (k p) (b σ p)).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff h3_hom h3_diff (fun α d => by
      have hneg := hshear_g (-1) α d
      simpa only [Pi.neg_apply, neg_one_mul] using hneg)
  have h5_hom : ∀ p ∈ U, wRayD (k p) (wRayI2 a (k p) (b σ p)) ∈ d5Hom (n + 1) := fun p hp =>
    p59_wRayD_hom (k p) (h4_hom p hp)
  have h5_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (wRayD (k p) (wRayI2 a (k p) (b σ p))).coeff d) U := fun d => by
    simp_rw [p59_wRayD_coeff_eq]
    exact DifferentiableOn.fun_sum fun α _ => (hk_diff α).mul ((h4_diff _).const_mul ((d α : ℂ) + 1))
  have hret_g : ∀ α d, DifferentiableOn ℂ
      (fun p => ((X α : D5Poly) - k p α • X a).coeff d) U := fun α d =>
    p59_poly_coeff_diff_sub (fun _ => differentiableOn_const _)
      (p59_poly_coeff_diff_smul (hk_diff α) (fun _ => differentiableOn_const _)) d
  have h6_diff : ∀ d, DifferentiableOn ℂ
      (fun p => (c1ReturnToSlice (k p) (X a) (wRayD (k p) (wRayI2 a (k p) (b σ p)))).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff h5_hom h5_diff hret_g
  exact p59_poly_coeff_diff_smul (differentiableOn_const ((n : ℂ) + 1))
    (p59_poly_coeff_diff_sub h5_diff h6_diff) e

private theorem p59_p1p1Coord_differentiableOn {r : ℝ} (hr : 1 < r) (σ τ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Coord σ τ) (p1p1Overlap r σ τ) := by
  have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
  refine DifferentiableOn.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableOn_fst
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableOn_fst.inv fun p hp => norm_pos_iff.mp (hpos.trans (hp.1.2 h))
  · by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableOn_snd
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableOn_snd.inv fun p hp => norm_pos_iff.mp (hpos.trans (hp.2.2 h))

private theorem p59_p1p1Mult_one_differentiable (σ τ : P1P1Chart) :
    Differentiable ℂ (p1p1Mult 1 1 σ τ) := by
  have fac : ∀ (a b : Bool) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => p1FactorMult 1 a b (f p)) := fun a b f hf => by
    by_cases h : a = b
    · simp [p1FactorMult, h]
    · simp [p1FactorMult, h]; exact hf
  exact (fac σ.1 τ.1 Prod.fst differentiable_fst).mul (fac σ.2 τ.2 Prod.snd differentiable_snd)

private theorem p59_repairDegree_holo
    (hFirst : T_5_contact_repair_polynomial_first_spec)
    (hSecond : T_5_contact_repair_polynomial_second_spec)
    (hSer : T_5_ft13_repair_series_v1)
    (n : ℕ) {r s R : ℝ} (h1 : 1 < r) (h2 : r < s) (h3 : s < R)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (hco : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (hcoc : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (hhom : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n + 1))
    (hray : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) :
    ∀ e, IsP1P1Cochain1 r (fun i j z => (ft13RepairDegree n r s D i j z).coeff e) := by
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hs0 : 0 < s := hr0.trans h2
  obtain ⟨ha_co, ha_hom, ha_cob⟩ := hFirst (n + 1) s R (h1.trans h2) h3 D hco hcoc hhom
  obtain ⟨hb_sc, _⟩ := hSecond n s r h1 h2 (contactRepairPolynomialFirst (n + 1) s D)
    ha_co (fun i j z _ => ha_hom i j z) (fun i j k z hz => by
      rw [← ha_cob i j k z hz]
      exact hray i j k z ⟨⟨hz.1.1.trans_le h3.le, fun hc => (inv_anti₀ hs0 h3.le).trans_lt (hz.1.2 hc)⟩,
        ⟨hz.2.1.trans_le h3.le, fun hc => (inv_anti₀ hs0 h3.le).trans_lt (hz.2.2 hc)⟩⟩)
  intro e i j
  exact p59_poly_coeff_diff_sub
    (fun d => (ha_co d i j).mono fun _ hz => hSer.2.2.2.1 hr0 h2.le hz)
    (p59_poly_coeff_diff_sub
      (p59_poly_coeff_diff_smul (p59_p1p1Mult_one_differentiable i j).differentiableOn
        (fun d => (p59_contactPolynomialLift_coeff_diff hb_sc j d).comp
          (p59_p1p1Coord_differentiableOn h1 i j) fun z hz => by
            have hsw := hSer.2.2.1 hr0 hz
            exact ⟨⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩))
      (fun d => (p59_contactPolynomialLift_coeff_diff hb_sc i d).mono fun _ hz =>
        ⟨⟨hz.1.1, False.elim⟩, ⟨hz.2.1, False.elim⟩⟩)) e

private theorem p59_cutPoint_mem_ideal (hId : T_5_ideal_calculus)
    {U : Set P9Pt} (hU : IsOpen U) (σ : P1P1Chart) (α : Index) :
    (fun w => ft13CutPoint σ w α) ∈ k5Ideal U 1 := by
  obtain ⟨c0, _, addSub, mul, gen, _, _, _, _, congr, _, _⟩ := hId 5 k5NormalIdx U hU
  have x0 := gen 0 (by decide : (0 : Fin 5) ∈ k5NormalIdx)
  have x1 := gen 1 (by decide : (1 : Fin 5) ∈ k5NormalIdx)
  have x3 := gen 3 (by decide : (3 : Fin 5) ∈ k5NormalIdx)
  have an4 : AnalyticOnNhd ℂ (fun w : P9Pt => w 4) U :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).analyticOnNhd U
  have h043 : (fun w : P9Pt => w 0 + w 4 * w 3) ∈ k5Ideal U 1 :=
    congr 1 _ _ (addSub 1 _ _ x0 (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 an4) x3)).1 fun _ _ => rfl
  have hsmul : ∀ (c : ℂ) {f : P9Pt → ℂ}, f ∈ k5Ideal U 1 → (fun w => c * f w) ∈ k5Ideal U 1 :=
    fun c {_} hf => congr 1 _ _ (zero_add 1 ▸ mul 0 1 _ _ ((c0 _).2 (analyticOnNhd_const (v := c))) hf)
      fun _ _ => rfl
  have hzero : (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal U 1 := p59_ideal_zero_d2 hU 1
  have hneg3 : (fun w : P9Pt => -w 3) ∈ k5Ideal U 1 :=
    congr 1 _ _ (hsmul (-1) x3) fun _ _ => by ring
  have hamb : ∀ d : Index, (fun w => ft13AmbientLabel σ w d) ∈ k5Ideal U 1 := fun d => by
    by_cases h1 : d.1 = (if σ.1 then 1 else 0)
    · by_cases h2 : d.2 = (if σ.2 then 1 else 0)
      · exact congr 1 _ _ h043 fun w _ => by simp only [ft13AmbientLabel, h1, h2, ↓reduceIte]
      · exact congr 1 _ _ hneg3 fun w _ => by simp only [ft13AmbientLabel, h1, h2, ↓reduceIte]
    · by_cases h2 : d.2 = (if σ.2 then 1 else 0)
      · exact congr 1 _ _ x1 fun w _ => by simp only [ft13AmbientLabel, h1, h2, ↓reduceIte]
      · exact congr 1 _ _ hzero fun w _ => by simp only [ft13AmbientLabel, h1, h2, ↓reduceIte]
  exact congr 1 _ _ (hsmul (if α.1 = α.2 then (1 : ℂ) else -1) (hamb (α.1 + 1, α.2 + 1)))
    fun _ _ => rfl

private theorem p59_repair_tube_filtration
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus) (hFlat : T_5_ft13_flat_normal_v1)
    (hDeg : T_5_ft13_repair_degree_bounds_v1) (hSer : T_5_ft13_repair_series_v1)
    (hFirst : T_5_contact_repair_polynomial_first_spec)
    (hSecond : T_5_contact_repair_polynomial_second_spec)
    (hOsg : T_holo_osgood)
    {P : GenerationPresentation} (hP : IsP59RepairPresentation P)
    {r s R₀ δ : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ) :
    ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
      ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
      ∀ (d : ℕ) (r₁ r₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
        (∀ i j k, DifferentiableOn ℂ (r₁ i j k) (ft13TripleTube δ R₀ i j k)) →
        (∀ i j k, DifferentiableOn ℂ (r₂ i j k) (ft13TripleTube δ R₀ i j k)) →
        (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₁ i j k w‖ ≤ M₁) →
        (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₂ i j k w‖ ≤ M₂) →
        ft13IsK5CocycleOn δ R₀ r₁ → ft13IsK5CocycleOn δ R₀ r₂ →
        (∀ i j k, (fun z => r₁ i j k z - r₂ i j k z) ∈
          k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)) →
        ∀ i j, (fun z => P.repair r₁ i j z - P.repair r₂ i j z) ∈
          k5Ideal (ft13OverlapTube δ'' r j i) (d + 1) := by
  obtain ⟨δ'', C_bd, hδ'', hδ''_le, _, hRep⟩ := hP.2.2.2.2.2.2 hr hrs hsR hδ
  refine ⟨δ'', hδ'', hδ''_le, ?_⟩
  intro M₁ M₂ hM₁ hM₂ d r₁ r₂ hd₁ hd₂ hb₁ hb₂ hc₁ hc₂ hdiff i j
  let h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ := fun a b c z => r₁ a b c z - r₂ a b c z
  have hlin : P.repair h = fun a b z => P.repair r₁ a b z - P.repair r₂ a b z := by
    have hcomb := hP.2.1.2.2.1 r₁ r₂ (-1 : ℂ)
    have heq : r₁ + (-1 : ℂ) • r₂ = h := by
      funext a b c z; simp [h]; ring
    rw [heq] at hcomb
    rw [hcomb]
    funext a b z; simp; ring
  have hhd : ∀ a b c, DifferentiableOn ℂ (h a b c) (ft13TripleTube δ R₀ a b c) :=
    fun a b c => (hd₁ a b c).sub (hd₂ a b c)
  have hhb : ∀ a b c, ∀ w ∈ ft13TripleTube δ R₀ a b c, ‖h a b c w‖ ≤ M₁ + M₂ := fun a b c w hw =>
    (norm_sub_le _ _).trans (add_le_add (hb₁ a b c w hw) (hb₂ a b c w hw))
  have hhc : ft13IsK5CocycleOn δ R₀ h := by
    intro a b c l z h1 h2 h3 t1 t2 t3 t4
    have e1 := hc₁ a b c l z h1 h2 h3 t1 t2 t3 t4
    have e2 := hc₂ a b c l z h1 h2 h3 t1 t2 t3 t4
    change (r₁ b c l _ - r₂ b c l _) - (r₁ a c l _ - r₂ a c l _) +
        (r₁ a b l _ - r₂ a b l _) - k5Multiplier c l _ * (r₁ a b c _ - r₂ a b c _) = 0
    linear_combination e1 - e2
  have hR₀ : 1 < R₀ := (hr.trans hrs).trans hsR
  have hU_open : IsOpen (ft13OverlapTube δ'' r j i) := hSer.1 δ'' r j i
  have hSpec := (hRep (add_nonneg hM₁ hM₂) hhd hhb hhc).1 i j
  have hEqRaw : EqOn (ft13RepairRaw r s h i j)
      (fun z => P.repair r₁ i j z - P.repair r₂ i j z) (ft13OverlapTube δ'' r j i) := by
    intro w hw
    have h1 := (hSpec w hw).1
    have h2 : P.repair h i j w = P.repair r₁ i j w - P.repair r₂ i j w :=
      congrFun (congrFun (congrFun hlin i) j) w
    exact h1.symm.trans h2
  refine (hId 5 k5NormalIdx _ hU_open).2.2.2.2.2.2.2.2.2.1 (d + 1) _ _ ?_ hEqRaw
  let term : ℕ → P9Pt → ℂ := fun n w =>
    ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w
  have hterm_mem : ∀ n : ℕ, term n ∈ k5Ideal (ft13OverlapTube δ'' r j i) (d + 1) := by
    intro n
    let ρ : ℝ := δ / (2 * (1 + R₀))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρ_lt : (1 + R₀) * ρ < δ := by
      dsimp [ρ]; have hden : (1 + R₀) ≠ 0 := by positivity
      have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hden]
      linarith
    have hprops := hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hR₀ hρ hρ_lt
      (add_nonneg hM₁ hM₂) hhd hhb (n + 3)
    have hcoc := hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hδ hR₀ hhd hhc (n + 3)
    have hspecD := hDeg.1 (n + 2) r s R₀ hr hrs hsR (ft13NormalPart (n + 3) h) hprops.1 hcoc
      (fun _ _ _ _ _ => hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _) hprops.2.2
    by_cases hlow : n + 3 < d + 1
    · have hnp0 : ∀ σ τ υ q, q ∈ p1p1Overlap3 R₀ σ τ υ →
          ft13NormalPart (n + 3) h σ τ υ q = 0 :=
        fun σ τ υ q hq => hCalc.2.2.1 hδ hR₀ (add_nonneg hM₁ hM₂) (d + 1) hhd hhb hdiff σ τ υ hq hlow
      obtain ⟨_, _, _, _, hBd0⟩ := hDeg.2.2.2.2 r s R₀ hr hrs hsR
      have hterm0 : EqOn (fun _ : P9Pt => (0 : ℂ)) (term n) (ft13OverlapTube δ'' r j i) := by
        intro w hw
        have hq : p1p1Coord j.swap i.swap (w 2, w 4) ∈ p1p1Overlap r i.swap j.swap :=
          hSer.2.2.1 (zero_lt_one.trans hr) hw.2
        let y := ft13CutPoint j.swap w
        let scale : ℝ := ‖y‖ + 1
        have hscale : 0 < scale := by dsimp [scale]; positivity
        have hy_unit : ‖((scale : ℂ)⁻¹) • y‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hscale.le,
            inv_mul_le_iff₀ hscale]
          dsimp [scale]; linarith
        have hev0 : eval (((scale : ℂ)⁻¹) • y)
            (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
              (p1p1Coord j.swap i.swap (w 2, w 4))) = 0 := by
          have hle := hBd0 (n + 2) (ft13NormalPart (n + 3) h) 0 le_rfl
            (fun e a b c z hz => by rw [hnp0 a b c z hz]; simp)
            i.swap j.swap _ hq _ hy_unit
          rw [mul_zero] at hle
          exact norm_le_zero_iff.mp hle
        have hhom : ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
            (p1p1Coord j.swap i.swap (w 2, w 4)) ∈ d5Hom (n + 3) :=
          (hspecD.1 i.swap j.swap _ hq).1
        have hev_smul : eval (((scale : ℂ)⁻¹) • y)
            (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
              (p1p1Coord j.swap i.swap (w 2, w 4))) =
            ((scale : ℂ)⁻¹) ^ (n + 3) * eval y
              (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
                (p1p1Coord j.swap i.swap (w 2, w 4))) := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          have hdeg : ∑ α : Index, e α = n + 3 := by
            have hwt : (Finsupp.weight (R := ℕ) 1) e = n + 3 :=
              (show (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
                (p1p1Coord j.swap i.swap (w 2, w 4))).IsHomogeneous (n + 3) from hhom)
                (MvPolynomial.mem_support_iff.mp he)
            rw [p59_finsupp_weight_one_eq_degree, p59_finsupp_degree_eq_sum] at hwt
            exact hwt
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, hdeg]
          ring
        rw [hev_smul] at hev0
        have hevy : eval y (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
            (p1p1Coord j.swap i.swap (w 2, w 4))) = 0 :=
          (mul_eq_zero.mp hev0).resolve_left
            (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hscale.ne')))
        change 0 = (k5Multiplier j i w)⁻¹ * eval y _
        rw [hevy, mul_zero]
      exact (hId 5 k5NormalIdx _ hU_open).2.2.2.2.2.2.2.2.2.1 (d + 1) _ _
        (p59_ideal_zero_d2 hU_open (d + 1)) hterm0
    · have hle : d + 1 ≤ n + 3 := not_lt.mp hlow
      have hS_holo := p59_repairDegree_holo hFirst hSecond hSer (n + 2) hr hrs hsR
        (ft13NormalPart (n + 3) h) hprops.1 hcoc
        (fun _ _ _ _ _ => hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _) hprops.2.2
      have hq_diff : DifferentiableOn ℂ (fun w : P9Pt => p1p1Coord j.swap i.swap (w 2, w 4))
          (ft13OverlapTube δ'' r j i) :=
        (p59_p1p1Coord_differentiableOn hr j.swap i.swap).comp
          ((differentiable_apply 2).prodMk (differentiable_apply 4)).differentiableOn
          fun _ hw => hw.2
      have hq_maps : MapsTo (fun w : P9Pt => p1p1Coord j.swap i.swap (w 2, w 4))
          (ft13OverlapTube δ'' r j i) (p1p1Overlap r i.swap j.swap) :=
        fun _ hw => hSer.2.2.1 (zero_lt_one.trans hr) hw.2
      have hPan : ∀ e : Index →₀ ℕ, AnalyticOnNhd ℂ (fun w : P9Pt =>
          (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
            (p1p1Coord j.swap i.swap (w 2, w 4))).coeff e) (ft13OverlapTube δ'' r j i) := fun e =>
        hOsg P9Pt (ft13OverlapTube δ'' r j i) _ hU_open
          ((hS_holo e i.swap j.swap).comp hq_diff hq_maps)
      have hPhom : ∀ w ∈ ft13OverlapTube δ'' r j i,
          ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
            (p1p1Coord j.swap i.swap (w 2, w 4)) ∈ d5Hom (n + 3) :=
        fun w hw => (hspecD.1 i.swap j.swap _ (hq_maps hw)).1
      have heval_mem : (fun w : P9Pt => eval (ft13CutPoint j.swap w)
          (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h) i.swap j.swap
            (p1p1Coord j.swap i.swap (w 2, w 4)))) ∈ k5Ideal (ft13OverlapTube δ'' r j i) (n + 3) :=
        hCalc.2.2.2.1 (ft13OverlapTube δ'' r j i) hU_open (n + 3) _ (ft13CutPoint j.swap)
          hPhom hPan (fun α => p59_cutPoint_mem_ideal hId hU_open j.swap α)
      have hmult_an : AnalyticOnNhd ℂ (fun w : P9Pt => (k5Multiplier j i w)⁻¹)
          (ft13OverlapTube δ'' r j i) := by
        have heq : (fun w : P9Pt => (k5Multiplier j i w)⁻¹) =
            fun w => p1p1Mult 1 1 j.swap i.swap (w 2, w 4) :=
          funext fun w => hFlat.2.2.2.2.2.2.1 j i w
        rw [heq]
        exact hOsg P9Pt (ft13OverlapTube δ'' r j i) _ hU_open
          ((p59_p1p1Mult_one_differentiable j.swap i.swap).comp
            ((differentiable_apply 2).prodMk (differentiable_apply 4))).differentiableOn
      obtain ⟨c0, _, _, mul, _, _, _, _, _, congr, _, _⟩ := hId 5 k5NormalIdx _ hU_open
      have hterm_high : term n ∈ k5Ideal (ft13OverlapTube δ'' r j i) (n + 3) :=
        congr (n + 3) _ _ (zero_add (n + 3) ▸ mul 0 (n + 3) _ _ ((c0 _).2 hmult_an) heval_mem)
          fun _ _ => rfl
      exact hCalc.2.2.2.2.1 5 k5NormalIdx (ft13OverlapTube δ'' r j i) hU_open (term n) hle hterm_high
  refine hCalc.2.1 5 k5NormalIdx (ft13OverlapTube δ'' r j i) hU_open (d + 1) term hterm_mem ?_
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
  refine ⟨ε, hε, hball, fun n => C_bd * (M₁ + M₂) * (1 / 2 : ℝ) ^ n,
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _, ?_⟩
  intro n y hy
  exact (hSpec y (hball hy)).2 n


private theorem p59_moorePenroseTypeZero.{u} (moorePenrose : T_c_1_ray_moore_penrose.{u}) : T_c_1_ray_moore_penrose.{0} := by
  intro lower
  refine ⟨(moorePenrose lower).1, ?_, (moorePenrose lower).2.2⟩
  intro m X _ k a ka hk b hb e
  have down : Continuous (ULift.down : ULift.{u} X → X) := continuous_uliftDown
  have up : Continuous (ULift.up : X → ULift.{u} X) := continuous_uliftUp
  have lifted := (moorePenrose lower).2.1 m
    (fun q : ULift.{u} X => k q.down) a (fun q => ka q.down)
    (fun i => (hk i).comp down) (fun q => b q.down) (fun j => (hb j).comp down) e
  exact lifted.comp up

theorem S_5_9_repair_lift_filtration_v1_v2
    (h_1 : T_5_9_normal_ideal_jet_calculus_v1)
    (h_2 : T_5_ideal_calculus)
    (h_3 : T_5_ft13_flat_normal_v1)
    (h_4 : T_5_ft13_repair_degree_bounds_v1)
    (h_5 : T_5_ft13_repair_series_v1)
    (h_6 : T_5_contact_repair_polynomial_first_spec)
    (h_7 : T_5_contact_repair_polynomial_second_spec)
    (h_8 : T_c_1_local_primitive)
    (h_9 : T_c_1_ray_moore_penrose)
    (h_10 : T_5_flat_charts_contact)
    (h_11 : T_5_flat_charts_cocycle)
    (h_12 : T_holo_osgood) :
    T_5_9_repair_lift_filtration_v1 := by
  intro P hP
  refine ⟨fun m hm h i j U hU hAn =>
      p59_liftCorrection_mem_ideal h_1 h_2 h_8 (p59_moorePenroseTypeZero h_9) h_10 h_11 h_12 hP m hm h i j U hU hAn,
    fun hr hrs hsR hδ =>
      p59_repair_tube_filtration h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_12 hP hr hrs hsR hδ⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
