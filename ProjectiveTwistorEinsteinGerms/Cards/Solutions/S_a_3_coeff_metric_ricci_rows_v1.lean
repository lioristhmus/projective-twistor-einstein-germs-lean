module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_metric_ricci_rows
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_ricci_contraction_step
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature FormalNormalMetric

/-- The constant complex matrix, row by row, in the unit-jet basis. -/
theorem S_a_3_coeff_metric_ricci_rows_v1.expand (r : ℕ) (J : HighestCurvature.Jet r)
    (row : Row r) :
    coefficientMap r J row =
      ∑ w : CoeffJetSlot r, coefficientMap r (unitJet r w) row *
        J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 := by
  have hJ : J = ∑ w : CoeffJetSlot r,
      (J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) • unitJet r w := by
    funext v a b c d
    simp [unitJet, Finset.sum_apply]
  conv_lhs => rw [hJ]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The Ricci row of the base-changed matrix is the contraction with `η⁻¹`. -/
theorem S_a_3_coeff_metric_ricci_rows_v1.ricci_row {R : Type} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (J : CoeffJet R r) (v : Fin r → Index) (b c : Index) :
    coefficientMapOver r J (.inr (.inl (v, b, c))) =
      ∑ a : Index, ∑ d : Index, algebraMap ℂ R (metricInverse a d) * J v a b c d := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp ?_
  intro f
  rw [map_sub, sub_eq_zero]
  let K : HighestCurvature.Jet r := fun v a b c d => f (J v a b c d)
  have hrow : f (coefficientMapOver r J (.inr (.inl (v, b, c)))) =
      coefficientMap r K (.inr (.inl (v, b, c))) := by
    rw [S_a_3_coeff_metric_ricci_rows_v1.expand]
    simp only [K, coefficientMapOver, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hrow, coefficientMap_ricci]
  simp only [K, OrderZeroCurvature.ricci, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The origin family at the word `List.ofFn u`. -/
theorem S_a_3_coeff_metric_ricci_rows_v1.origin_ofFn {R : Type} [CommRing R] [Algebra ℂ R]
    (g : Metric R) (r : ℕ) (u : Fin r → Index) (a b c d : Index) :
    originRawOver g (List.ofFn u) a b c d = MvPowerSeries.constantCoeff
      (FormalOrderedCovariantJets.curvatureJet g r (Sum.elim u ![a, b, c, d])) := by
  have key : ∀ (w : List Index) (h : w.length = r),
      originRawOver g w a b c d = MvPowerSeries.constantCoeff
        (FormalOrderedCovariantJets.curvatureJet g r
          (Sum.elim (fun i => w.get (Fin.cast h.symm i)) ![a, b, c, d])) := by
    intro w h
    subst h
    rfl
  have hu : (fun i : Fin r => (List.ofFn u).get (Fin.cast List.length_ofFn.symm i)) = u := by
    funext i
    simp
  rw [key (List.ofFn u) List.length_ofFn, hu]

theorem S_a_3_coeff_metric_ricci_rows_v1 (h₁ : T_a_3_coeff_ricci_contraction_step) :
    T_a_3_coeff_metric_ricci_rows := by
  have hstep := h₁
  unfold T_a_3_coeff_ricci_contraction_step at hstep
  unfold T_a_3_coeff_metric_ricci_rows
  intro R _ _ g Λ hg hE U r x
  rcases x with ⟨v, b, c⟩
  have hzero : ∀ (v : Fin 0 → Index) (b c : Index),
      (∑ a : Index, ∑ d : Index, inverse g a d *
        FormalOrderedCovariantJets.curvatureJet g 0 (Sum.elim v ![a, b, c, d])) =
        MvPowerSeries.C Λ * g b c := by
    intro v b c
    rw [← hE b c, FormalParallelRicci.ricci_eq_inverse_full g hg b c]
    rfl
  have hpos : ∀ (n : ℕ) (v : Fin (n + 1) → Index) (b c : Index),
      (∑ a : Index, ∑ d : Index, inverse g a d *
        FormalOrderedCovariantJets.curvatureJet g (n + 1) (Sum.elim v ![a, b, c, d])) = 0 := by
    intro n
    induction n with
    | zero =>
      intro v b c
      rw [← Fin.cons_self_tail v, FormalOrderedCovariantJets.curvatureJet_succ,
        hstep R g hg 0 _ (v 0) (Fin.tail v) b c]
      simp only [hzero, Fin.sum_univ_zero, sub_zero, Derivation.leibniz,
        MvPowerSeries.pderiv_C, smul_eq_mul, mul_zero, add_zero]
      rw [metric_compatibility g hg b (v 0) c, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro m _
      rw [hg.1 m c]
      ring
    | succ n ih =>
      intro v b c
      rw [← Fin.cons_self_tail v, FormalOrderedCovariantJets.curvatureJet_succ,
        hstep R g hg (n + 1) _ (v 0) (Fin.tail v) b c]
      simp only [ih, mul_zero, Finset.sum_const_zero, map_zero, sub_zero]
  have hinv0 : ∀ a d : Index,
      MvPowerSeries.constantCoeff (inverse g a d) = algebraMap ℂ R (metricInverse a d) := by
    intro a d
    have h := congrFun (congrFun (inverse_constantCoeff g hg.2) a) d
    simpa [metricInverseOver] using h
  have hg0 : ∀ b c : Index,
      MvPowerSeries.constantCoeff (g b c) = algebraMap ℂ R (metric b c) := by
    intro b c
    have h := congrFun (congrFun hg.2 b) c
    simpa [metricOver] using h
  have hK : MvPowerSeries.constantCoeff (∑ a : Index, ∑ d : Index, inverse g a d *
      FormalOrderedCovariantJets.curvatureJet g r (Sum.elim v ![a, b, c, d])) =
      if r = 0 then Λ * algebraMap ℂ R (metric b c) else 0 := by
    cases r with
    | zero =>
      rw [hzero v b c]
      simp [hg0]
    | succ n =>
      rw [hpos n v b c]
      simp
  change _ = if r = 0 then Λ * algebraMap ℂ R (metric b c) else 0
  rw [← hK, S_a_3_coeff_metric_ricci_rows_v1.ricci_row]
  simp only [atOrderJetOver, S_a_3_coeff_metric_ricci_rows_v1.origin_ofFn, map_sum, map_mul,
    hinv0]

end ProjectiveTwistorEinsteinGerms.Cards
