module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalTimeCoefficients

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFormalFlow

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalTimeCoefficients
open ActualOriginalLeadingFamily
open scoped BigOperators

theorem normalized_smul (r : ℕ) (c : ℂ) (V : GroupedInput r) :
    normalized r (c • V) = ‖c‖*normalized r V := by
  unfold normalized groupedNorm
  rw [map_smul,norm_smul]
  ring

theorem horizontalTimeCoefficient_congr (a : EuclideanSpace ℂ Index) (T U : ℕ → Family)
    (k r : ℕ) (h : ∀ n, n ≤ k → T n = U n) :
    horizontalTimeCoefficient a T k r = horizontalTimeCoefficient a U k r := by
  classical
  unfold horizontalTimeCoefficient
  rw [h k le_rfl]
  apply congrArg (fun V => leadingAt a r (U k (r+1))+V)
  apply Finset.sum_congr rfl
  intro v _
  exact timeCoefficient_congr _ r a T U k h

theorem scalarCoefficient_congr {d : ℕ} (j : Fin d → ℕ) (f g : ℕ → ℕ → ℝ)
    (k : ℕ) (h : ∀ n, n ≤ k → f n = g n) :
    scalarCoefficient j f k = scalarCoefficient j g k := by
  classical
  apply Finset.sum_congr rfl
  intro ell hell
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (h (ell i) (allocation_le ell hell i)) (j i)

theorem scalarRhs_congr (A : ℝ) (f g : ℕ → ℕ → ℝ) (k r : ℕ)
    (h : ∀ n, n ≤ k → f n = g n) : scalarRhs A f k r = scalarRhs A g k r := by
  classical
  unfold scalarRhs
  rw [h k le_rfl]
  apply congrArg (fun z => A*((r+1 : ℕ) : ℝ)*g k (r+1)+z)
  apply Finset.sum_congr rfl
  intro v _
  rw [scalarCoefficient_congr _ f g k h]

theorem scalarRhs_nonneg (A : ℝ) (hA : 0 ≤ A) (f : ℕ → ℕ → ℝ)
    (hf : ∀ n r, 0 ≤ f n r) (k r : ℕ) : 0 ≤ scalarRhs A f k r := by
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (hf k (r+1))
  · apply Finset.sum_nonneg
    intro v _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg groupedA_pos.le
      (pow_nonneg groupedB_pos.le _)) (Nat.cast_nonneg _)) hA)
      (scalarCoefficient_nonneg _ f k hf)

/-- Actual ordered tensor coefficients,constructed recursively in time for ALL ranks. -/
def tensorCoefficients (a : EuclideanSpace ℂ Index) (X0 : Family) : ℕ → Family
  | 0 => X0
  | k+1 => fun r => (((k+1 : ℕ) : ℂ)⁻¹) • horizontalTimeCoefficient a
      (fun n => if _h : n ≤ k then tensorCoefficients a X0 n else 0) k r
termination_by k => k
decreasing_by omega

/-- The manuscript's nonnegative ordinary-time scalar recurrence,not an input witness. -/
def scalarCoefficients (A M R : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun r => M/R^r
  | k+1 => fun r => scalarRhs A
      (fun n => if _h : n ≤ k then scalarCoefficients A M R n else 0) k r /
        ((k+1 : ℕ) : ℝ)
termination_by k => k
decreasing_by omega

theorem tensorCoefficients_zero (a : EuclideanSpace ℂ Index) (X0 : Family) :
    tensorCoefficients a X0 0 = X0 := by rw [tensorCoefficients]

theorem scalarCoefficients_zero (A M R : ℝ) (r : ℕ) :
    scalarCoefficients A M R 0 r = M/R^r := by rw [scalarCoefficients]

theorem tensorCoefficients_succ (a : EuclideanSpace ℂ Index) (X0 : Family) (k r : ℕ) :
    tensorCoefficients a X0 (k+1) r = (((k+1 : ℕ) : ℂ)⁻¹) •
      horizontalTimeCoefficient a (tensorCoefficients a X0) k r := by
  rw [tensorCoefficients]
  apply congrArg (fun V : GroupedInput r => (((k+1 : ℕ) : ℂ)⁻¹) • V)
  apply horizontalTimeCoefficient_congr
  intro n hn
  simp only [dite_eq_left hn]

theorem scalarCoefficients_succ (A M R : ℝ) (k r : ℕ) :
    scalarCoefficients A M R (k+1) r =
      scalarRhs A (scalarCoefficients A M R) k r / ((k+1 : ℕ) : ℝ) := by
  rw [scalarCoefficients]
  apply congrArg (fun z : ℝ => z/((k+1 : ℕ) : ℝ))
  apply scalarRhs_congr
  intro n hn
  simp only [dite_eq_left hn]

theorem tensorCoefficients_equation (a : EuclideanSpace ℂ Index) (X0 : Family) (k r : ℕ) :
    ((k+1 : ℕ) : ℂ) • tensorCoefficients a X0 (k+1) r =
      horizontalTimeCoefficient a (tensorCoefficients a X0) k r := by
  have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [tensorCoefficients_succ,smul_smul,mul_inv_cancel₀ hk,one_smul]

theorem scalarCoefficients_equation (A M R : ℝ) (k r : ℕ) :
    ((k+1 : ℕ) : ℝ)*scalarCoefficients A M R (k+1) r =
      scalarRhs A (scalarCoefficients A M R) k r := by
  have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [scalarCoefficients_succ]
  field_simp [hk]

theorem scalarCoefficients_nonneg (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∀ k r, 0 ≤ scalarCoefficients A M R k r := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro r
      rw [scalarCoefficients_zero]
      exact div_nonneg hM (pow_nonneg hR _)
    | succ k =>
      intro r
      rw [scalarCoefficients]
      apply div_nonneg
      · apply scalarRhs_nonneg A hA
        intro n q
        split_ifs with hn
        · exact ih n (by omega) q
        · exact le_rfl
      · exact Nat.cast_nonneg _

/-- Initial coefficient domination from the ORIGINAL summable norm,not a supplied bound per rank. -/
theorem initial_normalized_bound (R M : ℝ) (hR : 0 < R) (X0 : Family)
    (hX : SummableFamily R X0) (hM : familyNorm R X0 ≤ M) (r : ℕ) :
    normalized r (X0 r) ≤ M/R^r := by
  have hterm : weight R r*groupedNorm r (X0 r) ≤ familyNorm R X0 :=
    hX.le_tsum r (fun j _ => mul_nonneg (weight_nonneg R hR.le j) (groupedNorm_nonneg j _))
  apply (le_div_iff₀ (pow_pos hR r)).mpr
  calc
    _ = weight R r*groupedNorm r (X0 r) := by unfold normalized weight; ring
    _ ≤ _ := hterm.trans hM

/-- Every original summable input,arbitrary direction bound,and ALL time/rank coefficients. -/
theorem tensorCoefficients_majorized (a : EuclideanSpace ℂ Index) (A M R : ℝ)
    (ha : ‖a‖ ≤ A) (hR : 0 < R) (X0 : Family) (hX : SummableFamily R X0)
    (hM : familyNorm R X0 ≤ M) :
    ∀ k r, normalized r (tensorCoefficients a X0 k r) ≤ scalarCoefficients A M R k r := by
  have hM0 : 0 ≤ M := (tsum_nonneg (fun j => mul_nonneg (weight_nonneg R hR.le j)
    (groupedNorm_nonneg j (X0 j)))).trans hM
  have hf := scalarCoefficients_nonneg A M R ((norm_nonneg a).trans ha) hM0 hR.le
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro r
      rw [tensorCoefficients_zero,scalarCoefficients_zero]
      exact initial_normalized_bound R M hR X0 hX hM r
    | succ k =>
      intro r
      rw [tensorCoefficients_succ,normalized_smul,norm_inv,Complex.norm_natCast,
        scalarCoefficients_succ]
      have hb := horizontalTimeCoefficient_bound a A ha (tensorCoefficients a X0)
        (scalarCoefficients A M R) k r hf (fun n hn q => ih n (by omega) q)
      calc
        _ ≤ (((k+1 : ℕ) : ℝ)⁻¹)*scalarRhs A (scalarCoefficients A M R) k r :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = _ := by ring

theorem horizontalTimeCoefficient_scalar_zero (a : EuclideanSpace ℂ Index) (T : ℕ → Family)
    (k r : ℕ) : (horizontalTimeCoefficient a T k r).2 = 0 := by
  classical
  change (leadingAt a r (T k (r+1))).2+(nonlinearTimeCoefficient a T k r).2 = 0
  rw [leadingAt_scalar_zero,zero_add]
  change (LinearMap.snd ℂ _ _) (nonlinearTimeCoefficient a T k r) = 0
  unfold nonlinearTimeCoefficient
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro v _
  unfold timeCoefficient
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro ell _
  change (groupedCoefficient (fun i : Fin v.length => v.get i) r a
    (fun i => T (ell i) (v.get i))).2 = 0
  rw [groupedCoefficient_apply]
  rfl

theorem tensorCoefficients_positive_time_scalar_zero (a : EuclideanSpace ℂ Index) (X0 : Family)
    (k r : ℕ) : (tensorCoefficients a X0 (k+1) r).2 = 0 := by
  rw [tensorCoefficients_succ]
  change (((k+1 : ℕ) : ℂ)⁻¹) • (horizontalTimeCoefficient a (tensorCoefficients a X0) k r).2 = 0
  rw [horizontalTimeCoefficient_scalar_zero,smul_zero]

theorem tensorCoefficients_unique (a : EuclideanSpace ℂ Index) (X0 : Family) (T : ℕ → Family)
    (h0 : T 0 = X0)
    (hrec : ∀ k r, T (k+1) r = (((k+1 : ℕ) : ℂ)⁻¹) • horizontalTimeCoefficient a T k r) :
    T = tensorCoefficients a X0 := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact h0.trans (tensorCoefficients_zero a X0).symm
    | succ k =>
      funext r
      rw [hrec,tensorCoefficients_succ]
      apply congrArg (fun V : GroupedInput r => (((k+1 : ℕ) : ℂ)⁻¹) • V)
      exact horizontalTimeCoefficient_congr a T _ k r (fun n hn => ih n (by omega))

end ProjectiveTwistorEinsteinGerms.ActualOriginalFormalFlow
end
