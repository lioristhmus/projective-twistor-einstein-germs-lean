module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTensorRecordSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTensorUniformBanachMajorant

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorNormalMajorants OriginalTensorRecordSum
open scoped BigOperators NNReal

theorem recordCoefficient_weighted_norm (T : ℕ → Family) (s t : ℝ) (ht : 0 < t)
    (hT : ∀ k, SummableFamily t (T k)) (k : ℕ) :
    ‖recordCoefficient t ht T hT k‖*s^k = ∑' r, normalized r (T k r)*s^k*t^r := by
  rw [recordCoefficient,ofFamily_norm t ht (T k) (hT k),familyNorm,← tsum_mul_right]
  apply tsum_congr
  intro r
  rw [weight_groupedNorm]
  ring

/-- The time majorant is chosen BEFORE every bounded original direction/input. -/
theorem uniform_original_Banach_time_majorant (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧
      ∃ B : ℕ → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧
        ∀ (a : EuclideanSpace ℂ Index) (X0 : Family), ‖a‖ ≤ A → SummableFamily R X0 →
          familyNorm R X0 ≤ M → ∃ hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k),
            (∀ tau : ℂ, ‖tau‖ ≤ s → ∀ k,
              ‖tau^k • recordCoefficient t ht (tensorCoefficients a X0) hT k‖ ≤ B k) ∧
            (∀ tau : ℂ, ‖tau‖ ≤ s →
              ‖recordSolution t ht (tensorCoefficients a X0) hT tau‖ ≤ ∑' k, B k) := by
  obtain ⟨rho,hrho,hRrho,hall⟩ := uniform_original_tensor_normal_majorants A M R hA hM hR
  let s : ℝ≥0 := rho/4
  let t : ℝ≥0 := rho/4
  have hrhoReal : 0 < (rho : ℝ) := by exact_mod_cast hrho
  have hs : 0 < (s : ℝ) := by dsimp [s]; positivity
  have ht : 0 < (t : ℝ) := by dsimp [t]; positivity
  have htR : (t : ℝ) < R := by
    have htr : (t : ℝ) < (rho : ℝ) := by change (rho : ℝ)/4 < (rho : ℝ); linarith
    exact htr.trans_le hRrho
  have hst : s+t < rho := by
    have h : (s : ℝ)+(t : ℝ) < (rho : ℝ) := by
      change (rho : ℝ)/4+(rho : ℝ)/4 < (rho : ℝ)
      linarith
    exact_mod_cast h
  obtain ⟨b,hb,hinput⟩ := hall s t hst
  have hsplit := (summable_prod_of_nonneg (fun u : ℕ × ℕ => norm_nonneg (b u))).mp hb.norm
  let B : ℕ → ℝ := fun k => ∑' r, ‖b (k,r)‖
  have hB : Summable B := hsplit.2
  refine ⟨s,t,hs,ht,htR,B,hB,(fun k => tsum_nonneg (fun r => norm_nonneg _)),?_⟩
  intro a X0 ha hX hMX
  rcases hinput a X0 ha hX hMX with ⟨hdouble,hpoint⟩
  have hT : ∀ k, SummableFamily (t : ℝ) (tensorCoefficients a X0 k) :=
    spatial_summability_from_double (tensorCoefficients a X0) s t hs ht hdouble
  have hn : ∀ u : ℕ × ℕ, 0 ≤ normalized u.2 (tensorCoefficients a X0 u.1 u.2)*
      (s : ℝ)^u.1*(t : ℝ)^u.2 := fun u => mul_nonneg
    (mul_nonneg (normalized_nonneg _ _) (pow_nonneg s.coe_nonneg _)) (pow_nonneg t.coe_nonneg _)
  have hrows := ((summable_prod_of_nonneg hn).mp hdouble).1
  have hcoeff : ∀ k, ‖recordCoefficient t ht (tensorCoefficients a X0) hT k‖*(s : ℝ)^k ≤ B k := by
    intro k
    rw [recordCoefficient_weighted_norm]
    apply (hrows k).tsum_le_tsum _ (hsplit.1 k)
    intro r
    have hp : normalized r (tensorCoefficients a X0 k r)*(s : ℝ)^k*(t : ℝ)^r ≤ b (k,r) := by
      simpa using hpoint (s : ℂ) (t : ℂ) (by simp) (by simp) k r
    have hbabs : b (k,r) ≤ ‖b (k,r)‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (b (k,r))
    exact hp.trans hbabs
  have hbound : ∀ tau : ℂ, ‖tau‖ ≤ (s : ℝ) → ∀ k,
      ‖tau^k • recordCoefficient t ht (tensorCoefficients a X0) hT k‖ ≤ B k := by
    intro tau htau k
    calc
      _ = ‖recordCoefficient t ht (tensorCoefficients a X0) hT k‖*‖tau‖^k := by
        rw [norm_smul,norm_pow,mul_comm]
      _ ≤ ‖recordCoefficient t ht (tensorCoefficients a X0) hT k‖*(s : ℝ)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg tau) htau k) (norm_nonneg _)
      _ ≤ B k := hcoeff k
  refine ⟨hT,hbound,?_⟩
  intro tau htau
  have hnorm : Summable (fun k => ‖tau^k • recordCoefficient t ht (tensorCoefficients a X0) hT k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (hbound tau htau) hB
  calc
    _ ≤ ∑' k, ‖tau^k • recordCoefficient t ht (tensorCoefficients a X0) hT k‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := hnorm.tsum_le_tsum (hbound tau htau) hB

end ProjectiveTwistorEinsteinGerms.OriginalTensorUniformBanachMajorant
