module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTimeCoefficientInputAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTensorRecordSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalJointRecordSeries

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorNormalMajorants
open OriginalTensorRecordSum OriginalTimeCoefficientInputAnalytic
open scoped BigOperators NNReal ENNReal

abbrev JointParameter (R : ℝ) := (Record R × EuclideanSpace ℂ Index) × ℂ

/-- An actual original time/rank term in the SAME full-Hermitian weighted Record. -/
def jointTerm (R t : ℝ) (u : ℕ × ℕ) (p : JointParameter R) : Record t :=
  lp.single 1 u.2 ((weight t u.2 : ℂ) • (p.2^u.1 •
    fiberEquiv u.2 (tensorCoefficients p.1.2 (toFamily R p.1.1) u.1 u.2)))

/-- A proof-independent function;its convergence and original-solution identity are proved below. -/
def jointSum (R t : ℝ) (p : JointParameter R) : Record t := ∑' u, jointTerm R t u p

theorem jointTerm_analyticAt (R t : ℝ) (u : ℕ × ℕ) (p : JointParameter R) :
    AnalyticAt ℂ (jointTerm R t u) p := by
  have hcoef := AnalyticAt.comp
    (f := fun q : JointParameter R => q.1)
    (g := fun v : Record R × EuclideanSpace ℂ Index =>
      fiberEquiv u.2 (tensorCoefficients v.2 (toFamily R v.1) u.1 u.2))
    (tensor_coefficient_input_analyticAt R u.1 u.2 p.1) analyticAt_fst
  have hz : AnalyticAt ℂ (fun q : JointParameter R => q.2^u.1) p := analyticAt_snd.pow u.1
  have h := (hz.smul hcoef).const_smul (c := (weight t u.2 : ℂ))
  let L : Fiber u.2 →L[ℂ] Record t := lp.singleContinuousLinearMap ℂ Fiber 1 u.2
  exact AnalyticAt.comp
    (f := fun q : JointParameter R => (weight t u.2 : ℂ) • (q.2^u.1 •
      fiberEquiv u.2 (tensorCoefficients q.1.2 (toFamily R q.1.1) u.1 u.2)))
    (g := fun v : Fiber u.2 => L v) (L.analyticAt _) h

theorem finite_joint_sum_analyticAt (R t : ℝ) (S : Finset (ℕ × ℕ)) (p : JointParameter R) :
    AnalyticAt ℂ (fun q => ∑ u ∈ S, jointTerm R t u q) p := by
  apply Finset.analyticAt_fun_sum
  intro u _hu
  exact jointTerm_analyticAt R t u p

theorem jointTerm_norm (R t : ℝ) (ht : 0 ≤ t) (u : ℕ × ℕ) (p : JointParameter R) :
    ‖jointTerm R t u p‖ =
      normalized u.2 (tensorCoefficients p.1.2 (toFamily R p.1.1) u.1 u.2)*‖p.2‖^u.1*t^u.2 := by
  calc
    _ = ‖p.2‖^u.1*(weight t u.2 *
        groupedNorm u.2 (tensorCoefficients p.1.2 (toFamily R p.1.1) u.1 u.2)) := by
      rw [jointTerm,lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)),norm_smul,norm_smul,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg t ht u.2),fiber_norm]
      ring
    _ = _ := by rw [weight_groupedNorm]; ring

theorem row_hasSum (R t : ℝ) (ht : 0 < t) (p : JointParameter R)
    (hT : ∀ k, SummableFamily t (tensorCoefficients p.1.2 (toFamily R p.1.1) k)) (k : ℕ) :
    HasSum (fun r => jointTerm R t (k,r) p)
      (p.2^k • recordCoefficient t ht (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT k) := by
  apply (lp.hasSum_single (p := 1) (by norm_num)
    (p.2^k • recordCoefficient t ht (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT k)).congr_fun
  intro r
  apply congrArg (lp.single 1 r)
  change (weight t r : ℂ) • (p.2^k •
      fiberEquiv r (tensorCoefficients p.1.2 (toFamily R p.1.1) k r)) =
    p.2^k • ((weight t r : ℂ) •
      fiberEquiv r (tensorCoefficients p.1.2 (toFamily R p.1.1) k r))
  exact smul_comm _ _ _

theorem joint_terms_summable (R s t : ℝ) (_hs : 0 ≤ s) (ht : 0 ≤ t) (p : JointParameter R)
    (hz : ‖p.2‖ ≤ s)
    (hd : Summable (fun u : ℕ × ℕ =>
      normalized u.2 (tensorCoefficients p.1.2 (toFamily R p.1.1) u.1 u.2)*s^u.1*t^u.2)) :
    Summable (fun u => jointTerm R t u p) := by
  apply Summable.of_norm_bounded hd
  intro u
  rw [jointTerm_norm R t ht]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p.2) hz u.1) (normalized_nonneg _ _))
    (pow_nonneg ht u.2)

/-- Fubini and actual fiber HasSum identify this SAME joint map with the initialized solution. -/
theorem jointSum_eq_recordSolution (R t : ℝ) (ht : 0 < t) (p : JointParameter R)
    (hT : ∀ k, SummableFamily t (tensorCoefficients p.1.2 (toFamily R p.1.1) k))
    (h : Summable (fun u => jointTerm R t u p)) :
    jointSum R t p = recordSolution t ht (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT p.2 := by
  rw [jointSum,h.tsum_prod,recordSolution]
  apply tsum_congr
  intro k
  exact (row_hasSum R t ht p hT k).tsum_eq

/-- One normal majorant is selected BEFORE every bounded actual input/direction/time. -/
theorem uniform_original_joint_series (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ radius : ℝ≥0, 0 < radius ∧ (radius : ℝ) ≤ R ∧
      ∀ s t : ℝ≥0, ∀ (_hs : 0 < s) (ht : 0 < t), s+t < radius →
        ∃ b : ℕ × ℕ → ℝ, Summable b ∧
          ∀ p : JointParameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ ≤ (s : ℝ) →
            (∀ u, ‖jointTerm R t u p‖ ≤ b u) ∧
            ∃ hT : ∀ k, SummableFamily t (tensorCoefficients p.1.2 (toFamily R p.1.1) k),
              HasSum (fun u => jointTerm R t u p)
                (recordSolution t (by exact_mod_cast ht)
                  (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT p.2) ∧
              jointSum R t p = recordSolution t (by exact_mod_cast ht)
                (tensorCoefficients p.1.2 (toFamily R p.1.1)) hT p.2 := by
  obtain ⟨radius,hradius,hradiusR,hall⟩ := uniform_original_tensor_normal_majorants A M R hA hM hR
  refine ⟨radius,hradius,hradiusR,?_⟩
  intro s t hs ht hst
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨b,hb,hinput⟩ := hall s t hst
  refine ⟨b,hb,?_⟩
  intro p hXp hap hzp
  have hmass : familyNorm R (toFamily R p.1.1) ≤ M := by
    rw [← norm_eq_original R hR p.1.1]
    exact hXp
  obtain ⟨hd,hpoint⟩ := hinput p.1.2 (toFamily R p.1.1) hap (toFamily_summable R hR p.1.1) hmass
  have hT := spatial_summability_from_double (tensorCoefficients p.1.2 (toFamily R p.1.1)) s t hsR htR hd
  have hsum := joint_terms_summable R s t hsR.le htR.le p hzp hd
  have he := jointSum_eq_recordSolution R t htR p hT hsum
  refine ⟨?_,hT,?_,he⟩
  · intro u
    rw [jointTerm_norm R t t.coe_nonneg]
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.coe_nonneg] using
      hpoint p.2 (t : ℂ) hzp (by simp) u.1 u.2
  · rw [← he]
    exact hsum.hasSum

end ProjectiveTwistorEinsteinGerms.OriginalJointRecordSeries
