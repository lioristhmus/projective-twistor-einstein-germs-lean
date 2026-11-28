module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOrderedInputSums
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingHermitianBound

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalLeadingFamily

open FixedTangent Spinor PlaneWaves FullTensorHermitianNorm
open OriginalRecordPointHorizontal OriginalLeadingHermitianBound NormalizedQGroupedInput
open ActualGroupedAnalyticRecordSpace ActualRecordOrderedInputSums
open scoped BigOperators ENNReal

/-- The SAME original direction coordinates,no conjugation or new norm. -/
def tangentPoint (a : EuclideanSpace ℂ Index) : Point := fun h => a h

theorem tangentPoint_norm (a : EuclideanSpace ℂ Index) : pointNorm (tangentPoint a) = ‖a‖ := rfl

/-- Original highest-input insertion with coefficient ONE in each native spin. -/
def leadingAt (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) : GroupedInput r :=
  pairInput r (insertPlusPoint (tangentPoint a) r V.1.1) (insertMinusPoint (tangentPoint a) r V.1.2)

theorem leadingAt_scalar_zero (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    (leadingAt a r V).2 = 0 := rfl

theorem leadingAt_positive (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    (leadingAt a r V).1.1 = insertPlusPoint (tangentPoint a) r V.1.1 := rfl

theorem leadingAt_negative (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    (leadingAt a r V).1.2 = insertMinusPoint (tangentPoint a) r V.1.2 := rfl

/-- Orthogonal full-Hermitian combination: NO extra2 or sqrt2. -/
theorem leadingAt_norm_le (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    groupedNorm r (leadingAt a r V) ≤ ‖a‖*groupedNorm (r+1) V := by
  have hp := insertPlusPoint_norm_le (tangentPoint a) r V.1.1
  have hm := insertMinusPoint_norm_le (tangentPoint a) r V.1.2
  rw [tangentPoint_norm] at hp hm
  have hp2 := (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg (norm_nonneg a) (fullNorm_nonneg _ _ V.1.1))).mpr hp
  have hm2 := (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg (norm_nonneg a) (fullNorm_nonneg _ _ V.1.2))).mpr hm
  have hout : groupedNorm r (leadingAt a r V)^2 =
      fullNorm (r+4) r (insertPlusPoint (tangentPoint a) r V.1.1)^2+
        fullNorm r (r+4) (insertMinusPoint (tangentPoint a) r V.1.2)^2 := by
    rw [groupedNorm_sq]
    simp only [leadingAt,pairInput,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,add_zero]
  have hin : fullNorm ((r+1)+4) (r+1) V.1.1^2+fullNorm (r+1) ((r+1)+4) V.1.2^2 ≤
      groupedNorm (r+1) V^2 := by
    rw [groupedNorm_sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply (sq_le_sq₀ (groupedNorm_nonneg r _) (mul_nonneg (norm_nonneg a) (groupedNorm_nonneg (r+1) V))).mp
  calc
    _ = _ := hout
    _ ≤ (‖a‖*fullNorm ((r+1)+4) (r+1) V.1.1)^2+
        (‖a‖*fullNorm (r+1) ((r+1)+4) V.1.2)^2 := add_le_add hp2 hm2
    _ = ‖a‖^2*(fullNorm ((r+1)+4) (r+1) V.1.1^2+fullNorm (r+1) ((r+1)+4) V.1.2^2) := by ring
    _ ≤ ‖a‖^2*groupedNorm (r+1) V^2 := mul_le_mul_of_nonneg_left hin (sq_nonneg ‖a‖)
    _ = _ := by ring

def leadingFamily (a : EuclideanSpace ℂ Index) (F : Family) : Family :=
  fun r => leadingAt a r (F (r+1))

theorem leadingFamily_scalar_zero (a : EuclideanSpace ℂ Index) (F : Family) (r : ℕ) :
    (leadingFamily a F r).2 = 0 := rfl

theorem geometric_successor_bound (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (r : ℕ) :
    ((r+1 : ℕ) : ℝ)*q^r ≤ 1/(1-q) := by
  calc
    _ = (r : ℝ)*q^r+q^r := by push_cast; ring
    _ ≤ q/(1-q)+1 := add_le_add (geometric_moment_pointwise q hq hq1 r)
      (geometric_pow_le_one q hq hq1 r)
    _ = _ := by field_simp [(sub_pos.mpr hq1).ne']; ring

theorem weight_shift_identity (s R : ℝ) (hR : 0 < R) (r : ℕ) :
    weight s r = (((r+1 : ℕ) : ℝ)*s^r/R^(r+1))*weight R (r+1) := by
  have hf : ((r+1).factorial : ℝ) = ((r+1 : ℕ) : ℝ)*(r.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ r
  have hf0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hr0 : ((r+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  unfold weight
  rw [hf]
  field_simp [pow_ne_zero _ hR.ne',hf0,hr0]

theorem shift_kernel_identity (s R : ℝ) (hR : 0 < R) (r : ℕ) :
    ((r+1 : ℕ) : ℝ)*s^r/R^(r+1) = (((r+1 : ℕ) : ℝ)*(s/R)^r)/R := by
  rw [div_pow,pow_succ]
  field_simp [hR.ne',pow_ne_zero _ hR.ne']

/-- First-order original Cauchy radius loss,including output rankzero. -/
theorem shift_kernel_bound (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (r : ℕ) :
    ((r+1 : ℕ) : ℝ)*s^r/R^(r+1) ≤ 1/(R-s) := by
  have hq : 0 ≤ s/R := div_nonneg hs hR.le
  have hq1 : s/R < 1 := (div_lt_one hR).mpr hsR
  rw [shift_kernel_identity s R hR r]
  calc
    _ ≤ (1/(1-s/R))/R := div_le_div_of_nonneg_right (geometric_successor_bound (s/R) hq hq1 r) hR.le
    _ = _ := by field_simp [hR.ne',(sub_pos.mpr hsR).ne',(sub_pos.mpr hq1).ne']

theorem weight_le_shift (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (r : ℕ) :
    weight s r ≤ (1/(R-s))*weight R (r+1) := by
  rw [weight_shift_identity s R hR r]
  exact mul_le_mul_of_nonneg_right (shift_kernel_bound s R hs hR hsR r) (weight_nonneg R hR.le (r+1))

theorem leadingFamily_term_bound (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (a : EuclideanSpace ℂ Index) (F : Family) (r : ℕ) :
    weight s r*groupedNorm r (leadingFamily a F r) ≤
      (‖a‖/(R-s))*(weight R (r+1)*groupedNorm (r+1) (F (r+1))) := by
  calc
    _ ≤ weight s r*(‖a‖*groupedNorm (r+1) (F (r+1))) :=
      mul_le_mul_of_nonneg_left (leadingAt_norm_le a r (F (r+1))) (weight_nonneg s hs r)
    _ = (‖a‖*weight s r)*groupedNorm (r+1) (F (r+1)) := by ring
    _ ≤ (‖a‖*((1/(R-s))*weight R (r+1)))*groupedNorm (r+1) (F (r+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le_shift s R hs hR hsR r)
        (norm_nonneg a)) (groupedNorm_nonneg _ _)
    _ = _ := by ring

theorem shifted_family_summable (R : ℝ) (F : Family) (hF : SummableFamily R F) :
    Summable (fun r => weight R (r+1)*groupedNorm (r+1) (F (r+1))) :=
  (summable_nat_add_iff 1).2 hF

theorem shifted_family_norm_le (R : ℝ) (hR : 0 ≤ R) (F : Family) (hF : SummableFamily R F) :
    ∑' r, weight R (r+1)*groupedNorm (r+1) (F (r+1)) ≤ familyNorm R F := by
  have hf : Summable (fun r => weight R r*groupedNorm r (F r)) := hF
  have he := hf.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at he
  have h0 : 0 ≤ weight R 0*groupedNorm 0 (F 0) :=
    mul_nonneg (weight_nonneg R hR 0) (groupedNorm_nonneg _ _)
  unfold familyNorm
  linarith

/-- Every original summable family,NO theta or scalar-zero input hypothesis. -/
theorem leadingFamily_summable_and_norm_bound (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (a : EuclideanSpace ℂ Index) (F : Family) (hF : SummableFamily R F) :
    SummableFamily s (leadingFamily a F) ∧
      familyNorm s (leadingFamily a F) ≤ (‖a‖/(R-s))*familyNorm R F := by
  have hshift := shifted_family_summable R F hF
  have hconstant : 0 ≤ ‖a‖/(R-s) := div_nonneg (norm_nonneg a) (sub_pos.mpr hsR).le
  have hn : SummableFamily s (leadingFamily a F) := Summable.of_nonneg_of_le
    (fun r => mul_nonneg (weight_nonneg s hs r) (groupedNorm_nonneg r (leadingFamily a F r)))
    (leadingFamily_term_bound s R hs hR hsR a F) (hshift.mul_left (‖a‖/(R-s)))
  refine ⟨hn,?_⟩
  calc
    _ ≤ ∑' r, (‖a‖/(R-s))*(weight R (r+1)*groupedNorm (r+1) (F (r+1))) :=
      hn.tsum_le_tsum (leadingFamily_term_bound s R hs hR hsR a F) (hshift.mul_left _)
    _ = (‖a‖/(R-s))*(∑' r, weight R (r+1)*groupedNorm (r+1) (F (r+1))) := hshift.tsum_mul_left _
    _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_family_norm_le R hR.le F hF) hconstant

def leadingRecord (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) : Record s :=
  ofFamily s hs.le (leadingFamily a (toFamily R X))
    (leadingFamily_summable_and_norm_bound s R hs.le hR hsR a _ (toFamily_summable R hR X)).1

theorem leadingRecord_toFamily (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) :
    toFamily s (leadingRecord s R hs hR hsR X a) = leadingFamily a (toFamily R X) :=
  toFamily_ofFamily s hs _ _

theorem leadingRecord_norm_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) :
    ‖leadingRecord s R hs hR hsR X a‖ ≤ (‖a‖/(R-s))*‖X‖ := by
  unfold leadingRecord
  rw [ofFamily_norm s hs]
  exact (leadingFamily_summable_and_norm_bound s R hs.le hR hsR a _ (toFamily_summable R hR X)).2.trans_eq
    (by rw [← norm_eq_original R hR X])

end ProjectiveTwistorEinsteinGerms.ActualOriginalLeadingFamily
end
