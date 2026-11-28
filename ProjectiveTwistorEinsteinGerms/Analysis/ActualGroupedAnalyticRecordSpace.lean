module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedInput
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGroupedAnalyticRecordSpace

open FixedTangent Spinor NormalizedQGroupedInput
open scoped BigOperators ENNReal

/-- The actual symmetric grouped tensors inside the original full Hermitian
coordinates. This is the range of an injective map,not the entire tensor space. -/
abbrev Fiber (j : ℕ) : Type := (groupedTensor j).range

def fiberEquiv (j : ℕ) : GroupedInput j ≃ₗ[ℂ] Fiber j :=
  LinearEquiv.ofBijective (groupedTensor j).rangeRestrict (by
    constructor
    · intro X Y h
      exact groupedTensor_injective j (congrArg Subtype.val h)
    · rintro ⟨T,X,hX⟩
      exact ⟨X,Subtype.ext hX⟩)

theorem fiber_norm (j : ℕ) (X : GroupedInput j) : ‖fiberEquiv j X‖ = groupedNorm j X := rfl

instance (j : ℕ) : CompleteSpace (Fiber j) := inferInstance

/-- Exactly the manuscript's radius/factorial weight. -/
def weight (R : ℝ) (j : ℕ) : ℝ := R^j / (j.factorial : ℝ)

theorem weight_nonneg (R : ℝ) (hR : 0 ≤ R) (j : ℕ) : 0 ≤ weight R j := by
  unfold weight
  positivity

theorem weight_pos (R : ℝ) (hR : 0 < R) (j : ℕ) : 0 < weight R j := by
  exact div_pos (pow_pos hR j) (by exact_mod_cast Nat.factorial_pos j)

theorem weight_mono (s R : ℝ) (hs : 0 ≤ s) (hsR : s ≤ R) (j : ℕ) :
    weight s j ≤ weight R j := by
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hsR j) (Nat.cast_nonneg _)

abbrev Family := ∀ j : ℕ, GroupedInput j

def finiteNorm (R : ℝ) (X : Family) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, weight R j * groupedNorm j (X j)

def SummableFamily (R : ℝ) (X : Family) : Prop :=
  Summable (fun j => weight R j * groupedNorm j (X j))

def familyNorm (R : ℝ) (X : Family) : ℝ :=
  ∑' j, weight R j * groupedNorm j (X j)

def weightedFamily (R : ℝ) (X : Family) (j : ℕ) : Fiber j :=
  (weight R j : ℂ) • fiberEquiv j (X j)

theorem norm_weightedFamily (R : ℝ) (hR : 0 ≤ R) (X : Family) (j : ℕ) :
    ‖weightedFamily R X j‖ = weight R j * groupedNorm j (X j) := by
  simp only [weightedFamily,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg R hR j),fiber_norm]

/-- Weighted coordinates of the actual radius-R records. All radii are
isometric to l1;the physical family is decoded using this particular R.
The exact two-sided correspondence with the summable original families
is proved below. No convergence/flow/analytic witness is added as a field. -/
abbrev Record (_R : ℝ) : Type := lp Fiber 1

/-- Completeness is proved by the complete original Hermitian fibers and l1. -/
theorem record_complete (R : ℝ) : CompleteSpace (Record R) := inferInstance

def encoded (R : ℝ) (X : Record R) : lp Fiber 1 := X

def toFamily (R : ℝ) (X : Record R) : Family := fun j =>
  (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • encoded R X j)

theorem weight_complex_ne_zero (R : ℝ) (hR : 0 < R) (j : ℕ) :
    (weight R j : ℂ) ≠ 0 := by exact_mod_cast (weight_pos R hR j).ne'

theorem weightedFamily_toFamily (R : ℝ) (hR : 0 < R) (X : Record R) (j : ℕ) :
    weightedFamily R (toFamily R X) j = encoded R X j := by
  simp [weightedFamily,toFamily,smul_smul,weight_complex_ne_zero R hR j]

theorem encoded_norm (R : ℝ) (X : Record R) :
    ‖X‖ = ∑' j, ‖encoded R X j‖ := by
  simpa only [encoded,ENNReal.toReal_one,Real.rpow_one,one_div_one] using
    (lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (encoded R X))

theorem encoded_summable (R : ℝ) (X : Record R) : Summable (fun j => ‖encoded R X j‖) := by
  simpa only [ENNReal.toReal_one,Real.rpow_one] using
    (lp.memℓp (encoded R X)).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

/-- Every element decodes to an ACTUAL summable original grouped family. -/
theorem toFamily_summable (R : ℝ) (hR : 0 < R) (X : Record R) :
    SummableFamily R (toFamily R X) := by
  have he (j : ℕ) : weight R j * groupedNorm j (toFamily R X j) = ‖encoded R X j‖ := by
    rw [← norm_weightedFamily R hR.le,weightedFamily_toFamily R hR]
  simpa only [SummableFamily,he] using encoded_summable R X

/-- EXACT original weighted full-Hermitian norm,not an equivalent norm. -/
theorem norm_eq_original (R : ℝ) (hR : 0 < R) (X : Record R) :
    ‖X‖ = familyNorm R (toFamily R X) := by
  rw [encoded_norm,familyNorm]
  apply tsum_congr
  intro j
  rw [← norm_weightedFamily R hR.le,weightedFamily_toFamily R hR]

def ofFamily (R : ℝ) (hR : 0 ≤ R) (X : Family) (hX : SummableFamily R X) : Record R :=
  (⟨weightedFamily R X,(memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by
    unfold SummableFamily at hX
    simpa only [ENNReal.toReal_one,Real.rpow_one,norm_weightedFamily R hR] using hX)⟩ : lp Fiber 1)

theorem toFamily_ofFamily (R : ℝ) (hR : 0 < R) (X : Family) (hX : SummableFamily R X) :
    toFamily R (ofFamily R hR.le X hX) = X := by
  funext j
  change (fiberEquiv j).symm
    ((weight R j : ℂ)⁻¹ • ((weight R j : ℂ) • fiberEquiv j (X j))) = X j
  apply (fiberEquiv j).injective
  rw [LinearEquiv.apply_symm_apply,smul_smul,inv_mul_cancel₀ (weight_complex_ne_zero R hR j),one_smul]

theorem ofFamily_toFamily (R : ℝ) (hR : 0 < R) (X : Record R) :
    ofFamily R hR.le (toFamily R X) (toFamily_summable R hR X) = X := by
  apply lp.ext
  funext j
  exact weightedFamily_toFamily R hR X j

/-- The full actual original family with its exact summability condition
is in bijection with the constructed Banach space. -/
def recordEquivFamily (R : ℝ) (hR : 0 < R) :
    Record R ≃ {X : Family // SummableFamily R X} where
  toFun X := ⟨toFamily R X,toFamily_summable R hR X⟩
  invFun X := ofFamily R hR.le X.val X.prop
  left_inv X := ofFamily_toFamily R hR X
  right_inv X := Subtype.ext (toFamily_ofFamily R hR X.val X.prop)

theorem ofFamily_norm (R : ℝ) (hR : 0 < R) (X : Family) (hX : SummableFamily R X) :
    ‖ofFamily R hR.le X hX‖ = familyNorm R X := by
  rw [norm_eq_original R hR,toFamily_ofFamily R hR]

theorem toFamily_zero (R : ℝ) : toFamily R (0 : Record R) = 0 := by
  funext j
  simp [toFamily,encoded]

theorem toFamily_add (R : ℝ) (X Y : Record R) :
    toFamily R (X + Y) = toFamily R X + toFamily R Y := by
  funext j
  simp [toFamily,encoded,smul_add]

theorem toFamily_smul (R : ℝ) (c : ℂ) (X : Record R) :
    toFamily R (c • X) = c • toFamily R X := by
  funext j
  change (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • (c • encoded R X j)) =
    c • (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • encoded R X j)
  rw [smul_comm,map_smul]

theorem coordinate_norm_le (R : ℝ) (hR : 0 < R) (X : Record R) (j : ℕ) :
    weight R j * groupedNorm j (toFamily R X j) ≤ ‖X‖ := by
  rw [← norm_weightedFamily R hR.le,weightedFamily_toFamily R hR]
  exact lp.norm_apply_le_norm (by norm_num) (encoded R X) j

theorem summable_smaller_radius (s R : ℝ) (hs : 0 ≤ s) (hsR : s ≤ R)
    (X : Family) (hX : SummableFamily R X) : SummableFamily s X := by
  exact Summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg s hs j) (groupedNorm_nonneg j (X j)))
    (fun j => mul_le_mul_of_nonneg_right (weight_mono s R hs hsR j) (groupedNorm_nonneg j (X j))) hX

theorem familyNorm_smaller_radius (s R : ℝ) (hs : 0 ≤ s) (hsR : s ≤ R)
    (X : Family) (hX : SummableFamily R X) : familyNorm s X ≤ familyNorm R X := by
  exact (summable_smaller_radius s R hs hsR X hX).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right (weight_mono s R hs hsR j) (groupedNorm_nonneg j (X j))) hX

/-- Restrict the SAME physical family to a smaller positive analytic radius. -/
def restrict (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s ≤ R) (X : Record R) : Record s :=
  ofFamily s hs.le (toFamily R X)
    (summable_smaller_radius s R hs.le hsR _ (toFamily_summable R hR X))

theorem restrict_toFamily (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s ≤ R) (X : Record R) :
    toFamily s (restrict s R hs hR hsR X) = toFamily R X :=
  toFamily_ofFamily s hs _ _

theorem restrict_norm_le (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s ≤ R) (X : Record R) :
    ‖restrict s R hs hR hsR X‖ ≤ ‖X‖ := by
  rw [norm_eq_original s hs,restrict_toFamily,norm_eq_original R hR]
  exact familyNorm_smaller_radius s R hs.le hsR _ (toFamily_summable R hR X)

end ProjectiveTwistorEinsteinGerms.ActualGroupedAnalyticRecordSpace
end
