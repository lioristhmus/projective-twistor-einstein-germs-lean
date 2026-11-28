module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteSpinOriginalHilbert
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinRecordAction

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorSlotHilbertBound
open NormalizedQGroupedInput FiniteSpinCovariantAction FiniteSpinOriginalHilbert
open ActualGroupedAnalyticRecordSpace
open scoped BigOperators

def groupedLinear (g : Spin) (r : ℕ) : GroupedInput r →ₗ[ℂ] GroupedInput r where
  toFun := groupedAction g r
  map_add' X Y := by
    apply Prod.ext
    · apply Prod.ext
      · exact (active g (r+4) r).map_add _ _
      · exact (active g r (r+4)).map_add _ _
    · rfl
  map_smul' c X := by
    apply Prod.ext
    · apply Prod.ext
      · exact (active g (r+4) r).map_smul c _
      · exact (active g r (r+4)).map_smul c _
    · rfl

def familyAction (g : Spin) : Family →ₗ[ℂ] Family :=
  LinearMap.pi (fun r => (groupedLinear g r).comp (LinearMap.proj r))

theorem familyAction_apply (g : Spin) (X : Family) (r : ℕ) :
    familyAction g X r = groupedAction g r (X r) := rfl

/-- Rank growth is absorbed in EXACTLY the original radius/factorial weights. -/
theorem weight_spin_bound (R t K : ℝ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hsmall : t*K^2 ≤ R) (r : ℕ) :
    weight t r * K ^ (2*r+4) ≤ K ^ 4 * weight R r := by
  calc
    _ = K ^ 4 * weight (t*K^2) r := by
      unfold weight
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weight_mono (t*K^2) R (mul_nonneg ht (sq_nonneg K)) hsmall r) (pow_nonneg hK 4)

theorem weighted_family_action_bound (g : Spin) (R t K : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) (X : Family) (r : ℕ) :
    weight t r * groupedNorm r (familyAction g X r) ≤ K ^ 4 * (weight R r * groupedNorm r (X r)) := by
  calc
    _ ≤ weight t r * (K ^ (2*r+4) * groupedNorm r (X r)) :=
      mul_le_mul_of_nonneg_left (original_grouped_spin_bound g r (X r) K hK hA hB)
        (weight_nonneg t ht r)
    _ = (weight t r * K ^ (2*r+4)) * groupedNorm r (X r) := by ring
    _ ≤ (K ^ 4 * weight R r) * groupedNorm r (X r) :=
      mul_le_mul_of_nonneg_right (weight_spin_bound R t K ht (zero_le_one.trans hK) hsmall r)
        (groupedNorm_nonneg r (X r))
    _ = _ := by ring

theorem familyAction_summable (g : Spin) (R t K : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (X : Family) (hX : SummableFamily R X) : SummableFamily t (familyAction g X) := by
  exact Summable.of_nonneg_of_le
    (fun r => mul_nonneg (weight_nonneg t ht r) (groupedNorm_nonneg r _))
    (weighted_family_action_bound g R t K ht hK hsmall hA hB X) (hX.mul_left (K^4))

theorem familyAction_norm_bound (g : Spin) (R t K : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (X : Family) (hX : SummableFamily R X) :
    familyNorm t (familyAction g X) ≤ K ^ 4 * familyNorm R X := by
  have hs := familyAction_summable g R t K ht hK hsmall hA hB X hX
  calc
    _ ≤ ∑' r, K^4 * (weight R r * groupedNorm r (X r)) :=
      hs.tsum_le_tsum (weighted_family_action_bound g R t K ht hK hsmall hA hB X) (hX.mul_left (K^4))
    _ = _ := by simpa only [familyNorm] using
      (tsum_mul_left (a := K^4) (f := fun r => weight R r * groupedNorm r (X r)))

def recordAction (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) (X : Record R) : Record t :=
  ofFamily t ht.le (familyAction g (toFamily R X))
    (familyAction_summable g R t K ht.le hK hsmall hA hB _ (toFamily_summable R hR X))

theorem recordAction_toFamily (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) (X : Record R) :
    toFamily t (recordAction g R t K hR ht hK hsmall hA hB X) = familyAction g (toFamily R X) :=
  toFamily_ofFamily t ht _ _

theorem recordAction_norm_bound (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) (X : Record R) :
    ‖recordAction g R t K hR ht hK hsmall hA hB X‖ ≤ K^4 * ‖X‖ := by
  calc
    _ = familyNorm t (familyAction g (toFamily R X)) := ofFamily_norm t ht _ _
    _ ≤ K^4 * familyNorm R (toFamily R X) :=
      familyAction_norm_bound g R t K ht.le hK hsmall hA hB _ (toFamily_summable R hR X)
    _ = _ := by rw [← norm_eq_original R hR X]

theorem record_toFamily_injective (R : ℝ) (hR : 0 < R) : Function.Injective (toFamily R) := by
  intro X Y h
  apply (recordEquivFamily R hR).injective
  exact Subtype.ext h

def recordLinear (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) : Record R →ₗ[ℂ] Record t where
  toFun := recordAction g R t K hR ht hK hsmall hA hB
  map_add' X Y := by
    apply record_toFamily_injective t ht
    simp only [recordAction_toFamily, toFamily_add, map_add]
  map_smul' c X := by
    apply record_toFamily_injective t ht
    simp only [recordAction_toFamily, toFamily_smul, map_smul, RingHom.id_apply]

/-- A CONSTRUCTED continuous linear map between the original positive-radius Banach spaces. -/
def recordCLM (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) : Record R →L[ℂ] Record t :=
  (recordLinear g R t K hR ht hK hsmall hA hB).mkContinuous (K^4)
    (recordAction_norm_bound g R t K hR ht hK hsmall hA hB)

theorem recordCLM_norm_bound (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) :
    ‖recordCLM g R t K hR ht hK hsmall hA hB‖ ≤ K^4 := by
  exact ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (zero_le_one.trans hK) 4)
    (recordAction_norm_bound g R t K hR ht hK hsmall hA hB)

theorem recordCLM_toFamily (g : Spin) (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hsmall : t*K^2 ≤ R)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) (X : Record R) :
    toFamily t (recordCLM g R t K hR ht hK hsmall hA hB X) = familyAction g (toFamily R X) :=
  recordAction_toFamily g R t K hR ht hK hsmall hA hB X

/-- Actual bounded full-spin action, with one strict positive radius selected BEFORE ALL inputs. -/
theorem bounded_original_full_spin_action (g : Spin) (R : ℝ) (hR : 0 < R) :
    ∃ K t : ℝ, 1 ≤ K ∧ 0 < t ∧ t < R ∧
      ∃ L : Record R →L[ℂ] Record t, ‖L‖ ≤ K^4 ∧
        ∀ X : Record R, toFamily t (L X) = familyAction g (toFamily R X) := by
  let a := ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖
  let b := ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖
  let K : ℝ := max 1 (max a b)
  have hK : 1 ≤ K := le_max_left _ _
  have hA : a ≤ K := (le_max_left a b).trans (le_max_right 1 (max a b))
  have hB : b ≤ K := (le_max_right a b).trans (le_max_right 1 (max a b))
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hden : 0 < 2*K^2 := mul_pos (by norm_num) (sq_pos_of_pos hKpos)
  let t := R/(2*K^2)
  have ht : 0 < t := div_pos hR hden
  have htR : t < R := by
    apply (div_lt_iff₀ hden).mpr
    calc
      R = R*1 := (mul_one R).symm
      _ < R*(2*K^2) := mul_lt_mul_of_pos_left (by nlinarith [hK2]) hR
  have he : t*K^2 = R/2 := by
    dsimp [t]
    field_simp [ne_of_gt hKpos]
  have hsmall : t*K^2 ≤ R := by rw [he]; linarith
  refine ⟨K,t,hK,ht,htR,recordCLM g R t K hR ht hK hsmall hA hB,?_,?_⟩
  · exact recordCLM_norm_bound g R t K hR ht hK hsmall hA hB
  · intro X
    exact recordCLM_toFamily g R t K hR ht hK hsmall hA hB X

/-- The manuscript's literal POSITIVE changed-frame pullback is the active inverse-label action.
Both original spin factors and the prescribed Lambda are read out explicitly. -/
theorem bounded_original_changed_frame_action (g : Spin) (R : ℝ) (hR : 0 < R) :
    ∃ K t : ℝ, 1 ≤ K ∧ 0 < t ∧ t < R ∧
      ∃ L : Record R →L[ℂ] Record t, ‖L‖ ≤ K^4 ∧
        ∀ X : Record R, ∀ r : ℕ,
          toFamily t (L X) r =
            ((changedFrame g (r+4) r (toFamily R X r).1.1,
              changedFrame g r (r+4) (toFamily R X r).1.2),(toFamily R X r).2) := by
  obtain ⟨K,t,hK,ht,htR,L,hL,hread⟩ := bounded_original_full_spin_action g⁻¹ R hR
  refine ⟨K,t,hK,ht,htR,L,hL,?_⟩
  intro X r
  have h := congrFun (hread X) r
  simpa only [familyAction_apply, groupedAction, active, inv_inv] using h

end ProjectiveTwistorEinsteinGerms.FiniteSpinRecordAction
