module

public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteSpinRecordAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullSpinRecordCompatibility

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorSlotHilbertBound
open NormalizedQGroupedInput FiniteSpinCovariantAction FiniteSpinOriginalHilbert
open ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction

/-- Only actual radius/norm inequalities; no action,solution or inverse witness is assumed. -/
def Admissible (g : Spin) (R t K : ℝ) : Prop :=
  0 < R ∧ 0 < t ∧ 1 ≤ K ∧ t*K^2 ≤ R ∧
    ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K ∧
    ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K

def transport (g : Spin) (R t K : ℝ) (h : Admissible g R t K) : Record R →L[ℂ] Record t :=
  recordCLM g R t K h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem transport_toFamily (g : Spin) (R t K : ℝ) (h : Admissible g R t K) (X : Record R) :
    toFamily t (transport g R t K h X) = familyAction g (toFamily R X) :=
  recordCLM_toFamily g R t K h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 X

theorem transport_norm_bound (g : Spin) (R t K : ℝ) (h : Admissible g R t K) :
    ‖transport g R t K h‖ ≤ K^4 :=
  recordCLM_norm_bound g R t K h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem admissible_radius_le (g : Spin) (R t K : ℝ) (h : Admissible g R t K) : t ≤ R := by
  have hp : 1 ≤ K^2 := one_le_pow₀ h.2.2.1
  have ht : t ≤ t*K^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp h.2.1.le
  exact ht.trans h.2.2.2.1

theorem admissible_shrink_target (g : Spin) (R t K u : ℝ) (h : Admissible g R t K)
    (hu : 0 < u) (hut : u ≤ t) : Admissible g R u K := by
  rcases h with ⟨hR,ht,hK,hsmall,hA,hB⟩
  exact ⟨hR,hu,hK,(mul_le_mul_of_nonneg_right hut (sq_nonneg K)).trans hsmall,hA,hB⟩

theorem admissible_enlarge_source (g : Spin) (R t K S : ℝ) (h : Admissible g R t K)
    (hRS : R ≤ S) : Admissible g S t K := by
  rcases h with ⟨hR,ht,hK,hsmall,hA,hB⟩
  exact ⟨hR.trans_le hRS,ht,hK,hsmall.trans hRS,hA,hB⟩

theorem familyAction_one (X : Family) : familyAction (1 : Spin) X = X := by
  funext r
  exact groupedAction_one r (X r)

theorem familyAction_mul (g h : Spin) (X : Family) :
    familyAction (g*h) X = familyAction g (familyAction h X) := by
  funext r
  exact groupedAction_mul g h r (X r)

theorem familyAction_inverse_left (g : Spin) (X : Family) :
    familyAction g⁻¹ (familyAction g X) = X := by
  rw [← familyAction_mul, inv_mul_cancel, familyAction_one]

theorem familyAction_inverse_right (g : Spin) (X : Family) :
    familyAction g (familyAction g⁻¹ X) = X := by
  rw [← familyAction_mul, mul_inv_cancel, familyAction_one]

/-- Numerical bound certificates never change the actual physical action. -/
theorem transport_independent (g : Spin) (R t K J : ℝ)
    (h : Admissible g R t K) (h' : Admissible g R t J) (X : Record R) :
    transport g R t K h X = transport g R t J h' X := by
  apply record_toFamily_injective t h.2.1
  simp only [transport_toFamily]

theorem transport_target_restrict (g : Spin) (R t u K J : ℝ)
    (h : Admissible g R t K) (h' : Admissible g R u J) (hut : u ≤ t) (X : Record R) :
    restrict u t h'.2.1 h.2.1 hut (transport g R t K h X) = transport g R u J h' X := by
  apply record_toFamily_injective u h'.2.1
  simp only [restrict_toFamily, transport_toFamily]

theorem transport_source_restrict (g : Spin) (R S t K J : ℝ)
    (h : Admissible g R t K) (h' : Admissible g S t J) (hSR : S ≤ R) (X : Record R) :
    transport g S t J h' (restrict S R h'.1 h.1 hSR X) = transport g R t K h X := by
  apply record_toFamily_injective t h.2.1
  simp only [transport_toFamily, restrict_toFamily]

/-- Actual active composition at one positive output radius,for ANY admissible route. -/
theorem transport_comp (g h : Spin) (R t u K J L : ℝ)
    (a : Admissible h R t K) (b : Admissible g t u J) (c : Admissible (g*h) R u L)
    (X : Record R) :
    transport g t u J b (transport h R t K a X) = transport (g*h) R u L c X := by
  apply record_toFamily_injective u b.2.1
  simp only [transport_toFamily, familyAction_mul]

theorem transport_identity (R t K : ℝ) (a : Admissible (1 : Spin) R t K) (X : Record R) :
    transport 1 R t K a X = restrict t R a.2.1 a.1 (admissible_radius_le 1 R t K a) X := by
  apply record_toFamily_injective t a.2.1
  simp only [transport_toFamily, familyAction_one, restrict_toFamily]

/-- Return is the SAME original family at a smaller positive radius,not a carrier automorphism. -/
theorem transport_inverse_left (g : Spin) (R t u K J : ℝ)
    (a : Admissible g R t K) (b : Admissible g⁻¹ t u J) (X : Record R) :
    transport g⁻¹ t u J b (transport g R t K a X) =
      restrict u R b.2.1 a.1
        ((admissible_radius_le g⁻¹ t u J b).trans (admissible_radius_le g R t K a)) X := by
  apply record_toFamily_injective u b.2.1
  simp only [transport_toFamily, familyAction_inverse_left, restrict_toFamily]

theorem transport_inverse_right (g : Spin) (R t u K J : ℝ)
    (a : Admissible g⁻¹ R t K) (b : Admissible g t u J) (X : Record R) :
    transport g t u J b (transport g⁻¹ R t K a X) =
      restrict u R b.2.1 a.1
        ((admissible_radius_le g t u J b).trans (admissible_radius_le g⁻¹ R t K a)) X := by
  apply record_toFamily_injective u b.2.1
  simp only [transport_toFamily, familyAction_inverse_right, restrict_toFamily]

/-- The original positive changed-frame pullback,with its original label g. -/
def changedTransport (g : Spin) (R t K : ℝ) (h : Admissible g⁻¹ R t K) : Record R →L[ℂ] Record t :=
  transport g⁻¹ R t K h

theorem changedTransport_toFamily (g : Spin) (R t K : ℝ) (h : Admissible g⁻¹ R t K)
    (X : Record R) (r : ℕ) :
    toFamily t (changedTransport g R t K h X) r =
      ((changedFrame g (r+4) r (toFamily R X r).1.1,
        changedFrame g r (r+4) (toFamily R X r).1.2),(toFamily R X r).2) := by
  have he := congrFun (transport_toFamily g⁻¹ R t K h X) r
  simpa only [changedTransport, familyAction_apply, groupedAction, active, inv_inv] using he

/-- C_g AFTER C_h is C_(h*g),with explicit reversal of the changed-frame order. -/
theorem changedTransport_comp (g h : Spin) (R t u K J L : ℝ)
    (a : Admissible h⁻¹ R t K) (b : Admissible g⁻¹ t u J) (c : Admissible (h*g)⁻¹ R u L)
    (X : Record R) :
    changedTransport g t u J b (changedTransport h R t K a X) =
      changedTransport (h*g) R u L c X := by
  apply record_toFamily_injective u b.2.1
  simp only [changedTransport, transport_toFamily]
  rw [← familyAction_mul, mul_inv_rev]

end ProjectiveTwistorEinsteinGerms.FullSpinRecordCompatibility
