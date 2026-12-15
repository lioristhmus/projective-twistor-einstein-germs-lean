module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_reference_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Falling-factorial binomial coefficient. The top index is allowed to be negative. -/
def h5PiBinom (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (a - (k : ℂ)) * h5PiBinom a k / ((k : ℂ) + 1)

/-- The normal-symbol coordinate change for π inversion in the fixed O(-2)
frame. The point map is directed from the target operator chart to its source.
For an input component of degree e, the r-th drop uses the binomial (e+1,r). -/
def h5PiRefDrop (m : ℤ) (P : F1DropSym) : F1DropSym :=
  fun k y p =>
    ∑ r ∈ Finset.range (k + 1),
      (-y 2) ^ (k - r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k - r) *
        (f1DP 2)^[k - r] (f1Piece P r) (h5PiRefPhase (y,p))

/-- The same substitution on integer-graded total symbols of order at most m. -/
def h5PiRefOp (m : ℤ) (P : F1ZSym) : F1ZSym :=
  f1OfDrop m (h5PiRefDrop m (f1ToDrop m P))

end ProjectiveTwistorEinsteinGerms.Cards
end
