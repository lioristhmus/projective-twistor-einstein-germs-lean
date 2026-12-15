module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Matrix

/-- With the same finite metric value, changes of both tangent vectors in the
highest square-zero class linearize the pulled-back metric at its residue. -/
def T_9_7_top_order_flat_pullback_linearization_v1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ℕ)
    (M : Matrix ι ι (JetAlgebra (N + 1))) (η : Matrix ι ι ℂ)
    (U U' V V' : ι → JetAlgebra (N + 1)) (u v du dv : ι → ℂ),
    (∀ a b, residue (N + 1) (M a b) = η a b) →
    (∀ a, residue (N + 1) (U a) = u a) →
    (∀ b, residue (N + 1) (V' b) = v b) →
    (∀ a, U' a = U a + du a • highestGenerator N) →
    (∀ b, V' b = V b + dv b • highestGenerator N) →
    dotProduct U' (M.mulVec V') = dotProduct U (M.mulVec V) →
    dotProduct du (η.mulVec v) + dotProduct u (η.mulVec dv) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
