module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Expansion of the diagonal mixed evaluation over all slot assignments:
`U(ξ^n, π^m) = Σ_{s,t} (Π_i ξ_{s i}) (Π_i π_{t i}) U_{#s, #t}`, where `#s` counts the
slots equal to one and `U_{a,j}` is the mixed component. -/
def T_3_1_residue_eval_expansion : Prop :=
  ∀ (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (ξ π : Spinor.Space ℂ),
    Spinor.mixedEvaluation ℂ n m ξ π U =
      ∑ s : Fin n → Fin 2, ∑ t : Fin m → Fin 2,
        (∏ i, ξ (s i)) * (∏ i, π (t i)) *
          Spinor.mixedComponent ℂ n m (Spinor.onesCount s) (Spinor.onesCount t) U

end ProjectiveTwistorEinsteinGerms.Cards
