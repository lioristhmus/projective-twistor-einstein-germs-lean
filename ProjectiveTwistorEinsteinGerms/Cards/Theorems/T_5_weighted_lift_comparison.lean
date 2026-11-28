module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The positive connecting relation induces equality in precisely the
trace-free Hessian quotient. This statement applies to any two actual
holomorphic lifts on a common cover. -/
def T_5_weighted_lift_comparison : Prop :=
  ∀ (R : ℝ) (n : ℕ) (r r' : WChart1) (u u' : WChart0) (A B : d5SymTF n), 1 < R →
    WConnects R (n+2) r A u → WConnects R (n+2) r' B u' →
    (WSameClass R (n+2) r r' ↔
      (Submodule.Quotient.mk B : D5Q (n+2)) = Submodule.Quotient.mk A)

end ProjectiveTwistorEinsteinGerms.Cards
