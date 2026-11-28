module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Trace reversal in de Donder gauge (manuscript 2987–2988): if `h̄` is holomorphic and
symmetric on an open set `U`, satisfies the gauge `∂^a h̄_ab = 0` and `□ h̄ = −2T` there,
then `h = h̄ − ½ (tr h̄) η` has `𝖱(h) = T − ½ (tr T) η` on `U`. -/
def T_c_1_trace_reversal : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (U : Set C1Pt) (hb T : C1Field), IsOpen U → DifferentiableOn ℂ hb U →
      IsC1Symmetric hb U → (∀ x ∈ U, ∀ b, c1Div ε hb b x = 0) →
      (∀ x ∈ U, ∀ a b, c1Box ε (c1Comp hb a b) x = -2 * T x a b) →
        ∀ x ∈ U, c1LinRicci ε (c1TraceReverse ε hb) x = c1TraceReverse ε T x

end ProjectiveTwistorEinsteinGerms.Cards
