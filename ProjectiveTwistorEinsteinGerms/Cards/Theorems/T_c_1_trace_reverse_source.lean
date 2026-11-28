module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Algebra of trace reversal in dimension four (manuscript 2957–2959): it is an
involution, and on an open set where `S` is holomorphic, `S` is conserved
(`∂^a S_ab = ½ ∂_b tr S`) exactly when `T = S − ½ (tr S) η` is divergence free. -/
def T_c_1_trace_reverse_source : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    (∀ S : C1Field, c1TraceReverse ε (c1TraceReverse ε S) = S) ∧
    ∀ (U : Set C1Pt) (S : C1Field), IsOpen U → DifferentiableOn ℂ S U →
      (IsC1Conserved ε S U ↔ ∀ x ∈ U, ∀ b, c1Div ε (c1TraceReverse ε S) b x = 0)

end ProjectiveTwistorEinsteinGerms.Cards
