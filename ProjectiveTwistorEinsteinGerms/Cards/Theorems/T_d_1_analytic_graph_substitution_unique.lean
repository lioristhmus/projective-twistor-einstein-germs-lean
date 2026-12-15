module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A map from the analytic chart is determined by its tangential pullback and the
images of the normal coordinates, provided those images lie in a nilpotent ideal. -/
def T_d_1_analytic_graph_substitution_unique : Prop :=
  ∀ {E ι R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℂ R] (q : E) (g : E → ι → ℂ) (hg : AnalyticAt ℂ g q)
    (I : Ideal R) (_hI : IsNilpotent I) (F G : D1AnalyticGerm (q, g q) →ₐ[ℂ] R),
    (∀ b, F (d1_analyticGraph_parameters q (g q) b) = G (d1_analyticGraph_parameters q (g q) b)) →
    (∀ i, F (d1_analyticGraph_normal g hg i) = G (d1_analyticGraph_normal g hg i)) →
    (∀ i, F (d1_analyticGraph_normal g hg i) ∈ I) → F = G

end ProjectiveTwistorEinsteinGerms.Cards
