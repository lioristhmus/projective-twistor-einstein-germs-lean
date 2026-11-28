module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Taylor coefficients commute with continuous linear maps: if `f : ℂ → E` is analytic at `0`
(`E` complete) and `L : E →L[ℂ] F`, then `a_n(L ∘ f) = L (a_n f)` for every `n`. With
`E = ι → ℂ` and `L` a coordinate projection this reads vector-valued coefficients
componentwise. -/
def T_6_jet_coeff_clm_comp : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (f : ℂ → E), AnalyticAt ℂ f 0 →
      ∀ n : ℕ, ampTaylorCoeff (fun ε => L (f ε)) n = L (ampTaylorCoeff f n)

end ProjectiveTwistorEinsteinGerms.Cards
