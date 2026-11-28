module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_spatial_homogeneous
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor

/-- Internal auxiliary card (Appendix C.1): evaluating the degree-`n` homogeneous part of the
spatial Taylor series of an analytic germ at `x` gives the `n`-th Taylor coefficient of
`t ↦ f (t • x)`. -/
def T_c_1_spatial_radial_eval : Prop :=
  ∀ (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) (x : Point),
    MvPolynomial.eval x (appendixCSpatialHomogeneous n (taylor f hf)) =
      ampTaylorCoeff (fun t : ℂ => f (t • x)) n

end ProjectiveTwistorEinsteinGerms.Cards
