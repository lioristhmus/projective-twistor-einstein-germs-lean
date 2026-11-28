module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Choose a good chart at every point; near `z` the chosen value agrees with the value in the
chart chosen at `z`, which is differentiable at `z`. -/
theorem S_4_3_sky_glue_v1 : T_4_3_sky_glue := by
  intro ι n O σ V _ _ q hgood hind
  choose j hj using hgood
  refine ⟨fun a b z => q a b z (j a b z), fun a b => ?_,
    fun a b z i hi => hind a b z (j a b z) i (hj a b z).1.self_of_nhds hi⟩
  intro z₀
  refine (hj a b z₀).2.congr_of_eventuallyEq ?_
  filter_upwards [(hj a b z₀).1] with z hz
  exact hind a b z (j a b z) (j a b z₀) (hj a b z).1.self_of_nhds hz

end ProjectiveTwistorEinsteinGerms.Cards
