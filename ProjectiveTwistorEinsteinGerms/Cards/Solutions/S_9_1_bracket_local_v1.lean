module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_bracket_local
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_1_bracket_local_v1.partial_eqOn (U : Set P9Pt) (hU : IsOpen U)
    (f f' : P9Pt → ℂ) (hf : Set.EqOn f f' U) (i : Fin 5) :
    Set.EqOn (p9D i f) (p9D i f') U := by
  intro x hx
  have hev : f =ᶠ[nhds x] f' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hf
  simp only [p9D, hev.fderiv_eq]

theorem S_9_1_bracket_local_v1 : T_9_1_bracket_local := by
  unfold T_9_1_bracket_local
  intro U h h' k k' hU hh hk
  have dh := S_9_1_bracket_local_v1.partial_eqOn U hU h h' hh
  have dk := S_9_1_bracket_local_v1.partial_eqOn U hU k k' hk
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [p9Bracket, p9ContactField, dh 0 hx, dh 1 hx, dh 2 hx, dh 3 hx, dh 4 hx,
      dk 0 hx, dk 1 hx, dk 2 hx, dk 3 hx, dk 4 hx, hh hx, hk hx]
  · have d3 := S_9_1_bracket_local_v1.partial_eqOn U hU _ _ (dh 3)
    simp only [p9Obstruction, d3 0 hx, d3 1 hx]

end ProjectiveTwistorEinsteinGerms.Cards
