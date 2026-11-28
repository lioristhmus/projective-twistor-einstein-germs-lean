module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cauchy_hit_base_fderiv

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

theorem S_5_3_cauchy_hit_base_fderiv_v1.main (c : Bool × Bool) (w : Fin 5 → ℂ) :
    HasFDerivAt (hitBase c) (ContinuousLinearMap.pi (fun j : Index => hitCoordCLM c j)) w := by
  let L := ContinuousLinearMap.pi (fun j : Index => hitCoordCLM c j)
  have read : (L : (Fin 5 → ℂ) → Point) = hitBase c := by
    funext v j
    change hitCoordCLM c j v = hitBase c v j
    unfold hitCoordCLM hitBase
    split_ifs <;> simp
  rw [← read]
  exact L.hasFDerivAt

theorem S_5_3_cauchy_hit_base_fderiv_v1 : T_5_3_cauchy_hit_base_fderiv :=
  @S_5_3_cauchy_hit_base_fderiv_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
