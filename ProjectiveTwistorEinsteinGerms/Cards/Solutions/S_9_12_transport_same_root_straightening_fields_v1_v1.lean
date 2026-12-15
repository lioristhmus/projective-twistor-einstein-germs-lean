module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_transport_same_root_straightening_fields_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

theorem S_9_12_transport_same_root_straightening_fields_v1_v1 :
    T_9_12_transport_same_root_straightening_fields_v1 := by
  intro ι α Q x R_chosen R_source hX hI hV hStd hStr c hc
  obtain ⟨q₀,V,rZ,rTheta,phase,straight,inv,hSub,hLocal⟩ := hStr c (hX c hc)
  refine ⟨q₀,V,rZ,rTheta,phase,straight,inv,?_,?_⟩
  · rwa [hV c]
  · rwa [hI c,hStd c]

end ProjectiveTwistorEinsteinGerms.Cards

end
