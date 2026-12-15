module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_top_horizontal_base_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

theorem S_j_6e_h4e_top_horizontal_base_v1_v1 : T_j_6e_h4e_top_horizontal_base_v1 := by
  intro ιO ιE ιB ιL κQ κL CO CB CL CQ f fE α leg fromE toL hf hleg hfrom hto mid outer
  have hm : mid.base = α.base ∘ f.base := by
    funext x
    change leg.base (fE.base x) = α.base (f.base x)
    rw [hf, hleg]
  have ho : outer.base = α.base ∘ f.base := by
    funext x
    change toL.base (α.base (f.base (fromE.base x))) = α.base (f.base x)
    simp only [hfrom, hto, id_eq]
  exact ⟨hm, ho, congrFun hm 0, congrFun ho 0⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
