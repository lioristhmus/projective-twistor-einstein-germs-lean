module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option autoImplicit false

theorem S_6_2_moser_overlap_atlas_same_v1 : T_6_2_moser_overlap_atlas_same := by
  intro ι V O φ M J left v w hv hw S ψ forward
  constructor
  · rintro ⟨⟨_,inside,⟨u,hu,read⟩⟩,image⟩
    refine ⟨inside,?_⟩
    change M w.1 u = φ v.1 w.1 (M v.1 v.2) at read
    change J w.1 (φ v.1 w.1 (M v.1 v.2)) = w.2 at image
    change φ v.1 w.1 (M v.1 v.2) = M w.1 w.2
    have pointEq : u = w.2 :=
      (left w.1 u hu).symm.trans ((congrArg (J w.1) read).trans image)
    exact read.symm.trans (congrArg (M w.1) pointEq)
  · rintro ⟨inside,image⟩
    change φ v.1 w.1 (M v.1 v.2) = M w.1 w.2 at image
    exact ⟨⟨hv,inside,⟨w.2,hw,image.symm⟩⟩,
      (congrArg (J w.1) image).trans (left w.1 w.2 hw)⟩

end ProjectiveTwistorEinsteinGerms.Cards
