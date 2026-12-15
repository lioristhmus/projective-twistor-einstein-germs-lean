module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Topology TopologicalSpace

theorem S_4_2_sky_open_presentation_v1 : T_4_2_sky_open_presentation := by
  have cover (x : SkySpinPoint) : ∃ a b z, skySpinChart a b z = x := by
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep (s := skySpinSetoid) x
    exact ⟨a,b,z,rfl⟩
  refine ⟨fun a b z c d w => ⟨Quotient.exact,fun h =>
    @Quotient.sound _ skySpinSetoid ((a,b),z) ((c,d),w) h⟩,?_,cover,?_,?_,?_,?_⟩
  · exact fun a b => continuous_def.mpr fun _ h => h a b
  · rintro ⟨dom,hdom,hinv⟩
    rfl
  · intro V
    ext x
    obtain ⟨a,b,z,rfl⟩ := cover x
    rfl
  · intro V W
    constructor
    · exact fun h a b z hz => @h (skySpinChart a b z) hz
    · intro h x
      obtain ⟨a,b,z,rfl⟩ := cover x
      exact fun hz => @h a b z hz
  · intro κ V U
    constructor
    · exact fun h a b z => h (skySpinChart a b z)
    · intro h x
      obtain ⟨a,b,z,rfl⟩ := cover x
      exact h a b z
end ProjectiveTwistorEinsteinGerms.Cards
