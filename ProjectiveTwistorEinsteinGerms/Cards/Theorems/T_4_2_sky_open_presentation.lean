module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Topology TopologicalSpace

/-- The four spin charts cover precisely the projective sky, with exactly the two
inversion identifications. Opens, inclusions and arbitrary covers may be read in
them without introducing or losing a representative. -/
def T_4_2_sky_open_presentation : Prop :=
  (∀ a b z a' b' z', skySpinChart a b z = skySpinChart a' b' z' ↔ P1P1Same a b z a' b' z') ∧
  (∀ a b, Continuous (skySpinChart a b)) ∧
  (∀ x : SkySpinPoint, ∃ a b z, skySpinChart a b z = x) ∧
  (∀ W : SkyOpenPatch, skyOpenPatchOfOpen (skyOpenOfPatch W) = W) ∧
  (∀ V : Opens SkySpinPoint, skyOpenOfPatch (skyOpenPatchOfOpen V) = V) ∧
  (∀ V W : SkyOpenPatch, skyOpenOfPatch V ≤ skyOpenOfPatch W ↔ ∀ a b, V.domain a b ⊆ W.domain a b) ∧
  ∀ (κ : Type) (V : Opens SkySpinPoint) (U : κ → Opens SkySpinPoint),
    (∀ x ∈ V, ∃ i, x ∈ U i) ↔
      ∀ a b z, z ∈ (skyOpenPatchOfOpen V).domain a b → ∃ i, z ∈ (skyOpenPatchOfOpen (U i)).domain a b
end ProjectiveTwistorEinsteinGerms.Cards
