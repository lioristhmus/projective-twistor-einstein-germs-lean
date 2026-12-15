module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_abelian_cover_primitives
public import Mathlib.CategoryTheory.Sites.Sheaf

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CategoryTheory TopologicalSpace Opposite
open scoped Classical

/-- Every additive holomorphic normal cocycle on an open cover of the polarized
central Legendrian sky has a primitive on that cover. The sheaf is presented
by the original normal quotient, open section predicate and restrictions. -/
def T_d_7_raw_central_normal_cover_primitives : Prop :=
  ∀ (ι : Type) (seed : RawCentralContactSeed ι),
    let G := ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
    ∃ (N : Sheaf (Opens.grothendieckTopology SkySpinPoint) AddCommGrpCat.{0})
      (M : Opens SkySpinPoint → Submodule ℂ G)
      (e : ∀ V, N.obj.obj (op V) ≃+ M V),
      (∀ V s, s ∈ M V ↔ IsSkyNormalOn seed.O seed.phi seed.sky (skyOpenPatchOfOpen V) s) ∧
      (∀ (V W : Opens SkySpinPoint) (h : V ≤ W) (s : N.obj.obj (op W)) a b z A,
        (e V (N.obj.map (homOfLE h).op s)).val a b z A =
          if skySpinChart a b z ∈ V ∧ AtlasInChart seed.O (seed.sky a b z) A then
            (e W s).val a b z A else 0) ∧ HasOpenCoverPrimitives N.obj

end ProjectiveTwistorEinsteinGerms.Cards
