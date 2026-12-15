module
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Algebra.Category.Grp.Basic
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open CategoryTheory TopologicalSpace Opposite

/-- Restriction in an abelian presheaf to an included open. -/
def skyAbRestrict {X : Type} [TopologicalSpace X] (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0})
    {V W : Opens X} (h : V ≤ W) (s : P.obj (op W)) : P.obj (op V) :=
  P.map (homOfLE h).op s

/-- On every open cover of the entire space, every additive one-cocycle is
a coboundary on the original cover. Triple overlaps are parenthesized on the left. -/
def HasOpenCoverPrimitives {X : Type} [TopologicalSpace X]
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}) : Prop :=
  ∀ (κ : Type) (U : κ → Opens X), (∀ x, ∃ i, x ∈ U i) →
    ∀ C : ∀ i j, P.obj (op (U i ⊓ U j)),
    (∀ i j k, let V := (U i ⊓ U j) ⊓ U k
      skyAbRestrict P (V := V) inf_le_left (C i j) +
        skyAbRestrict P (V := V) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C j k) =
        skyAbRestrict P (V := V) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (C i k)) →
    ∃ s : ∀ i, P.obj (op (U i)), ∀ i j,
      C i j = skyAbRestrict P inf_le_right (s j) - skyAbRestrict P inf_le_left (s i)
end ProjectiveTwistorEinsteinGerms.Cards
