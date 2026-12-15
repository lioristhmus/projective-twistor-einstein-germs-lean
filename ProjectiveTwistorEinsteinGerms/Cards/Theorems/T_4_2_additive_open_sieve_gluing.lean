module
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open CategoryTheory TopologicalSpace Opposite

/-- Unique gluing of abelian-group sections on ordinary open covers with agreement
on binary intersections implies Mathlib's representable sheaf condition on every
covering sieve of the standard Grothendieck topology. -/
def T_4_2_additive_open_sieve_gluing : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}),
    (∀ (W : Opens X) (ι : Type) (U : ι → Opens X) (inc : ∀ i, U i ≤ W),
      (∀ x ∈ W, ∃ i, x ∈ U i) →
      ∀ s : ∀ i, P.obj (op (U i)),
      (∀ i j, P.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
        P.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) →
      ∃! u : P.obj (op W), ∀ i, P.map (homOfLE (inc i)).op u = s i) →
    Presheaf.IsSheaf (Opens.grothendieckTopology X) P
end ProjectiveTwistorEinsteinGerms.Cards
