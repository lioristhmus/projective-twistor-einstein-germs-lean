module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_additive_open_sieve_gluing
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open CategoryTheory TopologicalSpace Opposite

theorem S_4_2_additive_open_sieve_gluing_v1 : T_4_2_additive_open_sieve_gluing := by
  classical
  intro X inst P glue E W S covers x matchOn
  let I := Σ V : Opens X, {f : V ⟶ W // S f}
  let U (i : I) := i.1
  let inc (i : I) : U i ≤ W := leOfHom i.2.val
  have cover : ∀ p ∈ W, ∃ i, p ∈ U i := by
    intro p hp
    obtain ⟨V,f,hf,hpV⟩ := covers p hp
    exact ⟨⟨V,f,hf⟩,hpV⟩
  let loc (i : I) : E ⟶ P.obj (op (U i)) := x i.2.val i.2.property
  have compatible (b : E) (i j : I) :
      P.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (loc i b) =
        P.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (loc j b) := by
    have eqn := matchOn (homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
      (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) i.2.property j.2.property (Subsingleton.elim _ _)
    exact congrArg (fun h : E ⟶ P.obj (op (U i ⊓ U j)) => h b) eqn
  choose sectionAt spec using fun b : E => (glue W I U inc cover (fun i => loc i b) (compatible b)).exists
  have unique (b : E) (u : P.obj (op W)) (hu : ∀ i, P.map (homOfLE (inc i)).op u = loc i b) :
      u = sectionAt b := (glue W I U inc cover (fun i => loc i b) (compatible b)).unique hu (spec b)
  let g : E →+ P.obj (op W) := {
    toFun := sectionAt
    map_zero' := (unique 0 0 (fun i => by simp)).symm
    map_add' := fun a b => (unique (a+b) (sectionAt a + sectionAt b) (fun i => by
      rw [map_add,spec,spec,map_add])).symm }
  refine ⟨AddCommGrpCat.ofHom g,?_,?_⟩
  · intro V f hf
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro b
    exact spec b (⟨V,f,hf⟩ : I)
  · intro h hh
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro b
    apply unique
    intro i
    exact congrArg (fun t : E ⟶ P.obj (op (U i)) => t b) (hh i.2.val i.2.property)
end ProjectiveTwistorEinsteinGerms.Cards
