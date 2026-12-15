module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_sections_glue
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

theorem S_4_3_atlas_sections_glue_v1 : T_4_3_atlas_sections_glue := by
  intro ι κ U O φ O' φ' hat j₀ A D j h hg hcomp V
  classical
  let f := fun u : ι × (Fin 5 → ℂ) =>
    if hA : ∃ a, u.2 ∈ D u.1 a then
      (j u.1 hA.choose,h u.1 hA.choose u.2) else (j₀,0)
  have chosen (i : ι) (y : Fin 5 → ℂ) (hy : y ∈ V i) :
      ∃ a, y ∈ D i a ∧ f (i,y) = (j i a,h i a y) := by
    have hA : ∃ a, y ∈ D i a := Set.mem_iUnion.mp hy
    exact ⟨hA.choose,hA.choose_spec,by simp [f,hA]⟩
  have domains (i : ι) : IsOpen (V i) ∧ V i ⊆ U i := by
    refine ⟨isOpen_iUnion fun a => (hg i a).1,?_⟩
    intro y hy
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    exact (hg i a).2.1 ha
  have matchChart (i : ι) (a : A i) (y : Fin 5 → ℂ) (hy : y ∈ D i a) :
      AtlasSame O' φ' (f (i,y)) (j i a,h i a y) := by
    obtain ⟨b,hb,he⟩ := chosen i y (Set.mem_iUnion.mpr ⟨a,hy⟩)
    rw [he]
    have hU := (hg i a).2.1 hy
    apply hcomp i i b a y y hb hy
    exact ⟨(hat.2.2.1 i).1 ▸ hU,(hat.2.2.1 i).2 y hU⟩
  refine ⟨f,domains,⟨?_,?_⟩,matchChart⟩
  · intro u v hu hv huv
    obtain ⟨a,ha,hea⟩ := chosen u.1 u.2 hu
    obtain ⟨b,hb,heb⟩ := chosen v.1 v.2 hv
    rw [show f u = _ from hea,show f v = _ from heb]
    exact hcomp _ _ _ _ _ _ ha hb huv
  · intro u hu
    obtain ⟨a,ha,_⟩ := chosen u.1 u.2 hu
    have hn : ∀ᶠ y in 𝓝 u.2, y ∈ D u.1 a := (hg u.1 a).1.mem_nhds ha
    have he := hn.mono fun y hy => matchChart u.1 a y hy
    refine ⟨j u.1 a,he.mono fun _ h' => h'.1,?_⟩
    exact ((hg u.1 a).2.2.differentiableAt hn).congr_of_eventuallyEq (he.mono fun _ hh => hh.2)

end ProjectiveTwistorEinsteinGerms.Cards

