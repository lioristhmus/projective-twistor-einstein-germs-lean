module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_inverse_overlap
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

theorem S_4_3_plaque_inverse_overlap_v1 : T_4_3_plaque_inverse_overlap := by
  intro ι κ U O φ O' φ' i j k l x₀ z₀ f h bk ha hcent hcomp hinv
  have hhood : ∀ᶠ x in 𝓝 x₀, x ∈ O i j := (ha.2.1 i j).1.mem_nhds hcent.1
  have hto : Tendsto (φ i j) (𝓝 x₀) (𝓝 z₀) := by
    rw [← show φ i j x₀ = z₀ from hcent.2]
    exact ((ha.2.2.2.1 i j).differentiableAt hhood).continuousAt.tendsto
  have gr : Tendsto (fun x => (x,φ i j x)) (𝓝 x₀) (𝓝 (x₀,z₀)) := tendsto_id.prodMk_nhds hto
  have hfirst : ∀ᶠ x in 𝓝 x₀, x ∈ O i j ∧ bk (h (φ i j x)) = φ i j x ∧
      φ' k l (f x) = h (φ i j x) := by
    filter_upwards [hhood,hto.eventually hinv,gr.eventually hcomp] with x hx hbk h
    exact ⟨hx,hbk,(h ⟨hx,rfl⟩).2⟩
  filter_upwards [(continuous_fst.continuousAt (x := (x₀,z₀))).tendsto.eventually hfirst,
    (continuous_snd.continuousAt (x := (x₀,z₀))).tendsto.eventually hinv] with u h₁ h₂
  intro he
  refine ⟨h₁.1,h₁.2.1.symm.trans ((congrArg bk (h₁.2.2.symm.trans he.2)).trans h₂)⟩

end ProjectiveTwistorEinsteinGerms.Cards
