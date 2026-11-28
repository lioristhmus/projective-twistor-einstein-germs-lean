module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_span
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- At every `x` near the mark, `DH = DI = 0` along each `q`-fiber direction in a chart that
contains a neighborhood (`T_4_3_frame_parallel_fiber`, with `Hm`, `ιI` differentiable by
`T_4_3_frame_pointwise_data`); these directions span (`T_4_3_qfiber_span`), so the relations
hold in every direction (`T_4_3_frame_parallel_span`). -/
theorem S_4_3_frame_parallel_all_v1 (h₁ : T_4_3_qfiber_span) (h₂ : T_4_3_frame_pointwise_data)
    (h₃ : T_4_3_frame_parallel_fiber) (h₄ : T_4_3_frame_parallel_span) :
    T_4_3_frame_parallel_all := by
  intro Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hf
  have hinc : IsSkyIncidence U O φ α c Q := hD.1
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  have hspan := h₁ ι U O φ α c Q hinc
  have hpd := h₂ Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hf
  filter_upwards [hspan, hpd, hf, hf.eventually_nhds] with x hsx hpx hfx hfnx
  intro v
  refine h₄ A ιI Hm x _ hsx ?_ v
  intro u hu
  obtain ⟨a, b, z, i, w, hev, hdc, hker⟩ := hu
  have hin : AtlasInChart O (Q x a b z) i := hev.self_of_nhds
  have hcU : atlasCoord φ (Q x a b z) i ∈ U i :=
    (hatlas.2.1 i (Q x a b z).1).2 (hatlas.2.2.2.2.1 (Q x a b z).1 i hin)
  have hHc : ∀ a' b', DifferentiableAt ℂ (fun y => H i y a' b') (atlasCoord φ (Q x a b z) i) :=
    fun a' b' => (hD.2.2.1.1 i a' b').differentiableAt ((hatlas.1 i).mem_nhds hcU)
  have hIc : DifferentiableAt ℂ (I i) (atlasCoord φ (Q x a b z) i) :=
    (hD.2.2.2.1.1 i).differentiableAt ((hatlas.1 i).mem_nhds hcU)
  have hnear : ∀ᶠ q in nhds (x, z),
      (∀ k l, Hm q.1 k l = bundleForm (H i (atlasCoord φ (Q q.1 a b q.2) i))
        (E q.1 k a b q.2 i) (E q.1 l a b q.2 i)) ∧
      I i (atlasCoord φ (Q q.1 a b q.2) i) = ∑ k, ιI q.1 k • E q.1 k a b q.2 i := by
    have h1 := (continuousAt_fst (p := (x, z)) :
      Filter.Tendsto Prod.fst (nhds (x, z)) (nhds x)).eventually hfnx
    filter_upwards [h1, hev] with q hq1 hq2
    exact ⟨(hq1.2.2.2 a b q.2 i hq2).2.2.2.2.1, (hq1.2.2.2 a b q.2 i hq2).2.2.1⟩
  exact h₃ (H i) (I i) (fun q => atlasCoord φ (Q q.1 a b q.2) i)
    (fun k q => E q.1 k a b q.2 i) A ιI Hm (x, z) u w hdc hHc hIc
    (hfx.2.2.2 a b z i hin).2.1 hpx.2.2.2.2.2.2.1 hpx.2.2.2.2.2.2.2 (hfx.2.2.2 a b z i hin).1
    hnear hker (fun k => (hfx.2.2.2 a b z i hin).2.2.2.2.2 u w hker k)

end ProjectiveTwistorEinsteinGerms.Cards
