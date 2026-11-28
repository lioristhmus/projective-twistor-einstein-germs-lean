module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_metric_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_metric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The change matrix `M` of `T_4_3_frame_change` satisfies the hypotheses of
`T_4_3_frame_change_metric` at every point near the mark (the relation `ξ = M ξ'` holds near
each such point because it holds near the mark). -/
theorem S_4_3_frame_metric_unique_v1 (h₁ : T_4_3_frame_change)
    (h₂ : T_4_3_frame_change_metric) : T_4_3_frame_metric_unique := by
  intro Λ ι U O φ α c Q G H I Y T hD E E' A A' ιI ξ ιI' ξ' Hm Hm' hf hf'
  obtain ⟨M, hM⟩ := h₁ Λ ι U O φ α c Q G H I Y T hD E E' A A' ιI ξ ιI' ξ' Hm Hm' hf hf'
  filter_upwards [hM, hM.eventually_nhds, hf'] with x hx hx2 hfx'
  exact h₂ A A' ξ ξ' Hm Hm' M x hfx'.2.1 hx.1 (hx2.mono fun y hy => hy.2.1) hx.2.2.1 hx.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
