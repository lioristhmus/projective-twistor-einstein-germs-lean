module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_i_reconstruction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_marked_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_metric_unique

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Assembly of 4.3 (i): the frame of the object recovers `rayMetric A ξ Hm`, which is a
marked Einstein germ by `T_4_3_frame_marked_einstein`; two recovered germs agree with the
metrics of their frames, which agree by `T_4_3_frame_metric_unique`. -/
theorem S_4_3_i_reconstruction_v1 (h₁ : T_4_3_frame_marked_einstein)
    (h₂ : T_4_3_frame_metric_unique) : T_4_3_i_reconstruction := by
  rintro Λ ι - ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩ hS
  have hS' : IsRayObject Λ U O φ α c Q G H I Y T := hS
  obtain ⟨hD, ⟨E, A, ιI, ξ, Hm, hev, h0⟩, -, -⟩ := hS'
  refine ⟨⟨rayMetric A ξ Hm, ?_, h₁ Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hev h0⟩, ?_⟩
  · show RayRecovers O φ Q G H I Y T (rayMetric A ξ Hm)
    exact ⟨E, A, ιI, ξ, Hm, hev.mono fun x hx => hx.1, Filter.EventuallyEq.rfl⟩
  · intro g g' hg hg'
    have hg₁ : RayRecovers O φ Q G H I Y T g := hg
    have hg₂ : RayRecovers O φ Q G H I Y T g' := hg'
    obtain ⟨E₁, A₁, ιI₁, ξ₁, Hm₁, hf₁, he₁⟩ := hg₁
    obtain ⟨E₂, A₂, ιI₂, ξ₂, Hm₂, hf₂, he₂⟩ := hg₂
    exact he₁.trans ((h₂ Λ ι U O φ α c Q G H I Y T hD E₁ E₂ A₁ A₂ ιI₁ ξ₁ ιI₂ ξ₂ Hm₁ Hm₂
      hf₁ hf₂).trans he₂.symm)

end ProjectiveTwistorEinsteinGerms.Cards
