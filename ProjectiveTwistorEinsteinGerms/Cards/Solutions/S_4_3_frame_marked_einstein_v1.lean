module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_marked_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_einstein_local

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The pointwise data (`T_4_3_frame_pointwise_data`) and `DH = DI = 0`
(`T_4_3_frame_parallel_all`) near the mark, with the frame's differentiability and the
regular-normal conditions, are the hypotheses of `T_4_3_frame_einstein_local`; the value at the
mark is the object's marking condition. -/
theorem S_4_3_frame_marked_einstein_v1 (h₁ : T_4_3_frame_pointwise_data)
    (h₂ : T_4_3_frame_parallel_all) (h₃ : T_4_3_frame_einstein_local) :
    T_4_3_frame_marked_einstein := by
  intro Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hev h0
  have hf := hev.mono fun x hx => hx.1
  have hp := h₁ Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hf
  have hq := h₂ Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hf
  obtain ⟨han, hsym, hric⟩ := h₃ Λ A ιI ξ Hm (by
    filter_upwards [hev, hp, hq] with x hx hpx hqx
    exact ⟨hx.1.2.1, hx.1.2.2.1, hpx.2.2.2.2.2.2.1, hpx.2.2.2.2.2.2.2, hpx.1, hpx.2.1,
      hpx.2.2.1, hpx.2.2.2.1, hpx.2.2.2.2.1, hpx.2.2.2.2.2.1, hqx, hx.2⟩)
  exact ⟨han, hsym, h0, hric⟩

end ProjectiveTwistorEinsteinGerms.Cards
