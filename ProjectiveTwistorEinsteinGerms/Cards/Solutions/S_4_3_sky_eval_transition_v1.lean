module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_eval_transition

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem same_symm_for_eval {ι : Type} {U O φ} (hA : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ hA.2.2.2.2.1 p.1 q.1 hm, he ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 hm⟩

private theorem same_trans_for_eval {ι : Type} {U O φ} (hA : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h₁
  obtain ⟨hn,hf⟩ := h₂
  obtain ⟨ho,hcomp⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hm (by rwa [he])
  exact ⟨ho,hcomp.symm.trans (by rwa [he])⟩

private theorem untwisted_projective_eval {V : Type} (D : Bool → ℂ → Prop) (f : Bool → ℂ → V)
    (h : ∀ w, w ≠ 0 → D false w → D true w⁻¹ → f false w = f true w⁻¹)
    {a a' : Bool} {w w' : ℂ} (he : P1Same a w a' w') (hw : D a w) (hw' : D a' w') :
    f a w = f a' w' := by
  rcases he with ⟨rfl,rfl⟩ | ⟨hne,hn,rfl⟩
  · rfl
  cases a <;> cases a'
  · exact (hne rfl).elim
  · exact h w hn hw hw'
  · have hx : D true w⁻¹⁻¹ := by simpa only [inv_inv] using hw
    simpa only [inv_inv] using (h w⁻¹ (inv_ne_zero hn) hw' hx).symm
  · exact (hne rfl).elim

theorem S_4_3_sky_eval_transition_v1 : T_4_3_sky_eval_transition := by
  intro ι U O φ Q G E hA hChart hEmbed hE a b a' b' z z' i j y y' h₁ h₂ h₃
  obtain ⟨w₁,w₂⟩ := z
  obtain ⟨w₁',w₂'⟩ := z'
  have hleft := same_trans_for_eval hA h₁ h₃
  have hmatch := same_trans_for_eval hA hleft (same_symm_for_eval hA h₂)
  obtain ⟨hm₁,hm₂⟩ := hEmbed.1 a b (w₁,w₂) a' b' (w₁',w₂') hmatch
  have hm : AtlasSame O φ (Q a' b (w₁',w₂)) (Q a' b' (w₁',w₂')) :=
    hChart a' b (w₁',w₂) a' b' (w₁',w₂') ⟨Or.inl ⟨rfl,rfl⟩,hm₂⟩
  have hmid := same_trans_for_eval hA hm h₂
  apply Matrix.ext
  intro l k
  have hE₁ : E k a b (w₁,w₂) j = E k a' b (w₁',w₂) j := by
    refine untwisted_projective_eval (fun a w => AtlasInChart O (Q a b (w,w₂)) j)
      (fun a w => E k a b (w,w₂) j) ?_ hm₁ hleft.1 hmid.1
    intro w hn hw hw'
    simpa only [zpow_zero,one_smul] using (hE k).2.2.1 b (w,w₂) j hn hw hw'
  have hE₂ : E k a' b (w₁',w₂) j = E k a' b' (w₁',w₂') j := by
    refine untwisted_projective_eval (fun b w => AtlasInChart O (Q a' b (w₁',w)) j)
      (fun b w => E k a' b (w₁',w) j) ?_ hm₂ hmid.1 h₂.1
    intro w hn hw hw'
    simpa only [zpow_zero,one_smul] using (hE k).2.2.2 a' (w₁',w) j hn hw hw'
  have hcoord : atlasCoord φ (Q a b (w₁,w₂)) i = y := h₁.2
  have h := (hE k).2.1 a b (w₁,w₂) i j h₁.1 hleft.1
  rw [hcoord] at h
  exact congrFun ((hE₁.trans hE₂).symm.trans h) l

end ProjectiveTwistorEinsteinGerms.Cards
