module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_patch_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_sections_glue

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem patch_inv_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem patch_inv_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

theorem S_4_3_atlas_patch_inverse_v1 (hglue : T_4_3_atlas_sections_glue) :
    T_4_3_atlas_patch_inverse := by
  intro ι κ A i₀ j₀ U O φ U' O' φ' i j D D' h k ha hb hd hk kh hc V W
  let P := fun s : ι => {a : A // i a = s}
  let Q := fun t : κ => {a : A // j a = t}
  obtain ⟨f,hV,hm,hrep⟩ := hglue ι κ U O φ O' φ' ha j₀ P
    (fun _ a => D a.val) (fun _ a => j a.val) (fun _ a => h a.val)
    (fun s a => ⟨(hd a.val).1,by simpa only [← a.property] using (hd a.val).2.1,(hd a.val).2.2.1⟩)
    (by
      intro s s' a b x y hx hy hxy
      exact (hc a.val b.val x y hx hy).1 (by simpa only [a.property,b.property] using hxy))
  obtain ⟨g,hW,hn,hrev⟩ := hglue κ ι U' O' φ' O φ hb i₀ Q
    (fun _ a => D' a.val) (fun _ a => i a.val) (fun _ a => k a.val)
    (fun s a => ⟨(hd a.val).2.2.2.1,by simpa only [← a.property] using (hd a.val).2.2.2.2.1,
      (hd a.val).2.2.2.2.2⟩)
    (by
      intro s s' a b x y hx hy hxy
      obtain ⟨ha₁,ea⟩ := kh a.val x hx
      obtain ⟨hb₁,eb⟩ := kh b.val y hy
      apply (hc a.val b.val _ _ ha₁ hb₁).2
      simpa only [a.property,b.property,ea,eb] using hxy)
  have hf (a : A) (x) (hx : x ∈ D a) : AtlasSame O' φ' (f (i a,x)) (j a,h a x) :=
    hrep (i a) ⟨a,rfl⟩ x hx
  have hg (a : A) (z) (hz : z ∈ D' a) : AtlasSame O φ (g (j a,z)) (i a,k a z) :=
    hrev (j a) ⟨a,rfl⟩ z hz
  refine ⟨f,g,hV,hW,hm,hn,hf,hg,?_⟩
  intro p q
  constructor
  · rintro ⟨⟨idx,x⟩,hp,hx,hq⟩
    change x ∈ ⋃ b : {a : A // i a = idx}, D b.val at hx
    obtain ⟨⟨a,hi⟩,ha₀⟩ := Set.mem_iUnion.mp hx
    change x ∈ D a at ha₀
    subst idx
    obtain ⟨hw,e⟩ := hk a x ha₀
    have hq' := patch_inv_trans hb (patch_inv_symm hb (hf a x ha₀)) hq
    refine ⟨(j a,h a x),patch_inv_symm hb hq',Set.mem_iUnion.mpr ⟨⟨a,rfl⟩,hw⟩,?_⟩
    exact patch_inv_trans ha (by simpa only [e] using hg a _ hw) (patch_inv_symm ha hp)
  · rintro ⟨⟨idx,z⟩,hq,hz,hp⟩
    change z ∈ ⋃ b : {a : A // j a = idx}, D' b.val at hz
    obtain ⟨⟨a,hj⟩,ha₀⟩ := Set.mem_iUnion.mp hz
    change z ∈ D' a at ha₀
    subst idx
    obtain ⟨hx,e⟩ := kh a z ha₀
    have hp' := patch_inv_trans ha (patch_inv_symm ha (hg a z ha₀)) hp
    refine ⟨(i a,k a z),patch_inv_symm ha hp',Set.mem_iUnion.mpr ⟨⟨a,rfl⟩,hx⟩,?_⟩
    exact patch_inv_trans hb (by simpa only [e] using hf a _ hx) (patch_inv_symm hb hq)

end ProjectiveTwistorEinsteinGerms.Cards
