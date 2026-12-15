module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_source_plaque_rechart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_source_sky_overlap

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

private theorem rechart_flip {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem rechart_comp {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

theorem S_4_3_source_plaque_rechart_v1 (hspin : T_4_3_source_sky_overlap) : T_4_3_source_plaque_rechart := by
  intro ι U O φ α c Q hinc a b a' b' z z' i j p' e q q' y₀ hqq hqi hj hs he
  have ha := hinc.1
  obtain ⟨H,hH,dH,HH⟩ := hspin ι U O φ α c Q hinc a' b' a b z' z hqq
  have yj : AtlasSame O φ q' (j,y₀) := ⟨hj.self_of_nhds,rfl⟩
  have yi : AtlasSame O φ q (i,atlasCoord φ q i) := ⟨hqi,rfl⟩
  have hc := rechart_comp ha (rechart_flip ha yj) (rechart_comp ha hqq yi)
  have hh : y₀ ∈ O j i := hc.1
  let u₀ := ((0 : MPt),z')
  let w₀ := (y₀,(0 : ℂ))
  have ez : e u₀ = w₀ := he _
  have hw : w₀ ∈ e.target := ez ▸ e.map_source hs
  have eback : e.symm w₀ = u₀ := by rw [← ez,e.left_inv hs]
  have et : Tendsto e.symm (𝓝 w₀) (𝓝 u₀) := eback ▸ (e.symm.continuousAt hw).tendsto
  have heZ : Tendsto (fun w => (e.symm w).2) (𝓝 w₀) (𝓝 z') :=
    (continuous_snd.continuousAt (x := u₀)).tendsto.comp et
  have heX : Tendsto (fun w => (e.symm w).1) (𝓝 w₀) (𝓝 (0 : MPt)) :=
    (continuous_fst.continuousAt (x := u₀)).tendsto.comp et
  have hHt : Tendsto H (𝓝 z') (𝓝 z) := hH ▸ dH.continuousAt.tendsto
  refine ⟨H,hH,dH,heX.prodMk_nhds (hHt.comp heZ),?_⟩
  have hopen : ∀ᶠ w : (Fin 5 → ℂ) × ℂ in 𝓝 w₀, w.1 ∈ O j i :=
    (continuous_fst.continuousAt (x := w₀)).tendsto.eventually ((ha.2.1 j i).1.mem_nhds hh)
  filter_upwards [e.open_target.mem_nhds hw,et.eventually hj,et.eventually HH,hopen] with w wh jh sp oh
  have eq := (he (e.symm w)).symm.trans (e.right_inv wh)
  have hray : AtlasSame O φ (Q (e.symm w).1 a' b' (e.symm w).2) (j,w.1) :=
    ⟨jh,Prod.ext_iff.mp eq |>.1⟩
  exact rechart_comp ha (rechart_flip ha sp.2)
    (rechart_comp ha hray (show AtlasSame O φ (j,w.1) (i,φ j i w.1) from ⟨oh,rfl⟩))

end ProjectiveTwistorEinsteinGerms.Cards

