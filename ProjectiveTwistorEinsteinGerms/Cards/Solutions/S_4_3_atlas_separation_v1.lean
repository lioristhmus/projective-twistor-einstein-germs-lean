module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_separation
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

variable {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
  {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}

private theorem flipSame (h : IsHoloAtlas n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp, he⟩ := h₁
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem composeSame (h : IsHoloAtlas n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp, he⟩ := h₁
  obtain ⟨hq, hf⟩ := h₂
  obtain ⟨hm, hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm, hcomp.symm.trans (by rwa [he])⟩

/-- If arbitrarily close inputs had the same image, choose a convergent sequence of such
pairs in the two fixed charts. The relative closed-graph condition on their transition
then identifies the original two points. -/
theorem S_4_3_atlas_separation_v1 : T_4_3_atlas_separation := by
  intro E _ _ F _ _ ι n U O φ ha f g x y j k hf hg hne
  have hx : AtlasSame O φ (f x) (j, atlasCoord φ (f x) j) := ⟨hf.1.self_of_nhds, rfl⟩
  have hy : AtlasSame O φ (g y) (k, atlasCoord φ (g y) k) := ⟨hg.1.self_of_nhds, rfl⟩
  by_contra hn
  have hfreq : ∃ᶠ w in 𝓝 (x,y), AtlasSame O φ (f w.1) (g w.2) := by
    simpa only [Filter.Frequently, not_not] using hn
  have hj := (continuous_fst.continuousAt (x := (x,y))).tendsto.eventually hf.1
  have hk := (continuous_snd.continuousAt (x := (x,y))).tendsto.eventually hg.1
  obtain ⟨v, hv, hvall⟩ := exists_seq_forall_of_frequently (hfreq.and_eventually (hj.and hk))
  have hcoords (m : ℕ) : AtlasSame O φ (j, atlasCoord φ (f (v m).1) j)
      (k, atlasCoord φ (g (v m).2) k) :=
    composeSame ha (flipSame ha ⟨(hvall m).2.1, rfl⟩)
      (composeSame ha (hvall m).1 ⟨(hvall m).2.2, rfl⟩)
  have hxU : atlasCoord φ (f x) j ∈ U j :=
    (ha.2.1 j (f x).1).2 (flipSame ha hx).1
  have hyU : atlasCoord φ (g y) k ∈ U k :=
    (ha.2.1 k (g y).1).2 (flipSame ha hy).1
  apply hne
  apply composeSame ha hx
  apply fun h => composeSame ha h (flipSame ha hy)
  apply ha.2.2.2.2.2.2.2 j k _ hxU _ hyU
  refine ⟨fun m => atlasCoord φ (f (v m).1) j, fun m => (hcoords m).1, ?_, ?_⟩
  · exact hf.2.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hv)
  · have he : (fun m => φ j k (atlasCoord φ (f (v m).1) j)) =
        fun m => atlasCoord φ (g (v m).2) k := funext fun m => (hcoords m).2
    rw [he]
    exact hg.2.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hv)

end ProjectiveTwistorEinsteinGerms.Cards
