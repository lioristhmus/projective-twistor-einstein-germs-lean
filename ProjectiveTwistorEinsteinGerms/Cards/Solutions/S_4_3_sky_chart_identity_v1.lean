module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_chart_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_separation
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

variable {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
  {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}

private theorem sky_chart_same_symm (h : IsHoloAtlas 5 U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem sky_chart_same_trans (h : IsHoloAtlas 5 U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

private theorem sky_chart_rechart (ha : IsHoloAtlas 5 U O φ) {f : ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {x : ℂ × ℂ} {j k : ι} (h : IsAtlasHolAt O φ f x j)
    (hk : AtlasInChart O (f x) k) : IsAtlasHolAt O φ f x k := by
  let read := fun z => atlasCoord φ (f z) j
  have d : DifferentiableAt ℂ read x := h.2
  have hx : read x ∈ O j k :=
    ((sky_chart_same_trans ha (sky_chart_same_symm ha
      (show AtlasSame O φ (f x) (j,read x) from ⟨h.1.self_of_nhds,rfl⟩))
      (show AtlasSame O φ (f x) (k,atlasCoord φ (f x) k) from ⟨hk,rfl⟩))).1
  have hn : ∀ᶠ z in 𝓝 x, read z ∈ O j k :=
    d.continuousAt.tendsto.eventually ((ha.2.1 j k).1.mem_nhds hx)
  have hre : ∀ᶠ z in 𝓝 x, AtlasSame O φ (f z) (k,φ j k (read z)) := by
    filter_upwards [h.1,hn] with z hz hj
    have h₁ : AtlasSame O φ (f z) (j,read z) := ⟨hz,rfl⟩
    have h₂ : AtlasSame O φ (j,read z) (k,φ j k (read z)) := ⟨hj,rfl⟩
    exact sky_chart_same_trans ha h₁ h₂
  have dp := (ha.2.2.2.1 j k).differentiableAt ((ha.2.1 j k).1.mem_nhds hx)
  exact ⟨hre.mono fun _ hz => hz.1,(dp.comp x d).congr_of_eventuallyEq
    (hre.mono fun _ hz => hz.2)⟩

private theorem sky_chart_equal_iff (ha : IsHoloAtlas 5 U O φ) {p q : ι × (Fin 5 → ℂ)}
    {j : ι} (hp : AtlasInChart O p j) (hq : AtlasInChart O q j) :
    AtlasSame O φ p q ↔ atlasCoord φ p j = atlasCoord φ q j := by
  have h₁ : AtlasSame O φ p (j,atlasCoord φ p j) := ⟨hp,rfl⟩
  have h₂ : AtlasSame O φ q (j,atlasCoord φ q j) := ⟨hq,rfl⟩
  constructor
  · intro h
    have h' := sky_chart_same_trans ha (sky_chart_same_symm ha h₁) (sky_chart_same_trans ha h h₂)
    have hm : atlasCoord φ p j ∈ U j := (ha.2.1 j j).2 h'.1
    exact ((ha.2.2.1 j).2 _ hm).symm.trans h'.2
  · intro h
    rw [← h] at h₂
    exact sky_chart_same_trans ha h₁ (sky_chart_same_symm ha h₂)

private theorem angular_ball_identity
    {f g : (ℂ × ℂ) → Fin 5 → ℂ} {x y : ℂ × ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball x r)) (hg : DifferentiableOn ℂ g (Metric.ball x r))
    (hy : y ∈ Metric.ball x r) (hnear : f =ᶠ[𝓝 y] g) : Set.EqOn f g (Metric.ball x r) := by
  intro z hz
  let d := z-y
  let line := fun t : ℂ => y + t • d
  let B := Metric.ball x r
  let D := line ⁻¹' B
  have dl : Differentiable ℂ line := by
    exact (differentiable_const y).fun_add
      ((differentiable_id : Differentiable ℂ (fun t : ℂ => t)).smul_const d)
  have line0 : line 0 = y := by simp [line]
  have line1 : line 1 = z := by simp [line,d]
  have d0 : (0 : ℂ) ∈ D := by change line 0 ∈ B; rwa [line0]
  have d1 : (1 : ℂ) ∈ D := by change line 1 ∈ B; rwa [line1]
  have dOpen : IsOpen D := Metric.isOpen_ball.preimage dl.continuous
  have dConvex : Convex ℝ D := by
    intro t ht s hs a b ha hb hab
    change line (a • t + b • s) ∈ B
    have mix : a • line t + b • line s =
        (a+b) • y + (a • t + b • s) • d := by
      change a • (y + t • d) + b • (y + s • d) = _
      rw [smul_add,smul_add,add_smul,add_smul,smul_assoc,smul_assoc]
      simp only [add_assoc,add_left_comm]
    rw [hab,one_smul] at mix
    change a • line t + b • line s = line (a • t + b • s) at mix
    rw [← mix]
    exact (convex_ball x r) ht hs ha hb hab
  let F := fun t => f (line t)
  let G := fun t => g (line t)
  have fd : DifferentiableOn ℂ F D := by
    intro t ht
    exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t (dl t)).differentiableWithinAt
  have gd : DifferentiableOn ℂ G D := by
    intro t ht
    exact ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t (dl t)).differentiableWithinAt
  have tl : Tendsto line (𝓝 (0 : ℂ)) (𝓝 y) := by
    rw [← line0]
    exact (dl 0).continuousAt.tendsto
  have here : F =ᶠ[𝓝 (0 : ℂ)] G := tl.eventually hnear
  have hAll := (fd.analyticOnNhd dOpen).eqOn_of_preconnected_of_eventuallyEq
    (gd.analyticOnNhd dOpen) dConvex.isPreconnected d0 here
  have hOne : f (line 1) = g (line 1) := hAll d1
  rwa [line1] at hOne

theorem S_4_3_sky_chart_identity_v1 (hsep : T_4_3_atlas_separation) :
    T_4_3_sky_chart_identity := by
  intro ι U O φ ha f g hf hg hstart
  let D := {x : ℂ × ℂ | ∀ᶠ z in 𝓝 x, AtlasSame O φ (f z) (g z)}
  have hDo : IsOpen D := isOpen_iff_mem_nhds.mpr fun _ h => h.eventually_nhds
  have close : closure D ∩ (univ : Set (ℂ × ℂ)) ⊆ D := by
    intro x hx
    obtain ⟨i,hfi⟩ := hf x
    obtain ⟨j,hgj⟩ := hg x
    have sameAtCenter : AtlasSame O φ (f x) (g x) := by
      by_contra hn
      have far := hsep (ℂ × ℂ) (ℂ × ℂ) ι 5 U O φ ha f g x x i j hfi hgj hn
      have near : ∀ᶠ y in 𝓝 x, ¬ AtlasSame O φ (f y) (g y) :=
        ((continuous_id.prodMk continuous_id).continuousAt.tendsto).eventually far
      obtain ⟨y,hny,hy⟩ := mem_closure_iff_nhds.mp hx.1 _ near
      exact hny hy.self_of_nhds
    have gchart : AtlasInChart O (g x) i :=
      (sky_chart_same_trans ha (sky_chart_same_symm ha sameAtCenter)
        (show AtlasSame O φ (f x) (i,atlasCoord φ (f x) i) from ⟨hfi.1.self_of_nhds,rfl⟩)).1
    have hgi := sky_chart_rechart ha hgj gchart
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hfi.1.and hgi.1)
    let readF := fun z => atlasCoord φ (f z) i
    let readG := fun z => atlasCoord φ (g z) i
    have df : DifferentiableOn ℂ readF (Metric.ball x r) := by
      intro z hz
      obtain ⟨k,hk⟩ := hf z
      exact (sky_chart_rechart ha hk (hball hz).1).2.differentiableWithinAt
    have dg : DifferentiableOn ℂ readG (Metric.ball x r) := by
      intro z hz
      obtain ⟨k,hk⟩ := hg z
      exact (sky_chart_rechart ha hk (hball hz).2).2.differentiableWithinAt
    obtain ⟨y,hyB,hyD⟩ := mem_closure_iff_nhds.mp hx.1 _ (Metric.ball_mem_nhds x hr)
    have hnear : readF =ᶠ[𝓝 y] readG := by
      have hym : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball x r := Metric.isOpen_ball.mem_nhds hyB
      filter_upwards [show ∀ᶠ z in 𝓝 y, AtlasSame O φ (f z) (g z) from hyD,hym] with z hsame hz
      exact (sky_chart_equal_iff ha (hball hz).1 (hball hz).2).mp hsame
    have heq := angular_ball_identity df dg hyB hnear
    have hxB : ∀ᶠ z in 𝓝 x, z ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
    exact hxB.mono fun z hz => (sky_chart_equal_iff ha (hball hz).1 (hball hz).2).mpr (heq hz)
  obtain ⟨x,hx⟩ := hstart
  have hall : (univ : Set (ℂ × ℂ)) ⊆ D :=
    isPreconnected_univ.subset_of_closure_inter_subset hDo ⟨x,mem_univ x,hx⟩ close
  intro z
  have hz : ∀ᶠ y in 𝓝 z, AtlasSame O φ (f y) (g y) := hall (mem_univ z)
  exact hz.self_of_nhds

end ProjectiveTwistorEinsteinGerms.Cards
