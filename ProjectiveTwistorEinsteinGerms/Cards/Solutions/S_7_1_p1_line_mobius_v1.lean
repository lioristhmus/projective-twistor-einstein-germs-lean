module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_p1_line_mobius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Basic

/-!
# Solution for `T_7_1_p1_line_mobius`

Proves:
1. Any holomorphic map `σ₂ : ℙ¹ → Z_+` between embedded lines in a holomorphic threefold atlas
   with `σ₂(ℙ¹) ⊆ σ₁(ℙ¹)` is surjective onto `σ₁(ℙ¹)` and differs from `σ₁` by a Möbius matrix
   `B ∈ SL(2, ℂ)`, using compactness of `closedBall 0 1`, the Hausdorff graph property of `IsHoloAtlas`,
   the 1D inverse function theorem, connectedness of `ℂ`, and `T_holo_entire_polynomial_growth`.
2. Along a holomorphic family of lines `m₁`, any holomorphic curve `γ(s)` with `γ(0) = m₁ 0 a₁ ζ₁`
   and `γ(s) ∈ m₁(g(s))` near `0` satisfies `γ'(0) ≡ ∂_{g'(0)} m₁` modulo `curveVel (m₁ 0)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

/-! ### Part A: Basic Atlas & `ℙ¹` Normalization Helpers -/

private lemma mob_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private lemma mob_atlasSame_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q r : ι × (Fin 3 → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  exact ⟨h1.1, by rw [← h1.2, hpq.2, hqr.2]⟩

private lemma mob_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {k : ι}
    (hpq : AtlasSame O φ p q) (hpk : AtlasInChart O p k) :
    AtlasInChart O q k ∧ atlasCoord φ q k = atlasCoord φ p k := by
  have hqp := mob_atlasSame_symm hA hpq
  have htr := hA.2.2.2.2.2.2.1 q.1 p.1 k q.2 hqp.1 (hqp.2.symm ▸ hpk)
  exact ⟨htr.1, by unfold atlasCoord; rw [← htr.2, hqp.2]⟩

private lemma mob_atlasCoord_mem_O {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 := hA.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 (h2.symm ▸ hj)
  exact ⟨h3.1, by unfold atlasCoord; rw [← h3.2, h2]⟩

private lemma mob_isOpen_and_diffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {D : Set E} {f : E → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hD_open : IsOpen D) (hf : IsAtlasHolOn O φ D f) (i : ι) :
    IsOpen {p : E | p ∈ D ∧ AtlasInChart O (f p) i} ∧
    DifferentiableOn ℂ (fun p : E => atlasCoord φ (f p) i)
      {p : E | p ∈ D ∧ AtlasInChart O (f p) i} := by
  have hloc : ∀ p ∈ {p : E | p ∈ D ∧ AtlasInChart O (f p) i},
      ∃ V ∈ 𝓝 p, V ⊆ {q : E | q ∈ D ∧ AtlasInChart O (f q) i} ∧
        DifferentiableAt ℂ (fun q : E => atlasCoord φ (f q) i) p := by
    intro p ⟨hpD, hpi⟩
    obtain ⟨j, hj_ev, hj_diff⟩ := hf p hpD
    have hpj : AtlasInChart O (f p) j := hj_ev.self_of_nhds
    have hOji : atlasCoord φ (f p) j ∈ O j i := (mob_atlasCoord_mem_O hA hpj hpi).1
    have hV_mem : {q : E | q ∈ D ∧ AtlasInChart O (f q) j ∧ atlasCoord φ (f q) j ∈ O j i} ∈ 𝓝 p :=
      Filter.inter_mem (hD_open.mem_nhds hpD) (Filter.inter_mem hj_ev
        (hj_diff.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds hOji)))
    refine ⟨_, hV_mem, fun q ⟨hqD, hqj, hqO⟩ => ?_, ?_⟩
    · exact ⟨hqD, (hA.2.2.2.2.2.2.1 (f q).1 j i (f q).2 hqj hqO).1⟩
    · have hcomp : DifferentiableAt ℂ (fun q : E => φ j i (atlasCoord φ (f q) j)) p :=
        ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hOji)).comp p hj_diff
      refine hcomp.congr_of_eventuallyEq (Filter.mem_of_superset hV_mem fun q ⟨_, hqj, hqO⟩ => ?_)
      exact (hA.2.2.2.2.2.2.1 (f q).1 j i (f q).2 hqj hqO).2.symm
  refine ⟨isOpen_iff_mem_nhds.mpr fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨V, hV, hsub, _⟩ := hloc p hp
    exact Filter.mem_of_superset hV hsub
  · obtain ⟨_, _, _, hdiff⟩ := hloc p hp
    exact hdiff.differentiableWithinAt

private lemma mob_an_fin3 (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set E} {f : E → Fin 3 → ℂ} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) :
    AnalyticOnNhd ℂ f S := by
  intro x hx
  refine AnalyticAt.pi fun c => ?_
  exact hOsg E S (fun y => f y c) hS
    (fun y hy => ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt y
      (hf y hy))) x hx

private lemma mob_own_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {D : Set E} {f : E → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hf : IsAtlasHolOn O φ D f) {x : E} (hx : x ∈ D) :
    AtlasInChart O (f x) (f x).1 := by
  obtain ⟨j, hj, _⟩ := hf x hx
  have hU : (f x).2 ∈ U (f x).1 := (hA.2.1 _ j).2 hj.self_of_nhds
  show (f x).2 ∈ O (f x).1 (f x).1
  rwa [(hA.2.2.1 _).1]

private lemma mob_p1_normalize (b : Bool) (w : ℂ) :
    ∃ (b' : Bool) (w' : ℂ), w' ∈ Metric.closedBall (0 : ℂ) 1 ∧ P1Same b w b' w' := by
  by_cases h : ‖w‖ ≤ 1
  · exact ⟨b, w, mem_closedBall_zero_iff.mpr h, Or.inl ⟨rfl, rfl⟩⟩
  · have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at h; linarith
    refine ⟨!b, w⁻¹, mem_closedBall_zero_iff.mpr ?_, Or.inr ⟨by cases b <;> decide, hw0, rfl⟩⟩
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)

private lemma mob_p1_subseq {b : ℕ → Bool} {w : ℕ → ℂ}
    (hw : ∀ n, w n ∈ Metric.closedBall (0 : ℂ) 1) :
    ∃ (bstar : Bool) (wstar : ℂ) (ns : ℕ → ℕ),
      StrictMono ns ∧ (∀ k, b (ns k) = bstar) ∧
      Tendsto (fun k => w (ns k)) atTop (𝓝 wstar) := by
  have hinf : (∃ᶠ n in atTop, b n = false) ∨ (∃ᶠ n in atTop, b n = true) := by
    by_contra h
    push Not at h
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h.1
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h.2
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    cases hb : b (max N₁ N₂) <;> simp_all
  rcases hinf with hf | ht
  · obtain ⟨φ₁, hφ₁_mono, hφ₁_eq⟩ := Filter.extraction_of_frequently_atTop hf
    obtain ⟨wstar, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun k => hw (φ₁ k))
    exact ⟨false, wstar, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, fun k => hφ₁_eq (φ₂ k), hφ₂_lim⟩
  · obtain ⟨φ₁, hφ₁_mono, hφ₁_eq⟩ := Filter.extraction_of_frequently_atTop ht
    obtain ⟨wstar, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun k => hw (φ₁ k))
    exact ⟨true, wstar, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, fun k => hφ₁_eq (φ₂ k), hφ₂_lim⟩

/-! ### Part B: Compactness + Hausdorff Graph Pullback Convergence Lemma -/

private lemma mob_p1_seq_pullback {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {m₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W) (h0W : (0 : MPt) ∈ W)
    (hm₁_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => m₁ p.1 a p.2))
    (hm₁_emb0 : IsLineEmbedding O φ (m₁ 0))
    (hm₁_p1 : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ a' ζ', P1Same a ζ a' ζ' →
      AtlasSame O φ (m₁ y a ζ) (m₁ y a' ζ'))
    {astar : Bool} {ζstar : ℂ} {i : ι} (hi : AtlasInChart O (m₁ 0 astar ζstar) i)
    {xs : ℕ → MPt} {ps : ℕ → ι × (Fin 3 → ℂ)}
    (hxs : Tendsto xs atTop (𝓝 (0 : MPt)))
    (hps_in : ∀ n, AtlasInChart O (ps n) i)
    (hps_lim : Tendsto (fun n => atlasCoord φ (ps n) i) atTop
      (𝓝 (atlasCoord φ (m₁ 0 astar ζstar) i)))
    (hps_on : ∀ n, ∃ b w, AtlasSame O φ (ps n) (m₁ (xs n) b w)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ u ∈ Metric.ball ζstar ε,
      AtlasSame O φ (ps n) (m₁ (xs n) astar u) := by
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬ ∃ u ∈ Metric.ball ζstar ε,
      AtlasSame O φ (ps n) (m₁ (xs n) astar u) :=
    fun h => hnot (h.mono fun _ hn => not_not.mp hn)
  obtain ⟨ns₁, hns₁_mono, hns₁_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hxs1 : Tendsto (fun k => xs (ns₁ k)) atTop (𝓝 (0 : MPt)) := hxs.comp hns₁_mono.tendsto_atTop
  have hev_p1 : ∀ᶠ k in atTop, ∀ a ζ a' ζ', P1Same a ζ a' ζ' →
      AtlasSame O φ (m₁ (xs (ns₁ k)) a ζ) (m₁ (xs (ns₁ k)) a' ζ') :=
    hxs1.eventually hm₁_p1
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_p1
  have hnorm : ∀ k, ∃ (b' : Bool) (w' : ℂ), w' ∈ Metric.closedBall (0 : ℂ) 1 ∧
      AtlasSame O φ (ps (ns₁ (k + K₀))) (m₁ (xs (ns₁ (k + K₀))) b' w') := by
    intro k
    obtain ⟨b, w, hbw⟩ := hps_on (ns₁ (k + K₀))
    obtain ⟨b', w', hw', hp1⟩ := mob_p1_normalize b w
    exact ⟨b', w', hw', mob_atlasSame_trans hA hbw (hK₀ (k + K₀) (Nat.le_add_left _ _) b w b' w' hp1)⟩
  choose bs ws hws_mem hws_same using hnorm
  obtain ⟨bstar, wstar, ns₂, hns₂_mono, hbs_eq, hws_lim⟩ := mob_p1_subseq (b := bs) hws_mem
  let idx : ℕ → ℕ := fun r => ns₁ (ns₂ r + K₀)
  have hidx_lim : Tendsto idx atTop atTop :=
    hns₁_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat K₀).comp hns₂_mono.tendsto_atTop)
  have hxs2 : Tendsto (fun r => xs (idx r)) atTop (𝓝 (0 : MPt)) := hxs.comp hidx_lim
  have hps2_lim : Tendsto (fun r => atlasCoord φ (ps (idx r)) i) atTop
      (𝓝 (atlasCoord φ (m₁ 0 astar ζstar) i)) := hps_lim.comp hidx_lim
  let j := (m₁ 0 bstar wstar).1
  have hj0 : AtlasInChart O (m₁ 0 bstar wstar) j :=
    mob_own_chart hA (hm₁_hol bstar) (x := ((0 : MPt), wstar)) ⟨h0W, Set.mem_univ _⟩
  have ⟨hSj_open, hSj_diff⟩ := mob_isOpen_and_diffOn hA (hW_open.prod isOpen_univ) (hm₁_hol bstar) j
  have hp_lim : Tendsto (fun r => (xs (idx r), ws (ns₂ r))) atTop (𝓝 ((0 : MPt), wstar)) :=
    hxs2.prodMk_nhds hws_lim
  have hev_in_j : ∀ᶠ r in atTop,
      (xs (idx r), ws (ns₂ r)) ∈ {p : MPt × ℂ | p ∈ W ×ˢ Set.univ ∧ AtlasInChart O (m₁ p.1 bstar p.2) j} :=
    hp_lim.eventually (hSj_open.mem_nhds ⟨⟨h0W, Set.mem_univ _⟩, hj0⟩)
  have hcoord_j_lim : Tendsto (fun r => atlasCoord φ (m₁ (xs (idx r)) bstar (ws (ns₂ r))) j) atTop
      (𝓝 (atlasCoord φ (m₁ 0 bstar wstar) j)) :=
    (hSj_diff.continuousOn.continuousAt (hSj_open.mem_nhds ⟨⟨h0W, Set.mem_univ _⟩, hj0⟩)).tendsto.comp hp_lim
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev_in_j
  have hOij : ∀ r, atlasCoord φ (ps (idx (r + R₀))) i ∈ O i j ∧
      φ i j (atlasCoord φ (ps (idx (r + R₀))) i) =
        atlasCoord φ (m₁ (xs (idx (r + R₀))) bstar (ws (ns₂ (r + R₀)))) j := by
    intro r
    have hs := hws_same (ns₂ (r + R₀))
    rw [hbs_eq (r + R₀)] at hs
    have hjr : AtlasInChart O (m₁ (xs (idx (r + R₀))) bstar (ws (ns₂ (r + R₀)))) j :=
      (hR₀ (r + R₀) (Nat.le_add_left _ _)).2
    have hps_j := mob_atlasSame_inChart hA (mob_atlasSame_symm hA hs) hjr
    have hmem := mob_atlasCoord_mem_O hA (hps_in (idx (r + R₀))) hps_j.1
    exact ⟨hmem.1, hmem.2.trans hps_j.2⟩
  have hxi_U : atlasCoord φ (m₁ 0 astar ζstar) i ∈ U i := (hA.2.1 i (m₁ 0 astar ζstar).1).2
    (hA.2.2.2.2.1 (m₁ 0 astar ζstar).1 i hi)
  have hyj_U : atlasCoord φ (m₁ 0 bstar wstar) j ∈ U j := (hA.2.1 j (m₁ 0 bstar wstar).1).2
    (hA.2.2.2.2.1 (m₁ 0 bstar wstar).1 j hj0)
  have hgraph := hA.2.2.2.2.2.2.2 i j _ hxi_U _ hyj_U
    ⟨fun r => atlasCoord φ (ps (idx (r + R₀))) i,
      fun r => (hOij r).1,
      hps2_lim.comp (tendsto_add_atTop_nat R₀),
      (hcoord_j_lim.comp (tendsto_add_atTop_nat R₀)).congr fun r => (hOij r).2.symm⟩
  have hsame0 : AtlasSame O φ (m₁ 0 astar ζstar) (m₁ 0 bstar wstar) := by
    have h1 : AtlasSame O φ (m₁ 0 astar ζstar) (i, atlasCoord φ (m₁ 0 astar ζstar) i) := ⟨hi, rfl⟩
    have h2 : AtlasSame O φ (i, atlasCoord φ (m₁ 0 astar ζstar) i) (j, atlasCoord φ (m₁ 0 bstar wstar) j) :=
      ⟨hgraph.1, hgraph.2⟩
    have h3 : AtlasSame O φ (m₁ 0 bstar wstar) (j, atlasCoord φ (m₁ 0 bstar wstar) j) := ⟨hj0, rfl⟩
    exact mob_atlasSame_trans hA (mob_atlasSame_trans hA h1 h2) (mob_atlasSame_symm hA h3)
  have hp1_star : P1Same astar ζstar bstar wstar := hm₁_emb0.2.1 astar ζstar bstar wstar hsame0
  rcases hp1_star with ⟨hab, hzw⟩ | ⟨hab, hζ0, hw_eq⟩
  · subst hab; subst hzw
    obtain ⟨r, hr⟩ := (hws_lim.eventually (Metric.ball_mem_nhds ζstar hε)).exists
    have hs := hws_same (ns₂ r)
    rw [hbs_eq r] at hs
    exact hns₁_bad (ns₂ r + K₀) ⟨ws (ns₂ r), hr, hs⟩
  · have hw0 : wstar ≠ 0 := by rw [hw_eq]; exact inv_ne_zero hζ0
    have hinv_lim : Tendsto (fun r => (ws (ns₂ r))⁻¹) atTop (𝓝 ζstar) := by
      simpa only [hw_eq, inv_inv] using hws_lim.inv₀ hw0
    have hev_good : ∀ᶠ r in atTop, ws (ns₂ r) ≠ 0 ∧ (ws (ns₂ r))⁻¹ ∈ Metric.ball ζstar ε :=
      (hws_lim.eventually (isOpen_ne.mem_nhds hw0)).and (hinv_lim.eventually (Metric.ball_mem_nhds ζstar hε))
    obtain ⟨r, hwr0, hwr_ball⟩ := hev_good.exists
    have hs := hws_same (ns₂ r)
    rw [hbs_eq r] at hs
    have hp1_r : P1Same bstar (ws (ns₂ r)) astar (ws (ns₂ r))⁻¹ :=
      Or.inr ⟨hab.symm, hwr0, rfl⟩
    have hs' := mob_atlasSame_trans hA hs
      (hK₀ (ns₂ r + K₀) (Nat.le_add_left _ _) bstar (ws (ns₂ r)) astar (ws (ns₂ r))⁻¹ hp1_r)
    exact hns₁_bad (ns₂ r + K₀) ⟨(ws (ns₂ r))⁻¹, hwr_ball, hs'⟩

private lemma mob_p1_nhds_pullback {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {m₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W) (h0W : (0 : MPt) ∈ W)
    (hm₁_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => m₁ p.1 a p.2))
    (hm₁_emb0 : IsLineEmbedding O φ (m₁ 0))
    (hm₁_p1 : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ a' ζ', P1Same a ζ a' ζ' →
      AtlasSame O φ (m₁ y a ζ) (m₁ y a' ζ'))
    {s₀ : ℂ} {g : ℂ → MPt} {γ : ℂ → ι × (Fin 3 → ℂ)} {astar : Bool} {ζstar : ℂ} {i : ι}
    (hg_cont : ContinuousAt g s₀) (hg0 : g s₀ = 0)
    (hγ_in : ∀ᶠ s in 𝓝 s₀, AtlasInChart O (γ s) i)
    (hγ_cont : ContinuousAt (fun s => atlasCoord φ (γ s) i) s₀)
    (hγ0 : AtlasSame O φ (γ s₀) (m₁ 0 astar ζstar))
    (hγ_on : ∀ᶠ s in 𝓝 s₀, ∃ b w, AtlasSame O φ (γ s) (m₁ (g s) b w))
    (hi : AtlasInChart O (m₁ 0 astar ζstar) i) :
    ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∃ u ∈ Metric.ball ζstar ε,
      AtlasSame O φ (γ s) (m₁ (g s) astar u) := by
  intro ε hε
  by_contra hnot
  have hcomb : ∀ᶠ s in 𝓝 s₀, AtlasInChart O (γ s) i ∧ ∃ b w, AtlasSame O φ (γ s) (m₁ (g s) b w) :=
    hγ_in.and hγ_on
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hcomb
  have hpick : ∀ n : ℕ, ∃ s ∈ Metric.ball s₀ (min δ (1 / ((n : ℝ) + 1))),
      ¬ ∃ u ∈ Metric.ball ζstar ε, AtlasSame O φ (γ s) (m₁ (g s) astar u) := by
    intro n
    have hr_pos : 0 < min δ (1 / ((n : ℝ) + 1)) := lt_min hδ_pos (by positivity)
    by_contra hall
    push Not at hall
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds s₀ hr_pos) hall)
  choose ss hss_ball hss_bad using hpick
  have hss_lim : Tendsto ss atTop (𝓝 s₀) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (ss n) s₀ < 1 / ((n : ℝ) + 1) :=
      lt_of_lt_of_le (Metric.mem_ball.mp (hss_ball n)) (min_le_right _ _)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact lt_trans (lt_of_lt_of_le h1 h2) hN
  have hcoord0 : atlasCoord φ (γ s₀) i = atlasCoord φ (m₁ 0 astar ζstar) i :=
    (mob_atlasSame_inChart hA (mob_atlasSame_symm hA hγ0) hi).2
  have hg_lim : Tendsto (fun n => g (ss n)) atTop (𝓝 (0 : MPt)) := by
    have h : Tendsto (fun n => g (ss n)) atTop (𝓝 (g s₀)) := hg_cont.tendsto.comp hss_lim
    rwa [hg0] at h
  have hγ_lim : Tendsto (fun n => atlasCoord φ (γ (ss n)) i) atTop
      (𝓝 (atlasCoord φ (m₁ 0 astar ζstar) i)) := by
    have h : Tendsto (fun n => atlasCoord φ (γ (ss n)) i) atTop (𝓝 (atlasCoord φ (γ s₀) i)) :=
      hγ_cont.tendsto.comp hss_lim
    rwa [hcoord0] at h
  have hev := mob_p1_seq_pullback hA hW_open h0W hm₁_hol hm₁_emb0 hm₁_p1 hi
    (xs := fun n => g (ss n)) (ps := fun n => γ (ss n)) hg_lim
    (fun n => (hδ_sub (Metric.ball_subset_ball (min_le_left _ _) (hss_ball n))).1) hγ_lim
    (fun n => (hδ_sub (Metric.ball_subset_ball (min_le_left _ _) (hss_ball n))).2)
    ε hε
  obtain ⟨n, hn⟩ := hev.exists
  exact hss_bad n hn

/-! ### Part C: Local Holomorphy, Surjectivity, and Möbius Classification (`Part 1`) -/

private lemma mob_local_holo (hOsg : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {σ₁ σ₂ : Bool → ℂ → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ)
    (hσ₁_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₁ a))
    (hσ₂_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₂ a))
    (hσ₁_emb : IsLineEmbedding O φ σ₁) (hσ₂_emb : IsLineEmbedding O φ σ₂)
    (himg : ∀ a ζ, ∃ a' ζ', AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ'))
    {a₀ a₁ : Bool} {ζ₀ ζ₁ : ℂ} (hsame : AtlasSame O φ (σ₂ a₀ ζ₀) (σ₁ a₁ ζ₁)) :
    ∃ (w : ℂ → ℂ) (dw : ℂ),
      w ζ₀ = ζ₁ ∧ dw ≠ 0 ∧ HasStrictDerivAt w dw ζ₀ ∧
      (∀ᶠ ζ in 𝓝 ζ₀, AtlasSame O φ (σ₂ a₀ ζ) (σ₁ a₁ (w ζ))) ∧
      (∃ r > 0, ∀ u ∈ Metric.ball ζ₁ r, ∃ ζ, AtlasSame O φ (σ₂ a₀ ζ) (σ₁ a₁ u)) := by
  let i := (σ₁ a₁ ζ₁).1
  have hi₁ : AtlasInChart O (σ₁ a₁ ζ₁) i := mob_own_chart hA (hσ₁_hol a₁) (Set.mem_univ _)
  have hi₂ : AtlasInChart O (σ₂ a₀ ζ₀) i := (mob_atlasSame_inChart hA (mob_atlasSame_symm hA hsame) hi₁).1
  have ⟨hS1_open, hS1_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₁_hol a₁) i
  have ⟨hS2_open, hS2_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₂_hol a₀) i
  have hS1_an := mob_an_fin3 hOsg hS1_open hS1_diff
  have hS2_an := mob_an_fin3 hOsg hS2_open hS2_diff
  have hvel1_ne : curveVel φ σ₁ a₁ ζ₁ i ≠ 0 := hσ₁_emb.2.2 a₁ ζ₁ i hi₁
  have hvel2_ne : curveVel φ σ₂ a₀ ζ₀ i ≠ 0 := hσ₂_emb.2.2 a₀ ζ₀ i hi₂
  have hc_ex : ∃ c : Fin 3, curveVel φ σ₁ a₁ ζ₁ i c ≠ 0 := by
    by_contra hall; push Not at hall; exact hvel1_ne (funext hall)
  obtain ⟨c, hc⟩ := hc_ex
  let g₁ : ℂ → ℂ := fun u => atlasCoord φ (σ₁ a₁ u) i c
  let g₂ : ℂ → ℂ := fun ζ => atlasCoord φ (σ₂ a₀ ζ) i c
  have hg₁_an : AnalyticAt ℂ g₁ ζ₁ :=
    ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hS1_an ζ₁ ⟨trivial, hi₁⟩)
  have hg₂_an : AnalyticAt ℂ g₂ ζ₀ :=
    ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hS2_an ζ₀ ⟨trivial, hi₂⟩)
  have hdg₁_eq : deriv g₁ ζ₁ = curveVel φ σ₁ a₁ ζ₁ i c := by
    have hd : HasDerivAt (fun u => atlasCoord φ (σ₁ a₁ u) i) (curveVel φ σ₁ a₁ ζ₁ i) ζ₁ :=
      (hS1_an ζ₁ ⟨trivial, hi₁⟩).differentiableAt.hasDerivAt
    exact ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt ζ₁ hd).deriv
  have hdg₁_ne : deriv g₁ ζ₁ ≠ 0 := hdg₁_eq.symm ▸ hc
  let e₁ : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => deriv g₁ ζ₁ * z
      invFun := fun z => (deriv g₁ ζ₁)⁻¹ * z
      map_add' := fun x y => by ring
      map_smul' := fun r x => by simp [smul_eq_mul]; ring
      left_inv := fun z => by field_simp [hdg₁_ne]
      right_inv := fun z => by field_simp [hdg₁_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hg₁_sfd : HasStrictFDerivAt g₁ (e₁ : ℂ →L[ℂ] ℂ) ζ₁ := by
    have h1 := hg₁_an.hasStrictDerivAt.hasStrictFDerivAt
    have heq : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g₁ ζ₁) = (e₁ : ℂ →L[ℂ] ℂ) := by
      refine ContinuousLinearMap.ext fun z => ?_; change z * deriv g₁ ζ₁ = deriv g₁ ζ₁ * z; ring
    rwa [← heq]
  let φ₁ := hg₁_sfd.toOpenPartialHomeomorph g₁
  have hζ₁_src : ζ₁ ∈ φ₁.source := hg₁_sfd.mem_toOpenPartialHomeomorph_source
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp φ₁.open_source ζ₁ hζ₁_src
  have hnhds_pull := mob_p1_nhds_pullback hA isOpen_univ (Set.mem_univ (0 : MPt))
    (m₁ := fun _ => σ₁)
    (fun a p _ => by
      obtain ⟨j, hj, hjd⟩ := hσ₁_hol a p.2 (Set.mem_univ _)
      exact ⟨j, continuous_snd.continuousAt.preimage_mem_nhds hj, hjd.comp p differentiableAt_snd⟩)
    hσ₁_emb (Filter.Eventually.of_forall fun _ => hσ₁_emb.1)
    (g := fun _ => (0 : MPt)) (γ := σ₂ a₀) (s₀ := ζ₀)
    continuousAt_const rfl
    (Filter.mem_of_superset (hS2_open.mem_nhds ⟨trivial, hi₂⟩) fun _ h => h.2)
    (hS2_an ζ₀ ⟨trivial, hi₂⟩).continuousAt
    hsame (Filter.Eventually.of_forall fun ζ => himg a₀ ζ) hi₁ ε₀ hε₀_pos
  let w : ℂ → ℂ := fun ζ => φ₁.symm (g₂ ζ)
  have hg₂_eq : g₂ ζ₀ = g₁ ζ₁ := congrFun (mob_atlasSame_inChart hA (mob_atlasSame_symm hA hsame) hi₁).2 c
  have hw0 : w ζ₀ = ζ₁ := by
    change φ₁.symm (g₂ ζ₀) = ζ₁
    rw [hg₂_eq]
    exact φ₁.left_inv hζ₁_src
  have hinv_sfd : HasStrictFDerivAt φ₁.symm (e₁.symm : ℂ →L[ℂ] ℂ) (g₁ ζ₁) := hg₁_sfd.to_localInverse
  have hw_sfd : HasStrictFDerivAt w ((e₁.symm : ℂ →L[ℂ] ℂ).comp (fderiv ℂ g₂ ζ₀)) ζ₀ := by
    have h1 : HasStrictFDerivAt φ₁.symm (e₁.symm : ℂ →L[ℂ] ℂ) (g₂ ζ₀) := by rwa [hg₂_eq]
    exact h1.comp ζ₀ hg₂_an.hasStrictFDerivAt
  have hw_sd : HasStrictDerivAt w ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) ζ₀ := by
    have h1 := hw_sfd.hasStrictDerivAt
    have hval : ((e₁.symm : ℂ →L[ℂ] ℂ).comp (fderiv ℂ g₂ ζ₀)) 1 = (deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀ := by
      have hd2 : HasDerivAt g₂ (deriv g₂ ζ₀) ζ₀ := hg₂_an.differentiableAt.hasDerivAt
      change (deriv g₁ ζ₁)⁻¹ * (fderiv ℂ g₂ ζ₀ 1) = _
      rw [hd2.hasFDerivAt.fderiv]
      simp
    rwa [hval] at h1
  have hw_same : ∀ᶠ ζ in 𝓝 ζ₀, AtlasSame O φ (σ₂ a₀ ζ) (σ₁ a₁ (w ζ)) := by
    filter_upwards [hnhds_pull, hS2_open.mem_nhds ⟨trivial, hi₂⟩] with ζ ⟨u, hu_ball, hu_same⟩ hζS2
    have hg_eq : g₁ u = g₂ ζ := congrFun (mob_atlasSame_inChart hA hu_same hζS2.2).2 c
    have hu_eq : w ζ = u := by
      change φ₁.symm (g₂ ζ) = u
      rw [← hg_eq]
      exact φ₁.left_inv (hε₀_sub hu_ball)
    rwa [hu_eq]
  have hdw_ne : (deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀ ≠ 0 := by
    have hev_coord : (fun ζ => atlasCoord φ (σ₂ a₀ ζ) i) =ᶠ[𝓝 ζ₀]
        fun ζ => atlasCoord φ (σ₁ a₁ (w ζ)) i := by
      filter_upwards [hw_same, hS2_open.mem_nhds ⟨trivial, hi₂⟩] with ζ hζs hζ2
      exact (mob_atlasSame_inChart hA hζs hζ2.2).2.symm
    have hd1 : HasDerivAt (fun ζ => atlasCoord φ (σ₁ a₁ (w ζ)) i)
        (((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) • curveVel φ σ₁ a₁ ζ₁ i) ζ₀ := by
      have h1 : HasDerivAt (fun u => atlasCoord φ (σ₁ a₁ u) i) (curveVel φ σ₁ a₁ ζ₁ i) (w ζ₀) := by
        rw [hw0]; exact (hS1_an ζ₁ ⟨trivial, hi₁⟩).differentiableAt.hasDerivAt
      exact h1.scomp ζ₀ hw_sd.hasDerivAt
    have hd2 : curveVel φ σ₂ a₀ ζ₀ i = ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) • curveVel φ σ₁ a₁ ζ₁ i :=
      (hd1.congr_of_eventuallyEq hev_coord).deriv
    intro h0
    rw [h0, zero_smul] at hd2
    exact hvel2_ne hd2
  have hdg₂_ne : deriv g₂ ζ₀ ≠ 0 := right_ne_zero_of_mul hdw_ne
  let ew : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) * z
      invFun := fun z => ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀)⁻¹ * z
      map_add' := fun x y => by ring
      map_smul' := fun r x => by simp [smul_eq_mul]; ring
      left_inv := fun z => by field_simp [hdg₁_ne, hdg₂_ne]
      right_inv := fun z => by field_simp [hdg₁_ne, hdg₂_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hw_sfd_e : HasStrictFDerivAt w (ew : ℂ →L[ℂ] ℂ) ζ₀ := by
    have h1 := hw_sd.hasStrictFDerivAt
    have heq : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) =
        (ew : ℂ →L[ℂ] ℂ) := by
      refine ContinuousLinearMap.ext fun z => ?_
      change z * ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) = ((deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀) * z; ring
    rwa [← heq]
  let φw := hw_sfd_e.toOpenPartialHomeomorph w
  have hζ₀_src : ζ₀ ∈ φw.source := hw_sfd_e.mem_toOpenPartialHomeomorph_source
  have hζ₁_tgt : ζ₁ ∈ φw.target := by
    have h := φw.map_source hζ₀_src
    have hval : φw ζ₀ = ζ₁ := hw0
    rwa [hval] at h
  have hev_u : ∀ᶠ u in 𝓝 ζ₁, u ∈ φw.target ∧ AtlasSame O φ (σ₂ a₀ (φw.symm u)) (σ₁ a₁ (w (φw.symm u))) := by
    have hcont : ContinuousAt φw.symm ζ₁ :=
      φw.continuousOn_symm.continuousAt (φw.open_target.mem_nhds hζ₁_tgt)
    have hval : φw.symm ζ₁ = ζ₀ := by
      have h := φw.left_inv hζ₀_src
      have hv : φw ζ₀ = ζ₁ := hw0
      rwa [hv] at h
    have hw_s : ∀ᶠ u in 𝓝 ζ₁, AtlasSame O φ (σ₂ a₀ (φw.symm u)) (σ₁ a₁ (w (φw.symm u))) :=
      hcont.tendsto.eventually
        (by rwa [hval] : ∀ᶠ ζ in 𝓝 (φw.symm ζ₁), AtlasSame O φ (σ₂ a₀ ζ) (σ₁ a₁ (w ζ)))
    have ht_ev : ∀ᶠ u in 𝓝 ζ₁, u ∈ φw.target := φw.open_target.mem_nhds hζ₁_tgt
    exact ht_ev.and hw_s
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_u
  refine ⟨w, (deriv g₁ ζ₁)⁻¹ * deriv g₂ ζ₀, hw0, hdw_ne, hw_sd, hw_same, r, hr_pos, fun u hu => ?_⟩
  have ⟨hut, hus⟩ := hr_sub hu
  have hrinv : w (φw.symm u) = u := φw.right_inv hut
  rw [hrinv] at hus
  exact ⟨φw.symm u, hus⟩

private lemma mob_surjective (hOsg : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {σ₁ σ₂ : Bool → ℂ → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ)
    (hσ₁_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₁ a))
    (hσ₂_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₂ a))
    (hσ₁_emb : IsLineEmbedding O φ σ₁) (hσ₂_emb : IsLineEmbedding O φ σ₂)
    (himg : ∀ a ζ, ∃ a' ζ', AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ')) :
    ∀ a' ζ', ∃ a ζ, AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ') := by
  let S : Set ℂ := {u : ℂ | ∃ a ζ, AtlasSame O φ (σ₂ a ζ) (σ₁ false u)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨a₀, ζ₀, hs⟩
    obtain ⟨_, _, _, _, _, _, r, hr_pos, hr_sub⟩ :=
      mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg hs
    exact Filter.mem_of_superset (Metric.ball_mem_nhds u hr_pos) fun v hv =>
      let ⟨ζ, hζ⟩ := hr_sub v hv; ⟨a₀, ζ, hζ⟩
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro us ustar hus_mem hus_lim
    have hnorm : ∀ n, ∃ (b' : Bool) (w' : ℂ), w' ∈ Metric.closedBall (0 : ℂ) 1 ∧
        AtlasSame O φ (σ₂ b' w') (σ₁ false (us n)) := by
      intro n
      obtain ⟨b, w, hbw⟩ := hus_mem n
      obtain ⟨b', w', hw', hp1⟩ := mob_p1_normalize b w
      exact ⟨b', w', hw', mob_atlasSame_trans hA (mob_atlasSame_symm hA (hσ₂_emb.1 b w b' w' hp1)) hbw⟩
    choose bs ws hws_mem hws_same using hnorm
    obtain ⟨bstar, wstar, ns, hns_mono, hbs_eq, hws_lim⟩ := mob_p1_subseq (b := bs) hws_mem
    let i := (σ₁ false ustar).1
    let j := (σ₂ bstar wstar).1
    have hi0 := mob_own_chart hA (hσ₁_hol false) (Set.mem_univ ustar)
    have hj0 := mob_own_chart hA (hσ₂_hol bstar) (Set.mem_univ wstar)
    have ⟨hSi_open, hSi_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₁_hol false) i
    have ⟨hSj_open, hSj_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₂_hol bstar) j
    have hus2_lim : Tendsto (fun k => us (ns k)) atTop (𝓝 ustar) := hus_lim.comp hns_mono.tendsto_atTop
    have hev_i : ∀ᶠ k in atTop, AtlasInChart O (σ₁ false (us (ns k))) i :=
      (hus2_lim.eventually (hSi_open.mem_nhds ⟨trivial, hi0⟩)).mono fun _ h => h.2
    have hev_j : ∀ᶠ k in atTop, AtlasInChart O (σ₂ bstar (ws (ns k))) j :=
      (hws_lim.eventually (hSj_open.mem_nhds ⟨trivial, hj0⟩)).mono fun _ h => h.2
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hev_i.and hev_j)
    have hOij : ∀ k, atlasCoord φ (σ₁ false (us (ns (k + K₀)))) i ∈ O i j ∧
        φ i j (atlasCoord φ (σ₁ false (us (ns (k + K₀)))) i) =
          atlasCoord φ (σ₂ bstar (ws (ns (k + K₀)))) j := by
      intro k
      have ⟨hki, hkj⟩ := hK₀ (k + K₀) (Nat.le_add_left _ _)
      have hs := hws_same (ns (k + K₀))
      rw [hbs_eq (k + K₀)] at hs
      have h1_j := mob_atlasSame_inChart hA hs hkj
      have hmem := mob_atlasCoord_mem_O hA hki h1_j.1
      exact ⟨hmem.1, hmem.2.trans h1_j.2⟩
    have hxi_U : atlasCoord φ (σ₁ false ustar) i ∈ U i := (hA.2.1 i _).2 (hA.2.2.2.2.1 _ i hi0)
    have hyj_U : atlasCoord φ (σ₂ bstar wstar) j ∈ U j := (hA.2.1 j _).2 (hA.2.2.2.2.1 _ j hj0)
    have hci_lim := (hSi_diff.continuousOn.continuousAt (hSi_open.mem_nhds ⟨trivial, hi0⟩)).tendsto.comp
      (hus2_lim.comp (tendsto_add_atTop_nat K₀))
    have hcj_lim := (hSj_diff.continuousOn.continuousAt (hSj_open.mem_nhds ⟨trivial, hj0⟩)).tendsto.comp
      (hws_lim.comp (tendsto_add_atTop_nat K₀))
    have hgraph := hA.2.2.2.2.2.2.2 i j _ hxi_U _ hyj_U
      ⟨fun k => atlasCoord φ (σ₁ false (us (ns (k + K₀)))) i,
        fun k => (hOij k).1, hci_lim, hcj_lim.congr fun k => (hOij k).2.symm⟩
    have h1 : AtlasSame O φ (σ₁ false ustar) (i, atlasCoord φ (σ₁ false ustar) i) := ⟨hi0, rfl⟩
    have h2 : AtlasSame O φ (i, atlasCoord φ (σ₁ false ustar) i) (j, atlasCoord φ (σ₂ bstar wstar) j) :=
      ⟨hgraph.1, hgraph.2⟩
    have h3 : AtlasSame O φ (σ₂ bstar wstar) (j, atlasCoord φ (σ₂ bstar wstar) j) := ⟨hj0, rfl⟩
    exact ⟨bstar, wstar, mob_atlasSame_symm hA (mob_atlasSame_trans hA (mob_atlasSame_trans hA h1 h2)
      (mob_atlasSame_symm hA h3))⟩
  have hS_nonempty : S.Nonempty := by
    obtain ⟨b, w, hbw⟩ := himg false 0
    cases b
    · exact ⟨w, false, 0, hbw⟩
    · by_cases hw0 : w = 0
      · subst hw0
        obtain ⟨_, _, _, _, _, _, r, hr_pos, hr_sub⟩ :=
          mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg hbw
        have hε_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr_pos).ne'
        have hε_ball : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
          linarith
        obtain ⟨ζ, hζ⟩ := hr_sub _ hε_ball
        exact ⟨(((r / 2 : ℝ) : ℂ))⁻¹, false, ζ,
          mob_atlasSame_trans hA hζ (hσ₁_emb.1 true _ false _ (Or.inr ⟨by decide, hε_ne, rfl⟩))⟩
      · exact ⟨w⁻¹, false, 0,
          mob_atlasSame_trans hA hbw (hσ₁_emb.1 true w false w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩))⟩
  have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left hS_nonempty.ne_empty
  intro a' ζ'
  cases a'
  · have hmem : ζ' ∈ S := by rw [hS_univ]; trivial
    exact hmem
  · by_cases hζ' : ζ' = 0
    · subst hζ'
      have hseq : ∀ n : ℕ, ∃ (b' : Bool) (w' : ℂ), w' ∈ Metric.closedBall (0 : ℂ) 1 ∧
          AtlasSame O φ (σ₂ b' w') (σ₁ true ((n + 1 : ℂ)⁻¹)) := by
        intro n
        have hmem : (n + 1 : ℂ) ∈ S := by rw [hS_univ]; trivial
        obtain ⟨b, w, hbw⟩ := hmem
        obtain ⟨b', w', hw', hp1⟩ := mob_p1_normalize b w
        have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        exact ⟨b', w', hw', mob_atlasSame_trans hA
          (mob_atlasSame_trans hA (mob_atlasSame_symm hA (hσ₂_emb.1 b w b' w' hp1)) hbw)
          (hσ₁_emb.1 false (n + 1 : ℂ) true (n + 1 : ℂ)⁻¹ (Or.inr ⟨by decide, hne, rfl⟩))⟩
      choose bs ws hws_mem hws_same using hseq
      obtain ⟨bstar, wstar, ns, hns_mono, hbs_eq, hws_lim⟩ := mob_p1_subseq (b := bs) hws_mem
      let i := (σ₁ true 0).1
      let j := (σ₂ bstar wstar).1
      have hi0 := mob_own_chart hA (hσ₁_hol true) (Set.mem_univ (0 : ℂ))
      have hj0 := mob_own_chart hA (hσ₂_hol bstar) (Set.mem_univ wstar)
      have ⟨hSi_open, hSi_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₁_hol true) i
      have ⟨hSj_open, hSj_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₂_hol bstar) j
      have hinv_lim : Tendsto (fun k : ℕ => ((ns k : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
          have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
          simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
            Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] using hc
        exact h2.comp hns_mono.tendsto_atTop
      have hev_i : ∀ᶠ k in atTop, AtlasInChart O (σ₁ true (((ns k : ℂ) + 1)⁻¹)) i :=
        (hinv_lim.eventually (hSi_open.mem_nhds ⟨trivial, hi0⟩)).mono fun _ h => h.2
      have hev_j : ∀ᶠ k in atTop, AtlasInChart O (σ₂ bstar (ws (ns k))) j :=
        (hws_lim.eventually (hSj_open.mem_nhds ⟨trivial, hj0⟩)).mono fun _ h => h.2
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hev_i.and hev_j)
      have hOij : ∀ k, atlasCoord φ (σ₁ true (((ns (k + K₀) : ℂ) + 1)⁻¹)) i ∈ O i j ∧
          φ i j (atlasCoord φ (σ₁ true (((ns (k + K₀) : ℂ) + 1)⁻¹)) i) =
            atlasCoord φ (σ₂ bstar (ws (ns (k + K₀)))) j := by
        intro k
        have ⟨hki, hkj⟩ := hK₀ (k + K₀) (Nat.le_add_left _ _)
        have hs := hws_same (ns (k + K₀))
        rw [hbs_eq (k + K₀)] at hs
        have h1_j := mob_atlasSame_inChart hA hs hkj
        have hmem := mob_atlasCoord_mem_O hA hki h1_j.1
        exact ⟨hmem.1, hmem.2.trans h1_j.2⟩
      have hxi_U : atlasCoord φ (σ₁ true 0) i ∈ U i := (hA.2.1 i _).2 (hA.2.2.2.2.1 _ i hi0)
      have hyj_U : atlasCoord φ (σ₂ bstar wstar) j ∈ U j := (hA.2.1 j _).2 (hA.2.2.2.2.1 _ j hj0)
      have hci_lim := (hSi_diff.continuousOn.continuousAt (hSi_open.mem_nhds ⟨trivial, hi0⟩)).tendsto.comp
        (hinv_lim.comp (tendsto_add_atTop_nat K₀))
      have hcj_lim := (hSj_diff.continuousOn.continuousAt (hSj_open.mem_nhds ⟨trivial, hj0⟩)).tendsto.comp
        (hws_lim.comp (tendsto_add_atTop_nat K₀))
      have hgraph := hA.2.2.2.2.2.2.2 i j _ hxi_U _ hyj_U
        ⟨fun k => atlasCoord φ (σ₁ true (((ns (k + K₀) : ℂ) + 1)⁻¹)) i,
          fun k => (hOij k).1, hci_lim, hcj_lim.congr fun k => (hOij k).2.symm⟩
      have h1 : AtlasSame O φ (σ₁ true 0) (i, atlasCoord φ (σ₁ true 0) i) := ⟨hi0, rfl⟩
      have h2 : AtlasSame O φ (i, atlasCoord φ (σ₁ true 0) i) (j, atlasCoord φ (σ₂ bstar wstar) j) :=
        ⟨hgraph.1, hgraph.2⟩
      have h3 : AtlasSame O φ (σ₂ bstar wstar) (j, atlasCoord φ (σ₂ bstar wstar) j) := ⟨hj0, rfl⟩
      exact ⟨bstar, wstar, mob_atlasSame_symm hA (mob_atlasSame_trans hA (mob_atlasSame_trans hA h1 h2)
        (mob_atlasSame_symm hA h3))⟩
    · have hmem : ζ'⁻¹ ∈ S := by rw [hS_univ]; trivial
      obtain ⟨a, ζ, hs⟩ := hmem
      exact ⟨a, ζ, mob_atlasSame_trans hA hs
        (hσ₁_emb.1 false ζ'⁻¹ true ζ' (Or.inr ⟨by decide, inv_ne_zero hζ', (inv_inv ζ').symm⟩))⟩

private lemma mob_linear_from_entire (hPoly : T_holo_entire_polynomial_growth)
    {F g : ℂ → ℂ} {dg : ℂ} (hF : Differentiable ℂ F)
    (hg0 : g 0 = 0) (hdg : HasDerivAt g dg 0) (hdg_ne : dg ≠ 0)
    (hmatch : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), F ξ⁻¹ = (g ξ)⁻¹) :
    ∀ z : ℂ, F z = F 0 + deriv F 0 * z := by
  let k : ℂ → ℂ := fun ξ => if ξ = 0 then dg⁻¹ else ξ * F ξ⁻¹
  have hk_cont : Continuous k := by
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hslope : Tendsto (fun w : ℂ => (g w - g 0) / (w - 0)) (𝓝[≠] (0 : ℂ)) (𝓝 dg) :=
        (hasDerivAt_iff_tendsto_slope.mp hdg).congr fun w => slope_def_field g 0 w
      have hinv : Tendsto (fun w : ℂ => ((g w - g 0) / (w - 0))⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 dg⁻¹) :=
        hslope.inv₀ hdg_ne
      have hev : (fun w : ℂ => ((g w - g 0) / (w - 0))⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)] k := by
        filter_upwards [hmatch, self_mem_nhdsWithin] with w hwm hw0
        have hw0' : w ≠ 0 := hw0
        simp only [k, hw0', ite_false, hg0, sub_zero, inv_div, hwm]
        rw [div_eq_mul_inv]
      have hlim : Tendsto k (𝓝[≠] (0 : ℂ)) (𝓝 (k 0)) := by
        simpa only [k, ite_true] using hinv.congr' hev
      exact continuousWithinAt_compl_self.mp hlim
    · have hcont : ContinuousAt (fun w : ℂ => w * F w⁻¹) ξ :=
        continuousAt_id.mul (hF.continuous.continuousAt.comp (continuousAt_inv₀ hξ))
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hξ] with w hw
      simp [k, hw]
  intro z
  have hpoly := hPoly 1 F k hF hk_cont (fun w hw => by
    simp only [k, inv_ne_zero hw, ite_false, pow_one, inv_inv]
    field_simp [hw]) z
  have hsum : ∑ m ∈ Finset.range 2, (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 * z ^ m =
      F 0 + deriv F 0 * z := by
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  exact hpoly.trans hsum

private lemma mob_exists_sqrt (c : ℂ) (hc : c ≠ 0) : ∃ s : ℂ, s ^ 2 = c := by
  refine ⟨Complex.exp (Complex.log c / 2), ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hc]

private lemma mob_curveVel_of_matrix
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {σ₁ σ₂ : Bool → ℂ → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ)
    (hσ₁_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₁ a))
    {B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ} (hB_det : B.det = 1)
    (hmap : ∀ ζ, B 0 0 + B 0 1 * ζ ≠ 0 →
      AtlasSame O φ (σ₂ false ζ) (σ₁ false ((B 1 0 + B 1 1 * ζ) / (B 0 0 + B 0 1 * ζ))))
    {ζ : ℂ} {i : ι} (hlam : B 0 0 + B 0 1 * ζ ≠ 0)
    (hi : AtlasInChart O (σ₁ false ((B 1 0 + B 1 1 * ζ) / (B 0 0 + B 0 1 * ζ))) i) :
    AtlasSame O φ (σ₂ false ζ) (σ₁ false ((B 1 0 + B 1 1 * ζ) / (B 0 0 + B 0 1 * ζ))) ∧
    curveVel φ σ₂ false ζ i =
      ((B 0 0 + B 0 1 * ζ) ^ 2)⁻¹ •
        curveVel φ σ₁ false ((B 1 0 + B 1 1 * ζ) / (B 0 0 + B 0 1 * ζ)) i := by
  refine ⟨hmap ζ hlam, ?_⟩
  let num : ℂ → ℂ := fun z => B 1 0 + B 1 1 * z
  let den : ℂ → ℂ := fun z => B 0 0 + B 0 1 * z
  let rat : ℂ → ℂ := fun z => num z / den z
  have hnum_d : HasDerivAt num (B 1 1) ζ := by
    simpa only [zero_add, mul_one] using
      (hasDerivAt_const ζ (B 1 0)).fun_add ((hasDerivAt_id' ζ).const_mul (B 1 1))
  have hden_d : HasDerivAt den (B 0 1) ζ := by
    simpa only [zero_add, mul_one] using
      (hasDerivAt_const ζ (B 0 0)).fun_add ((hasDerivAt_id' ζ).const_mul (B 0 1))
  have hrat_d : HasDerivAt rat ((den ζ ^ 2)⁻¹) ζ := by
    have hq := hnum_d.div hden_d hlam
    have hcoeff : (B 1 1 * den ζ - num ζ * B 0 1) / den ζ ^ 2 = (den ζ ^ 2)⁻¹ := by
      have hdet : B 1 1 * den ζ - num ζ * B 0 1 = 1 := by
        have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
          simpa only [Matrix.det_fin_two] using hB_det
        dsimp only [num, den]; linear_combination hd
      rw [hdet, one_div]
    rwa [hcoeff] at hq
  have ⟨hS1_open, hS1_diff⟩ := mob_isOpen_and_diffOn hA isOpen_univ (hσ₁_hol false) i
  have hσ₁_d : HasDerivAt (fun w => atlasCoord φ (σ₁ false w) i)
      (curveVel φ σ₁ false (rat ζ) i) (rat ζ) :=
    (hS1_diff.differentiableAt (hS1_open.mem_nhds ⟨trivial, hi⟩)).hasDerivAt
  have hcomp : HasDerivAt (fun z => atlasCoord φ (σ₁ false (rat z)) i)
      ((den ζ ^ 2)⁻¹ • curveVel φ σ₁ false (rat ζ) i) ζ :=
    hσ₁_d.scomp ζ hrat_d
  have hev : (fun z => atlasCoord φ (σ₂ false z) i) =ᶠ[𝓝 ζ]
      fun z => atlasCoord φ (σ₁ false (rat z)) i := by
    have hden_ne : ∀ᶠ z in 𝓝 ζ, den z ≠ 0 := hden_d.continuousAt.eventually_ne hlam
    have hrat_in : ∀ᶠ z in 𝓝 ζ, AtlasInChart O (σ₁ false (rat z)) i :=
      Filter.mem_of_superset (hrat_d.continuousAt.preimage_mem_nhds (hS1_open.mem_nhds ⟨trivial, hi⟩))
        fun _ h => h.2
    filter_upwards [hden_ne, hrat_in] with z hz_ne hz_in
    exact (mob_atlasSame_inChart hA (mob_atlasSame_symm hA (hmap z hz_ne)) hz_in).2
  exact (hcomp.congr_of_eventuallyEq hev).deriv

private theorem mob_part1 (hOsg : T_holo_osgood) (hPoly : T_holo_entire_polynomial_growth)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {σ₁ σ₂ : Bool → ℂ → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ)
    (hσ₁_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₁ a))
    (hσ₂_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ₂ a))
    (hσ₁_emb : IsLineEmbedding O φ σ₁) (hσ₂_emb : IsLineEmbedding O φ σ₂)
    (himg : ∀ a ζ, ∃ a' ζ', AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ')) :
    ∃ B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ, B.det = 1 ∧
      (∀ a' ζ', ∃ a ζ, AtlasSame O φ (σ₂ a ζ) (σ₁ a' ζ')) ∧
      (∀ a ζ,
        let v := B.mulVec (p1LinearCoeff a ζ)
        (v 0 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ false (v 1 / v 0))) ∨
        (v 1 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ true (v 0 / v 1)))) ∧
      (∀ ζ i, let lam := B 0 0 + B 0 1 * ζ
        lam ≠ 0 →
        let w := (B 1 0 + B 1 1 * ζ) / lam
        AtlasInChart O (σ₁ false w) i →
        AtlasSame O φ (σ₂ false ζ) (σ₁ false w) ∧
        curveVel φ σ₂ false ζ i = (lam ^ 2)⁻¹ • curveVel φ σ₁ false w i) := by
  have hsurj := mob_surjective hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg
  obtain ⟨a_inf, ζ_inf, hinf⟩ := hsurj true 0
  have h_case_true0 : AtlasSame O φ (σ₂ true 0) (σ₁ true 0) →
      ∃ B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ, B.det = 1 ∧
        (∀ a ζ,
          let v := B.mulVec (p1LinearCoeff a ζ)
          (v 0 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ false (v 1 / v 0))) ∨
          (v 1 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ true (v 0 / v 1)))) := by
    intro ht0
    have hex : ∀ ζ : ℂ, ∃ w : ℂ, AtlasSame O φ (σ₂ false ζ) (σ₁ false w) := by
      intro ζ
      obtain ⟨b, w, hbw⟩ := himg false ζ
      cases b
      · exact ⟨w, hbw⟩
      · by_cases hw0 : w = 0
        · subst hw0
          have hp1 := hσ₂_emb.2.1 false ζ true 0 (mob_atlasSame_trans hA hbw (mob_atlasSame_symm hA ht0))
          rcases hp1 with ⟨h, _⟩ | ⟨_, hζne, hinv⟩
          · exact absurd h (by decide)
          · exact absurd hinv.symm (inv_ne_zero hζne)
        · exact ⟨w⁻¹, mob_atlasSame_trans hA hbw
            (hσ₁_emb.1 true w false w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩))⟩
    choose F hF_same using hex
    have hF_diff : Differentiable ℂ F := by
      intro ζ₀
      obtain ⟨w, _, _, _, hw_sd, hw_same, _⟩ :=
        mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg (hF_same ζ₀)
      have heq : F =ᶠ[𝓝 ζ₀] w := by
        filter_upwards [hw_same] with ζ hζ
        have hp1 := hσ₁_emb.2.1 false (F ζ) false (w ζ)
          (mob_atlasSame_trans hA (mob_atlasSame_symm hA (hF_same ζ)) hζ)
        rcases hp1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (h rfl).elim
      exact (hw_sd.hasDerivAt.congr_of_eventuallyEq heq).differentiableAt
    obtain ⟨g, dg, hg0, hdg_ne, hg_sd, hg_same, _⟩ :=
      mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg ht0
    have hmatch : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), F ξ⁻¹ = (g ξ)⁻¹ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hg_same, self_mem_nhdsWithin] with ξ hξ hξ0
      have hξ0' : ξ ≠ 0 := hξ0
      have hgne : g ξ ≠ 0 := by
        intro hgξ0
        rw [hgξ0] at hξ
        have hp1 := hσ₂_emb.2.1 true ξ true 0 (mob_atlasSame_trans hA hξ (mob_atlasSame_symm hA ht0))
        rcases hp1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hξ0' h
        · exact h rfl
      have hs1 := mob_atlasSame_trans hA (hσ₂_emb.1 false ξ⁻¹ true ξ
        (Or.inr ⟨by decide, inv_ne_zero hξ0', (inv_inv ξ).symm⟩)) hξ
      have hs2 := mob_atlasSame_trans hA (mob_atlasSame_symm hA (hF_same ξ⁻¹)) hs1
      have hs3 := mob_atlasSame_trans hA hs2 (hσ₁_emb.1 true (g ξ) false (g ξ)⁻¹
        (Or.inr ⟨by decide, hgne, rfl⟩))
      rcases hσ₁_emb.2.1 false (F ξ⁻¹) false (g ξ)⁻¹ hs3 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (h rfl).elim
    have hF_lin := mob_linear_from_entire hPoly hF_diff hg0 hg_sd.hasDerivAt hdg_ne hmatch
    have hc_ne : deriv F 0 ≠ 0 := by
      intro hc0
      have hF01 : F 0 = F 1 := by rw [hF_lin 0, hF_lin 1, hc0]; ring
      have hs := mob_atlasSame_trans hA (hF_same 0)
        (mob_atlasSame_symm hA (hF01 ▸ hF_same 1))
      rcases hσ₂_emb.2.1 false 0 false 1 hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact zero_ne_one h
      · exact h rfl
    obtain ⟨s, hs2⟩ := mob_exists_sqrt (deriv F 0)⁻¹ (inv_ne_zero hc_ne)
    have hs_ne : s ≠ 0 := by intro hs0; rw [hs0, zero_pow two_ne_zero] at hs2; exact inv_ne_zero hc_ne hs2.symm
    let d := F 0
    let c := deriv F 0
    let B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ := !![s, 0; s * d, s * c]
    have hB00 : B 0 0 = s := rfl
    have hB01 : B 0 1 = 0 := rfl
    have hB10 : B 1 0 = s * d := rfl
    have hB11 : B 1 1 = s * c := rfl
    have hB_det : B.det = 1 := by
      rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11, zero_mul, sub_zero]
      calc s * (s * c) = s ^ 2 * c := by ring
        _ = c⁻¹ * c := by rw [hs2]
        _ = 1 := inv_mul_cancel₀ hc_ne
    refine ⟨B, hB_det, fun a ζ => ?_⟩
    cases a
    · left
      have hv0 : B.mulVec (p1LinearCoeff false ζ) 0 = s := by
        simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Bool.false_eq_true, ite_false, ite_true, one_ne_zero, hB00, hB01]; ring
      have hv1 : B.mulVec (p1LinearCoeff false ζ) 1 = s * F ζ := by
        simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Bool.false_eq_true, ite_false, ite_true, one_ne_zero, hB10, hB11]
        rw [hF_lin ζ]; dsimp only [d, c]; ring
      refine ⟨by rwa [hv0], ?_⟩
      rw [hv0, hv1, mul_div_cancel_left₀ _ hs_ne]
      exact hF_same ζ
    · by_cases hζ0 : ζ = 0
      · subst hζ0; right
        have hv0 : B.mulVec (p1LinearCoeff true 0) 0 = 0 := by
          simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ite_true, one_ne_zero, ite_false, hB00, hB01]; ring
        have hv1 : B.mulVec (p1LinearCoeff true 0) 1 = s * c := by
          simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ite_true, one_ne_zero, ite_false, hB10, hB11]; ring
        refine ⟨by rw [hv1]; exact mul_ne_zero hs_ne hc_ne, ?_⟩
        rw [hv0, zero_div]; exact ht0
      · left
        have hv0 : B.mulVec (p1LinearCoeff true ζ) 0 = s * ζ := by
          simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ite_true, one_ne_zero, ite_false, hB00, hB01]; ring
        have hv1 : B.mulVec (p1LinearCoeff true ζ) 1 = s * ζ * F ζ⁻¹ := by
          simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            ite_true, one_ne_zero, ite_false, hB10, hB11]
          rw [hF_lin ζ⁻¹]; dsimp only [d, c]
          calc s * F 0 * ζ + s * deriv F 0 * 1 = s * ζ * F 0 + s * deriv F 0 * (ζ * ζ⁻¹) := by
                rw [mul_inv_cancel₀ hζ0]; ring
            _ = s * ζ * (F 0 + deriv F 0 * ζ⁻¹) := by ring
        refine ⟨by rw [hv0]; exact mul_ne_zero hs_ne hζ0, ?_⟩
        rw [hv0, hv1, mul_div_cancel_left₀ _ (mul_ne_zero hs_ne hζ0)]
        exact mob_atlasSame_trans hA (hσ₂_emb.1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩))
          (hF_same ζ⁻¹)
  have hB_main : ∃ B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ, B.det = 1 ∧
      (∀ a ζ,
        let v := B.mulVec (p1LinearCoeff a ζ)
        (v 0 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ false (v 1 / v 0))) ∨
        (v 1 ≠ 0 ∧ AtlasSame O φ (σ₂ a ζ) (σ₁ true (v 0 / v 1)))) := by
    have hnorm_inf : AtlasSame O φ (σ₂ true 0) (σ₁ true 0) ∨
        ∃ ζ_f : ℂ, AtlasSame O φ (σ₂ false ζ_f) (σ₁ true 0) := by
      cases a_inf
      · exact Or.inr ⟨ζ_inf, hinf⟩
      · by_cases hζ0 : ζ_inf = 0
        · subst hζ0; exact Or.inl hinf
        · exact Or.inr ⟨ζ_inf⁻¹, mob_atlasSame_trans hA
            (hσ₂_emb.1 false ζ_inf⁻¹ true ζ_inf (Or.inr ⟨by decide, inv_ne_zero hζ0, (inv_inv ζ_inf).symm⟩))
            hinf⟩
    rcases hnorm_inf with ht0 | ⟨ζ_f, hinf_f⟩
    · exact h_case_true0 ht0
    · have h_not_f : ∀ a ζ, ¬ P1Same a ζ false ζ_f →
          ∃ w : ℂ, AtlasSame O φ (σ₂ a ζ) (σ₁ false w) := by
        intro a ζ hne
        obtain ⟨b, w, hbw⟩ := himg a ζ
        cases b
        · exact ⟨w, hbw⟩
        · by_cases hw0 : w = 0
          · subst hw0
            exact (hne (hσ₂_emb.2.1 a ζ false ζ_f
              (mob_atlasSame_trans hA hbw (mob_atlasSame_symm hA hinf_f)))).elim
          · exact ⟨w⁻¹, mob_atlasSame_trans hA hbw
              (hσ₁_emb.1 true w false w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩))⟩
      have hex_F : ∀ w : ℂ, ∃ z : ℂ,
          (w = 0 → AtlasSame O φ (σ₂ true 0) (σ₁ false z)) ∧
          (w ≠ 0 → AtlasSame O φ (σ₂ false (ζ_f - w⁻¹)) (σ₁ false z)) := by
        intro w
        by_cases hw0 : w = 0
        · subst hw0
          obtain ⟨z, hz⟩ := h_not_f true 0 (by
            rintro (⟨h, _⟩ | ⟨_, h, _⟩)
            · exact absurd h (by decide)
            · exact h rfl)
          exact ⟨z, fun _ => hz, fun h => (h rfl).elim⟩
        · obtain ⟨z, hz⟩ := h_not_f false (ζ_f - w⁻¹) (by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · have : w⁻¹ = 0 := by linear_combination -h
              exact inv_ne_zero hw0 this
            · exact h rfl)
          exact ⟨z, fun h => (hw0 h).elim, fun _ => hz⟩
      choose F hF0 hFne using hex_F
      have hF_diff : Differentiable ℂ F := by
        intro w₀
        by_cases hw0 : w₀ = 0
        · subst hw0
          obtain ⟨u, _, _, _, hu_sd, hu_same, _⟩ :=
            mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg (hF0 0 rfl)
          let ψ : ℂ → ℂ := fun w => w / (ζ_f * w - 1)
          have hψ0 : ψ 0 = 0 := by simp [ψ]
          have hden0 : ζ_f * (0 : ℂ) - 1 ≠ 0 := by norm_num
          have hψ_d : DifferentiableAt ℂ ψ 0 :=
            differentiableAt_id.div (((differentiableAt_id.const_mul ζ_f).sub (differentiableAt_const 1))) hden0
          have hcomp : DifferentiableAt ℂ (fun w => u (ψ w)) 0 :=
            (hψ0 ▸ hu_sd.hasDerivAt.differentiableAt).comp 0 hψ_d
          have heq : F =ᶠ[𝓝 (0 : ℂ)] fun w => u (ψ w) := by
            have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ζ_f * w - 1 ≠ 0 :=
              (((continuousAt_id.const_mul ζ_f).sub continuousAt_const).eventually_ne hden0)
            have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), AtlasSame O φ (σ₂ true (ψ w)) (σ₁ false (u (ψ w))) :=
              hψ_d.continuousAt.tendsto.eventually
                (by rwa [hψ0] : ∀ᶠ z in 𝓝 (ψ 0), AtlasSame O φ (σ₂ true z) (σ₁ false (u z)))
            filter_upwards [h1, h2] with w hw_den hw_u
            by_cases hwz : w = 0
            · subst hwz; rw [hψ0] at hw_u
              rcases hσ₁_emb.2.1 false (F 0) false (u 0)
                (mob_atlasSame_trans hA (mob_atlasSame_symm hA (hF0 0 rfl)) hw_u) with ⟨_, h⟩ | ⟨h, _⟩
              · rw [hψ0]; exact h
              · exact (h rfl).elim
            · have hne1 : ζ_f - w⁻¹ ≠ 0 := by
                intro h0; apply hw_den; field_simp [hwz] at h0; linear_combination h0
              have hinv_eq : (ζ_f - w⁻¹)⁻¹ = ψ w := by
                dsimp only [ψ]; field_simp [hwz, hw_den]
              have hs1 := mob_atlasSame_trans hA (mob_atlasSame_symm hA (hFne w hwz))
                (mob_atlasSame_trans hA (hσ₂_emb.1 false (ζ_f - w⁻¹) true (ψ w)
                  (Or.inr ⟨by decide, hne1, hinv_eq.symm⟩)) hw_u)
              rcases hσ₁_emb.2.1 false (F w) false (u (ψ w)) hs1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact (h rfl).elim
          exact hcomp.congr_of_eventuallyEq heq
        · obtain ⟨u, _, _, _, hu_sd, hu_same, _⟩ :=
            mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg (hFne w₀ hw0)
          let ψ : ℂ → ℂ := fun w => ζ_f - w⁻¹
          have hψ_d : DifferentiableAt ℂ ψ w₀ :=
            (differentiableAt_const ζ_f).sub (differentiableAt_inv hw0)
          have hcomp : DifferentiableAt ℂ (fun w => u (ψ w)) w₀ :=
            hu_sd.hasDerivAt.differentiableAt.comp w₀ hψ_d
          have heq : F =ᶠ[𝓝 w₀] fun w => u (ψ w) := by
            filter_upwards [isOpen_ne.mem_nhds hw0, hψ_d.continuousAt.tendsto.eventually hu_same] with w hw hw_u
            have hs := mob_atlasSame_trans hA (mob_atlasSame_symm hA (hFne w hw)) hw_u
            rcases hσ₁_emb.2.1 false (F w) false (u (ψ w)) hs with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact (h rfl).elim
          exact hcomp.congr_of_eventuallyEq heq
      obtain ⟨g, dg, hg0, hdg_ne, hg_sd, hg_same, _⟩ :=
        mob_local_holo hOsg hA hσ₁_hol hσ₂_hol hσ₁_emb hσ₂_emb himg hinf_f
      let g1 : ℂ → ℂ := fun ξ => g (ζ_f - ξ)
      have hg1_0 : g1 0 = 0 := by simp [g1, hg0]
      have hg1_d : HasDerivAt g1 (-dg) 0 := by
        have hsub : HasDerivAt (fun ξ : ℂ => ζ_f - ξ) (-1) 0 := by
          simpa only [zero_sub] using (hasDerivAt_const (0 : ℂ) ζ_f).fun_sub (hasDerivAt_id' (0 : ℂ))
        have h1 : HasDerivAt g dg (ζ_f - 0) := by simpa only [sub_zero] using hg_sd.hasDerivAt
        have hcomp : HasDerivAt (fun ξ : ℂ => g (ζ_f - ξ)) (dg * (-1)) 0 := h1.comp 0 hsub
        simpa only [mul_neg_one] using hcomp
      have hmatch : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), F ξ⁻¹ = (g1 ξ)⁻¹ := by
        have hsub_cont : ContinuousAt (fun ξ : ℂ => ζ_f - ξ) 0 := continuousAt_const.sub continuousAt_id
        have hsub_ev : ∀ᶠ ξ in 𝓝 (0 : ℂ), AtlasSame O φ (σ₂ false (ζ_f - ξ)) (σ₁ true (g1 ξ)) :=
          hsub_cont.tendsto.eventually (by simpa only [sub_zero] using hg_same)
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsub_ev, self_mem_nhdsWithin] with ξ hξ hξ0
        have hξ0' : ξ ≠ 0 := hξ0
        have hg1_ne : g1 ξ ≠ 0 := by
          intro h0
          rw [h0] at hξ
          rcases hσ₂_emb.2.1 false (ζ_f - ξ) false ζ_f
            (mob_atlasSame_trans hA hξ (mob_atlasSame_symm hA hinf_f)) with ⟨_, h⟩ | ⟨h, _⟩
          · exact hξ0' (by linear_combination -h)
          · exact h rfl
        have hFξ := hFne ξ⁻¹ (inv_ne_zero hξ0')
        rw [inv_inv] at hFξ
        have hs := mob_atlasSame_trans hA (mob_atlasSame_symm hA hFξ)
          (mob_atlasSame_trans hA hξ (hσ₁_emb.1 true (g1 ξ) false (g1 ξ)⁻¹
            (Or.inr ⟨by decide, hg1_ne, rfl⟩)))
        rcases hσ₁_emb.2.1 false (F ξ⁻¹) false (g1 ξ)⁻¹ hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (h rfl).elim
      have hF_lin := mob_linear_from_entire hPoly hF_diff hg1_0 hg1_d (neg_ne_zero.mpr hdg_ne) hmatch
      have hc_ne : deriv F 0 ≠ 0 := by
        intro hc0
        have hF01 : F 0 = F 1 := by rw [hF_lin 0, hF_lin 1, hc0]; ring
        have hs := mob_atlasSame_trans hA (hF0 0 rfl)
          (mob_atlasSame_symm hA (hF01 ▸ hFne 1 one_ne_zero))
        rcases hσ₂_emb.2.1 true 0 false (ζ_f - 1⁻¹) hs with ⟨h, _⟩ | ⟨_, h, _⟩
        · exact absurd h (by decide)
        · exact h rfl
      obtain ⟨s, hs2⟩ := mob_exists_sqrt (deriv F 0)⁻¹ (inv_ne_zero hc_ne)
      have hs_ne : s ≠ 0 := by intro hs0; rw [hs0, zero_pow two_ne_zero] at hs2; exact inv_ne_zero hc_ne hs2.symm
      let d := F 0
      let c := deriv F 0
      let B : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ :=
        !![s * ζ_f, -s; s * (d * ζ_f + c), -s * d]
      have hB00 : B 0 0 = s * ζ_f := rfl
      have hB01 : B 0 1 = -s := rfl
      have hB10 : B 1 0 = s * (d * ζ_f + c) := rfl
      have hB11 : B 1 1 = -s * d := rfl
      have hB_det : B.det = 1 := by
        rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11]
        calc s * ζ_f * (-s * d) - -s * (s * (d * ζ_f + c)) = s ^ 2 * c := by ring
          _ = c⁻¹ * c := by rw [hs2]
          _ = 1 := inv_mul_cancel₀ hc_ne
      refine ⟨B, hB_det, fun a ζ => ?_⟩
      cases a
      · have hv0 : B.mulVec (p1LinearCoeff false ζ) 0 = s * (ζ_f - ζ) := by
          simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Bool.false_eq_true, ite_false, ite_true, one_ne_zero, hB00, hB01]; ring
        have hv1 : B.mulVec (p1LinearCoeff false ζ) 1 = s * (d * (ζ_f - ζ) + c) := by
          simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Bool.false_eq_true, ite_false, ite_true, one_ne_zero, hB10, hB11]; ring
        by_cases hζ : ζ = ζ_f
        · subst hζ; right
          have hv0' : B.mulVec (p1LinearCoeff false ζ) 0 = 0 := by rw [hv0]; ring
          have hv1' : B.mulVec (p1LinearCoeff false ζ) 1 = s * c := by rw [hv1]; ring
          refine ⟨by rw [hv1']; exact mul_ne_zero hs_ne hc_ne, ?_⟩
          rw [hv0', zero_div]; exact hinf_f
        · left
          have hsub_ne : ζ_f - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ)
          refine ⟨by rw [hv0]; exact mul_ne_zero hs_ne hsub_ne, ?_⟩
          have hdiv : B.mulVec (p1LinearCoeff false ζ) 1 / B.mulVec (p1LinearCoeff false ζ) 0 =
              F (ζ_f - ζ)⁻¹ := by
            calc B.mulVec (p1LinearCoeff false ζ) 1 / B.mulVec (p1LinearCoeff false ζ) 0
                = (s * (d * (ζ_f - ζ) + c)) / (s * (ζ_f - ζ)) := by rw [hv0, hv1]
              _ = d + c * (ζ_f - ζ)⁻¹ := by
                    rw [mul_div_mul_left _ _ hs_ne, add_div, mul_div_cancel_right₀ _ hsub_ne, div_eq_mul_inv]
              _ = F (ζ_f - ζ)⁻¹ := (hF_lin (ζ_f - ζ)⁻¹).symm
          rw [hdiv]
          have hF_at := hFne (ζ_f - ζ)⁻¹ (inv_ne_zero hsub_ne)
          rwa [inv_inv, sub_sub_cancel] at hF_at
      · by_cases hζ0 : ζ = 0
        · subst hζ0; left
          have hv0 : B.mulVec (p1LinearCoeff true 0) 0 = -s := by
            simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              ite_true, one_ne_zero, ite_false, hB00, hB01]; ring
          have hv1 : B.mulVec (p1LinearCoeff true 0) 1 = -s * d := by
            simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              ite_true, one_ne_zero, ite_false, hB10, hB11]; ring
          refine ⟨by rw [hv0]; exact neg_ne_zero.mpr hs_ne, ?_⟩
          rw [hv0, hv1, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hs_ne)]
          exact hF0 0 rfl
        · have hv0 : B.mulVec (p1LinearCoeff true ζ) 0 = s * (ζ_f * ζ - 1) := by
            simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              ite_true, one_ne_zero, ite_false, hB00, hB01]; ring
          have hv1 : B.mulVec (p1LinearCoeff true ζ) 1 = s * (d * (ζ_f * ζ - 1) + c * ζ) := by
            simp only [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              ite_true, one_ne_zero, ite_false, hB10, hB11]; ring
          by_cases hprod : ζ_f * ζ - 1 = 0
          · right
            have hζinv : ζ⁻¹ = ζ_f := by
              have h1 : ζ_f * ζ = 1 := sub_eq_zero.mp hprod
              calc ζ⁻¹ = (ζ_f * ζ) * ζ⁻¹ := by rw [h1, one_mul]
                _ = ζ_f := by rw [mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
            have hv0' : B.mulVec (p1LinearCoeff true ζ) 0 = 0 := by rw [hv0, hprod, mul_zero]
            have hv1' : B.mulVec (p1LinearCoeff true ζ) 1 = s * (c * ζ) := by rw [hv1, hprod, mul_zero, zero_add]
            refine ⟨by rw [hv1']; exact mul_ne_zero hs_ne (mul_ne_zero hc_ne hζ0), ?_⟩
            rw [hv0', zero_div]
            exact mob_atlasSame_trans hA
              (hσ₂_emb.1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) (hζinv ▸ hinf_f)
          · left
            refine ⟨by rw [hv0]; exact mul_ne_zero hs_ne hprod, ?_⟩
            have hsub_ne : ζ_f - ζ⁻¹ ≠ 0 := by
              intro h0; apply hprod; field_simp [hζ0] at h0; linear_combination h0
            have hdiv : B.mulVec (p1LinearCoeff true ζ) 1 / B.mulVec (p1LinearCoeff true ζ) 0 =
                F (ζ_f - ζ⁻¹)⁻¹ := by
              have hsub_eq : ζ_f - ζ⁻¹ = (ζ_f * ζ - 1) / ζ := by
                rw [sub_div, mul_div_cancel_right₀ _ hζ0, one_div]
              calc B.mulVec (p1LinearCoeff true ζ) 1 / B.mulVec (p1LinearCoeff true ζ) 0
                  = (s * (d * (ζ_f * ζ - 1) + c * ζ)) / (s * (ζ_f * ζ - 1)) := by rw [hv0, hv1]
                _ = d + c * (ζ / (ζ_f * ζ - 1)) := by
                      rw [mul_div_mul_left _ _ hs_ne, add_div, mul_div_cancel_right₀ _ hprod, mul_div_assoc]
                _ = d + c * (ζ_f - ζ⁻¹)⁻¹ := by rw [hsub_eq, inv_div]
                _ = F (ζ_f - ζ⁻¹)⁻¹ := (hF_lin (ζ_f - ζ⁻¹)⁻¹).symm
            rw [hdiv]
            have hF_at := hFne (ζ_f - ζ⁻¹)⁻¹ (inv_ne_zero hsub_ne)
            rw [inv_inv, sub_sub_cancel] at hF_at
            exact mob_atlasSame_trans hA
              (hσ₂_emb.1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hF_at
  obtain ⟨B, hB_det, hB_map⟩ := hB_main
  refine ⟨B, hB_det, hsurj, hB_map, fun ζ i hlam hi => ?_⟩
  refine mob_curveVel_of_matrix hA hσ₁_hol hB_det (fun z hz => ?_) hlam hi
  have hv0 : B.mulVec (p1LinearCoeff false z) 0 = B 0 0 + B 0 1 * z := by
    simp [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : B.mulVec (p1LinearCoeff false z) 1 = B 1 0 + B 1 1 * z := by
    simp [p1LinearCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases hB_map false z with ⟨_, hs⟩ | ⟨hv1_ne, hs⟩
  · rwa [hv0, hv1] at hs
  · have hdiv_ne : B.mulVec (p1LinearCoeff false z) 0 / B.mulVec (p1LinearCoeff false z) 1 ≠ 0 :=
      div_ne_zero (by rwa [hv0]) hv1_ne
    have hs' := mob_atlasSame_trans hA hs (hσ₁_emb.1 true _ false _
      (Or.inr ⟨by decide, hdiv_ne, rfl⟩))
    rw [inv_div, hv0, hv1] at hs'; exact hs'

/-! ### Part D: Implicit-Function Derivative Lemma (`Part 2`) -/

private theorem mob_part2 (hOsg : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {m₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    {g : ℂ → MPt} {γ : ℂ → ι × (Fin 3 → ℂ)} {v₁ : MPt}
    {a₁ : Bool} {ζ₁ : ℂ} {i : ι}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W) (h0W : (0 : MPt) ∈ W)
    (hm₁_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => m₁ p.1 a p.2))
    (hm₁_emb0 : IsLineEmbedding O φ (m₁ 0))
    (hm₁_p1 : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ a' ζ', P1Same a ζ a' ζ' →
      AtlasSame O φ (m₁ y a ζ) (m₁ y a' ζ'))
    (hg_an : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hg_deriv : HasDerivAt g v₁ 0)
    (hγ_in : ∀ᶠ s in 𝓝 (0 : ℂ), AtlasInChart O (γ s) i)
    (hγ_an : AnalyticAt ℂ (fun s : ℂ => atlasCoord φ (γ s) i) 0)
    (hγ0 : AtlasSame O φ (γ 0) (m₁ 0 a₁ ζ₁))
    (hγ_ev : ∀ᶠ s in 𝓝 (0 : ℂ), ∃ a' ζ', AtlasSame O φ (γ s) (m₁ (g s) a' ζ'))
    (hi : AtlasInChart O (m₁ 0 a₁ ζ₁) i) :
    ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (γ s) i) 0 =
        deriv (fun s : ℂ => atlasCoord φ (m₁ (s • v₁) a₁ ζ₁) i) 0 +
          t • curveVel φ (m₁ 0) a₁ ζ₁ i := by
  let M : MPt × ℂ → Fin 3 → ℂ := fun p => atlasCoord φ (m₁ p.1 a₁ p.2) i
  have ⟨hSm_open, hSm_diff⟩ := mob_isOpen_and_diffOn hA (hW_open.prod isOpen_univ) (hm₁_hol a₁) i
  have hM_an : AnalyticAt ℂ M (0, ζ₁) :=
    mob_an_fin3 hOsg hSm_open hSm_diff (0, ζ₁) ⟨⟨h0W, Set.mem_univ _⟩, hi⟩
  have hvel_eq : curveVel φ (m₁ 0) a₁ ζ₁ i = fderiv ℂ M (0, ζ₁) (0, 1) := by
    have hd : HasDerivAt (fun w : ℂ => ((0 : MPt), w)) (0, 1) ζ₁ :=
      (hasDerivAt_const ζ₁ (0 : MPt)).prodMk (hasDerivAt_id' ζ₁)
    exact (hM_an.differentiableAt.hasFDerivAt.comp_hasDerivAt ζ₁ hd).deriv
  have hdir_eq : deriv (fun s : ℂ => atlasCoord φ (m₁ (s • v₁) a₁ ζ₁) i) 0 =
      fderiv ℂ M (0, ζ₁) (v₁, 0) := by
    have hd : HasDerivAt (fun s : ℂ => (s • v₁, ζ₁)) (v₁, 0) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s • v₁) v₁ 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v₁
      exact h1.prodMk (hasDerivAt_const (0 : ℂ) ζ₁)
    have hfd : HasFDerivAt M (fderiv ℂ M (0, ζ₁)) ((0 : ℂ) • v₁, ζ₁) := by
      rw [zero_smul]; exact hM_an.differentiableAt.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hd).deriv
  have hvel_ne : curveVel φ (m₁ 0) a₁ ζ₁ i ≠ 0 := hm₁_emb0.2.2 a₁ ζ₁ i hi
  have hc_ex : ∃ c : Fin 3, curveVel φ (m₁ 0) a₁ ζ₁ i c ≠ 0 := by
    by_contra hall; push Not at hall; exact hvel_ne (funext hall)
  obtain ⟨c, hc⟩ := hc_ex
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, M (g p.1, p.2) c - atlasCoord φ (γ p.1) i c)
  have hF_an : AnalyticAt ℂ F (0, ζ₁) := by
    have hgp_an : AnalyticAt ℂ (fun p : ℂ × ℂ => (g p.1, p.2)) (0, ζ₁) :=
      (hg_an.comp_of_eq (analyticAt_fst (p := ((0 : ℂ), ζ₁))) rfl).prod
        (analyticAt_snd (p := ((0 : ℂ), ζ₁)))
    have hM_comp : AnalyticAt ℂ (fun p : ℂ × ℂ => M (g p.1, p.2) c) (0, ζ₁) :=
      ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (hM_an.comp_of_eq hgp_an (by simp [hg0]))
    have hγ_comp : AnalyticAt ℂ (fun p : ℂ × ℂ => atlasCoord φ (γ p.1) i c) (0, ζ₁) :=
      ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (hγ_an.comp_of_eq (analyticAt_fst (p := ((0 : ℂ), ζ₁))) rfl)
    exact (analyticAt_fst (p := ((0 : ℂ), ζ₁))).prod (hM_comp.sub hγ_comp)
  let L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fderiv ℂ F (0, ζ₁)
  have hF_sfd : HasStrictFDerivAt F L (0, ζ₁) := hF_an.hasStrictFDerivAt
  have hL_fst : ∀ p : ℂ × ℂ, (L p).1 = p.1 := by
    intro p
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => (F q).1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0, ζ₁) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × ℂ => (F q).1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp L) (0, ζ₁) :=
      hasFDerivAt_fst.comp (0, ζ₁) hF_sfd.hasFDerivAt
    exact congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f p) (h2.unique h1)
  let α : ℂ := (L (1, 0)).2
  let dv : ℂ := curveVel φ (m₁ 0) a₁ ζ₁ i c
  have hL01 : (L (0, 1)).2 = dv := by
    have hcur : HasDerivAt (fun w : ℂ => (F (0, w)).2) dv ζ₁ := by
      have h1 : HasDerivAt (fun w : ℂ => M (0, w) c) dv ζ₁ := by
        have hd : HasDerivAt (fun w : ℂ => ((0 : MPt), w)) (0, 1) ζ₁ :=
          (hasDerivAt_const ζ₁ (0 : MPt)).prodMk (hasDerivAt_id' ζ₁)
        have h2 := (ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt ζ₁
          (hM_an.differentiableAt.hasFDerivAt.comp_hasDerivAt ζ₁ hd)
        simpa only [Function.comp_def, dv, hvel_eq, ContinuousLinearMap.proj_apply] using h2
      simpa only [F, hg0, sub_zero] using h1.fun_sub (hasDerivAt_const ζ₁ (atlasCoord φ (γ 0) i c))
    have hcur2 : HasDerivAt (fun w : ℂ => (F (0, w)).2) (L (0, 1)).2 ζ₁ := by
      have hd : HasDerivAt (fun w : ℂ => ((0 : ℂ), w)) (0, 1) ζ₁ :=
        (hasDerivAt_const ζ₁ (0 : ℂ)).prodMk (hasDerivAt_id' ζ₁)
      exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt ζ₁
        (hF_sfd.hasFDerivAt.comp_hasDerivAt ζ₁ hd)
    exact hcur2.unique hcur
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun p => (p.1, α * p.1 + dv * p.2)
      invFun := fun q => (q.1, dv⁻¹ * (q.2 - α * q.1))
      map_add' := fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => Prod.ext rfl (by
        change α * (x₁ + y₁) + dv * (x₂ + y₂) = (α * x₁ + dv * x₂) + (α * y₁ + dv * y₂); ring)
      map_smul' := fun r x => Prod.ext rfl (by simp [smul_eq_mul]; ring)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by
        dsimp only
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ hc])
      right_inv := fun ⟨u, v⟩ => Prod.ext rfl (by
        dsimp only
        rw [mul_inv_cancel_left₀ hc, add_sub_cancel])
      continuous_toFun := continuous_fst.prodMk ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk (continuous_const.mul
        (continuous_snd.sub (continuous_const.mul continuous_fst))) }
  have he_eq : (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = L := by
    refine ContinuousLinearMap.ext fun ⟨ds, dw⟩ => ?_
    have hsplit : (ds, dw) = ds • ((1 : ℂ), (0 : ℂ)) + dw • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    ext
    · rw [hL_fst]; rfl
    · conv_rhs => rw [hsplit, map_add, map_smul, map_smul]
      change α * ds + dv * dw = ds * (L (1, 0)).2 + dw * (L (0, 1)).2
      rw [hL01]; ring
  have hF_e : HasStrictFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (0, ζ₁) := by rwa [he_eq]
  let ψ_loc := hF_e.toOpenPartialHomeomorph F
  have h0_src : ((0 : ℂ), ζ₁) ∈ ψ_loc.source := hF_e.mem_toOpenPartialHomeomorph_source
  have hF00 : F (0, ζ₁) = (0, 0) := by
    ext
    · rfl
    · simp only [F, M, hg0]
      have hcoord0 := (mob_atlasSame_inChart hA (mob_atlasSame_symm hA hγ0) hi).2
      rw [hcoord0, sub_self]
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp ψ_loc.open_source (0, ζ₁) h0_src
  have hpull := mob_p1_nhds_pullback hA hW_open h0W hm₁_hol hm₁_emb0 hm₁_p1
    hg_an.continuousAt hg0 hγ_in hγ_an.continuousAt hγ0 hγ_ev hi ε₀ hε₀_pos
  let w_hol : ℂ → ℂ := fun s => (ψ_loc.symm (s, 0)).2
  have hinv_sfd : HasStrictFDerivAt ψ_loc.symm (e.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (0, 0) := by
    have h := hF_e.to_localInverse
    rwa [hF00] at h
  have hw_diff : DifferentiableAt ℂ w_hol 0 := by
    let ι₀ : ℂ → ℂ × ℂ := fun s => (s, 0)
    have h0 : HasDerivAt ι₀ (1, 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    have hfd : HasFDerivAt ψ_loc.symm (e.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (ι₀ 0) :=
      hinv_sfd.hasFDerivAt
    have h1 : HasDerivAt (fun s : ℂ => ψ_loc.symm (ι₀ s))
        ((e.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (1, 0)) 0 :=
      hfd.comp_hasDerivAt 0 h0
    exact h1.differentiableAt.snd
  have hw0 : w_hol 0 = ζ₁ := by
    have h := ψ_loc.left_inv h0_src
    have hval : ψ_loc (0, ζ₁) = (0, 0) := hF00
    rw [hval] at h
    exact congrArg Prod.snd h
  have hev_coord : (fun s : ℂ => atlasCoord φ (γ s) i) =ᶠ[𝓝 (0 : ℂ)]
      fun s : ℂ => M (g s, w_hol s) := by
    filter_upwards [hpull, hγ_in, Metric.ball_mem_nhds (0 : ℂ) hε₀_pos] with s ⟨u, hu_ball, hu_same⟩ hs_in hs_ball
    have hsu_src : (s, u) ∈ ψ_loc.source := by
      apply hε₀_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hs_ball) (Metric.mem_ball.mp hu_ball)
    have hcoord_eq := (mob_atlasSame_inChart hA hu_same hs_in).2
    have hFsu : F (s, u) = (s, 0) := by
      ext
      · rfl
      · simp only [F, M, hcoord_eq, sub_self]
    have hu_eq : w_hol s = u := by
      have h := ψ_loc.left_inv hsu_src
      have hv : ψ_loc (s, u) = (s, 0) := hFsu
      rw [hv] at h
      exact congrArg Prod.snd h
    rw [hu_eq]
    exact hcoord_eq.symm
  have hchain : HasDerivAt (fun s : ℂ => M (g s, w_hol s))
      (fderiv ℂ M (0, ζ₁) (v₁, deriv w_hol 0)) 0 := by
    have hp : HasDerivAt (fun s : ℂ => (g s, w_hol s)) (v₁, deriv w_hol 0) 0 :=
      hg_deriv.prodMk hw_diff.hasDerivAt
    have hfd : HasFDerivAt M (fderiv ℂ M (0, ζ₁)) (g 0, w_hol 0) := by
      rw [hg0, hw0]; exact hM_an.differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hp
  refine ⟨deriv w_hol 0, ?_⟩
  rw [(hchain.congr_of_eventuallyEq hev_coord).deriv, hdir_eq, hvel_eq]
  have hsplit : (v₁, deriv w_hol 0) = (v₁, (0 : ℂ)) + deriv w_hol 0 • ((0 : MPt), (1 : ℂ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul]

/-- Proof of `T_7_1_p1_line_mobius`. -/
theorem S_7_1_p1_line_mobius_v1 (hOsg : T_holo_osgood) (hPoly : T_holo_entire_polynomial_growth) :
    T_7_1_p1_line_mobius :=
  ⟨fun hA h1 h2 he1 he2 himg => mob_part1 hOsg hPoly hA h1 h2 he1 he2 himg,
   fun hA hW h0 hm1 he0 hp1 hg hg0 hgd hγi hγa hγ0 hγe hi =>
     mob_part2 hOsg hA hW h0 hm1 he0 hp1 hg hg0 hgd hγi hγa hγ0 hγe hi⟩

end ProjectiveTwistorEinsteinGerms.Cards
