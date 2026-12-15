module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_central_calibration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Solution for `T_7_1_holomorphic_central_calibration` (Block OBX-2)

Constructs a jointly holomorphic family of central calibrations `k(x)` of `L|_{ℓ_x} ≅ 𝒪(1)`
extending `κ` along `ℓ_0`, using a finite subcover of `Metric.closedBall (0 : ℂ) 2` for both `ℙ¹`
charts, local holomorphic square roots via `T_7_1_holo_root_near_one`, and gluing on the overlap
annulus `1/2 ≤ ‖ζ‖ ≤ 2`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private lemma obx2_eq_of_sq_eq_near_one {a b : ℂ} (hsq : a ^ 2 = b ^ 2)
    (ha : ‖a - 1‖ < 1 / 4) (hb : ‖b - 1‖ < 3 / 4) : a = b := by
  have hfac : (a - b) * (a + b) = 0 := by
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have h2 : (2 : ℂ) = (1 - a) + (1 - b) := by linear_combination hadd
    have hnorm2 : (2 : ℝ) ≤ ‖a - 1‖ + ‖b - 1‖ := by
      calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖(1 - a) + (1 - b)‖ := by rw [h2]
        _ ≤ ‖1 - a‖ + ‖1 - b‖ := norm_add_le _ _
        _ = ‖a - 1‖ + ‖b - 1‖ := by rw [norm_sub_rev 1 a, norm_sub_rev 1 b]
    linarith

private lemma obx2_finset_min_pos {α : Type} (F : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ F, 0 < f a) : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ F, r ≤ f a := by
  classical
  by_cases hFe : F.Nonempty
  · refine ⟨(F.image f).min' (hFe.image f), ?_, fun a ha =>
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩
    have hmem := Finset.min'_mem (F.image f) (hFe.image f)
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
    rw [← haeq]; exact hf a ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    exact ⟨1, one_pos, fun a ha => by rw [hFe] at ha; simp at ha⟩

private lemma obx2_compact_tube_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set ℂ} (hK : IsCompact K) {P : E → ℂ → Prop}
    (hP : ∀ ζ₀ ∈ K, ∃ ρ > 0, ∃ η > 0, ∀ x ∈ Metric.ball (0 : E) ρ,
      ∀ ζ ∈ Metric.ball ζ₀ η, P x ζ) :
    ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : E) ρ, ∀ ζ ∈ K, P x ζ := by
  classical
  choose ρ hρ_pos η hη_pos hball using hP
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover
    (fun p : {ζ₀ : ℂ // ζ₀ ∈ K} => Metric.ball p.1 (η p.1 p.2))
    (fun _ => Metric.isOpen_ball)
    (fun ζ hζ => Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Metric.mem_ball_self (hη_pos ζ hζ)⟩)
  obtain ⟨ρ_min, hρ_min_pos, hρ_le⟩ := obx2_finset_min_pos F (fun p => ρ p.1 p.2)
    (fun p _ => hρ_pos p.1 p.2)
  refine ⟨ρ_min, hρ_min_pos, fun x hx ζ hζ => ?_⟩
  obtain ⟨p, hpF, hζp⟩ := Set.mem_iUnion₂.mp (hF_cov hζ)
  exact hball p.1 p.2 x (Metric.ball_subset_ball (hρ_le p hpF) hx) ζ hζp

private lemma obx2_atlasCoord_mem_O {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) : atlasCoord φ p i ∈ O i j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  exact (hA.2.2.2.2.2.2.1 i p.1 j _ h1 (by rwa [h2])).1

private lemma obx2_atlasCoord_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have h4 := (hA.2.2.2.2.2.2.1 i p.1 j _ h1 (by rwa [h2])).2
  simpa only [atlasCoord, h2] using h4.symm

private lemma obx2_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {i : ι}
    (hs : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h1 := hA.2.2.2.2.1 p.1 q.1 hs.1
  have h2 := hA.2.2.2.2.2.1 p.1 q.1 p.2 hs.1
  have ⟨hmem, heq⟩ := hA.2.2.2.2.2.2.1 q.1 p.1 i _ h1 (by rwa [h2])
  have hq : φ p.1 q.1 p.2 = q.2 := hs.2
  rw [h2] at heq
  rw [hq] at hmem heq
  exact ⟨hmem, heq.symm⟩

private lemma obx2_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} (hs : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  have hq : φ p.1 q.1 p.2 = q.2 := hs.2
  exact ⟨by rw [← hq]; exact hA.2.2.2.2.1 p.1 q.1 hs.1,
    by rw [← hq]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hs.1⟩

private lemma obx2_lam_ne_zero {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hLB : IsHoloLineBundle U O φ lam)
    {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j) : lam i j y ≠ 0 := by
  intro h0
  have hcoc := hLB.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hLB.2.1 i y ((hA.2.1 i j).2 hy)] at hcoc
  exact zero_ne_one hcoc

private lemma obx2_isOpen_and_diffOn {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (a : Bool) (i : ι) :
    IsOpen {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i} ∧
    DifferentiableOn ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i)
      {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i} := by
  let S : Set (MPt × ℂ) := {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hloc : ∀ p₀ ∈ S, S ∈ 𝓝 p₀ ∧
      DifferentiableAt ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) p₀ := by
    intro p₀ hp₀
    obtain ⟨j, hj_in, hj_diff⟩ := hℓ_hol a p₀ ⟨hp₀.1, Set.mem_univ _⟩
    have hmemO : atlasCoord φ (ℓ p₀.1 a p₀.2) j ∈ O j i :=
      obx2_atlasCoord_mem_O hA hj_in.self_of_nhds hp₀.2
    have hpreO : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, atlasCoord φ (ℓ p.1 a p.2) j ∈ O j i :=
      hj_diff.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds hmemO)
    have hW_ev : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, p.1 ∈ W :=
      continuous_fst.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hp₀.1)
    have hS_ev : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, p ∈ S := by
      filter_upwards [hW_ev, hj_in, hpreO] with p hpW hpj hpO
      exact ⟨hpW, (hA.2.2.2.2.2.2.1 _ j i _ hpj hpO).1⟩
    have hcomp : DifferentiableAt ℂ (fun p : MPt × ℂ => φ j i (atlasCoord φ (ℓ p.1 a p.2) j)) p₀ :=
      ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hmemO)).comp p₀ hj_diff
    have hev : (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) =ᶠ[𝓝 p₀]
        fun p : MPt × ℂ => φ j i (atlasCoord φ (ℓ p.1 a p.2) j) := by
      filter_upwards [hj_in, hS_ev] with p hpj hpS
      exact (obx2_atlasCoord_trans hA hpj hpS.2).symm
    exact ⟨hS_ev, hcomp.congr_of_eventuallyEq hev⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => (hloc p₀ hp₀).1,
    fun p₀ hp₀ => (hloc p₀ hp₀).2.differentiableWithinAt⟩

private lemma obx2_an_fin3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hOsg : T_holo_osgood) {U : Set E} (hU : IsOpen U)
    {f : E → Fin 3 → ℂ} (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  refine AnalyticAt.pi fun c => hOsg E U (fun y => f y c) hU
    (fun y hy => (ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt
      y (hf y hy)) x hx

private lemma obx2_curveVel_p1 {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    {x : MPt} {ζ : ℂ} {i : ι} (hx : x ∈ W) (hemb : IsLineEmbedding O φ (ℓ x)) (hζ : ζ ≠ 0)
    (hi : AtlasInChart O (ℓ x false ζ) i) :
    curveVel φ (ℓ x) false ζ i = -(ζ ^ 2)⁻¹ • curveVel φ (ℓ x) true ζ⁻¹ i := by
  have ⟨hi', _⟩ := obx2_atlasSame_inChart hA
    (hemb.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hi
  have ⟨hSo_t, hSd_t⟩ := obx2_isOpen_and_diffOn hA hW_open hℓ_hol true i
  have hFt : HasDerivAt (fun ξ => atlasCoord φ (ℓ x true ξ) i) (curveVel φ (ℓ x) true ζ⁻¹ i) ζ⁻¹ :=
    ((hSd_t.differentiableAt (hSo_t.mem_nhds (x := (x, ζ⁻¹)) ⟨hx, hi'⟩)).comp ζ⁻¹
      ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ => atlasCoord φ (ℓ x true w⁻¹) i)
      (-(ζ ^ 2)⁻¹ • curveVel φ (ℓ x) true ζ⁻¹ i) ζ :=
    hFt.scomp ζ (hasDerivAt_inv hζ)
  have hev : (fun w : ℂ => atlasCoord φ (ℓ x false w) i) =ᶠ[𝓝 ζ]
      fun w : ℂ => atlasCoord φ (ℓ x true w⁻¹) i := by
    have ⟨hSo_f, _⟩ := obx2_isOpen_and_diffOn hA hW_open hℓ_hol false i
    have hc : ContinuousAt (fun w : ℂ => (x, w)) ζ := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (hSo_f.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩),
      isOpen_ne.mem_nhds hζ] with w hw hw0
    exact (obx2_atlasSame_inChart hA
      (hemb.1 false w true w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩)) hw.2).2.symm
  exact (hcomp.congr_of_eventuallyEq hev).deriv

/-- Step 1 of OBX-2: construct the disk-glued calibration `kdisk` on `Metric.ball 0 r × {|ζ| ≤ 2}`. -/
private theorem obx2_build_kdisk
    (hOsg : T_holo_osgood) (hRoot : T_7_1_holo_root_near_one)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hUnl : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∃ (r : ℝ) (kdisk : MPt → Bool → ℂ → ι → ℂ),
      0 < r ∧
      (∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2)) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, IsLineEmbedding O φ (ℓ x)) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, ∀ a ζ i j, ‖ζ‖ ≤ 1 →
        AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
        kdisk x a ζ j = (lam i j (atlasCoord φ (ℓ x a ζ) i))⁻¹ * kdisk x a ζ i) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, ∀ a ζ i, ‖ζ‖ ≤ 1 →
        AtlasInChart O (ℓ x a ζ) i → kdisk x a ζ i ≠ 0) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, ∀ a ζ i, ‖ζ‖ ≤ 1 →
        AtlasInChart O (ℓ x a ζ) i →
        kdisk x a ζ i ^ 2 * ((if a then (1 : ℂ) else -1) *
          τ i (atlasCoord φ (ℓ x a ζ) i) (curveVel φ (ℓ x) a ζ i)) = 1) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r, ∀ ζ : ℂ, (1 / 2 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 →
        ∀ j, AtlasInChart O (ℓ x false ζ) j → kdisk x false ζ j = ζ * kdisk x true ζ⁻¹ j) ∧
      (∀ a ζ i, ‖ζ‖ ≤ 1 → AtlasInChart O (ℓ 0 a ζ) i → kdisk 0 a ζ i = κ a ζ i) ∧
      (∀ a j (p : MPt × ℂ), p.1 ∈ Metric.ball (0 : MPt) r → AtlasInChart O (ℓ p.1 a p.2) j →
        ‖p.2‖ < 2 → AnalyticAt ℂ (fun q : MPt × ℂ => kdisk q.1 a q.2 j) p) := by
  rcases hUnl.1 with ⟨hA, hLB, ⟨W₀, hW₀_nhds, hℓ_hol₀⟩, hemb_ev, _hnorm0, _haK_diff, _haK_tr,
    hτ_diff, hτ_tr, _hβ_diff, _hβ_coc, hκ_diff, hκ_tr, hκ_p1, hκ_ne, hκ_cal⟩
  have hcomb : W₀ ∩ {x | IsLineEmbedding O φ (ℓ x)} ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hW₀_nhds (hemb_ev.mono fun x hx => hx.1)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hcomb
  let B₀ : Set MPt := Metric.ball (0 : MPt) r₀
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have h0B₀ : (0 : MPt) ∈ B₀ := Metric.mem_ball_self hr₀_pos
  have hℓ_hol : ∀ a, IsAtlasHolOn O φ (B₀ ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2) :=
    fun a p hp => hℓ_hol₀ a p ⟨(hr₀_sub hp.1).1, hp.2⟩
  have hemb_B₀ : ∀ x ∈ B₀, IsLineEmbedding O φ (ℓ x) := fun x hx => (hr₀_sub hx).2
  let S_ch : Bool → ι → Set (MPt × ℂ) :=
    fun a i => {p : MPt × ℂ | p.1 ∈ B₀ ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hS_open : ∀ a i, IsOpen (S_ch a i) := fun a i =>
    (obx2_isOpen_and_diffOn hA hB₀_open hℓ_hol a i).1
  have hF_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (S_ch a i) :=
    fun a i => obx2_an_fin3 hOsg (hS_open a i) (obx2_isOpen_and_diffOn hA hB₀_open hℓ_hol a i).2
  have hvel_eq : ∀ a i x ζ, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i →
      curveVel φ (ℓ x) a ζ i =
        fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (0, 1) := by
    intro a i x ζ hx hi
    have hF := (hF_an a i (x, ζ) ⟨hx, hi⟩).differentiableAt.hasFDerivAt
    have hd := (hF.comp ζ (hasFDerivAt_prodMk_right x ζ)).hasDerivAt.deriv
    change deriv (fun w : ℂ => atlasCoord φ (ℓ x a w) i) ζ = _ at hd
    simpa only [curveVel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hd
  have hvel_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => curveVel φ (ℓ p.1) a p.2 i) (S_ch a i) := by
    intro a i p hp
    have h1 : AnalyticAt ℂ (fun q : MPt × ℂ =>
        fderiv ℂ (fun r : MPt × ℂ => atlasCoord φ (ℓ r.1 a r.2) i) q (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : MPt), (1 : ℂ))).analyticAt _).comp
        (hF_an a i p hp).fderiv
    exact h1.congr (Filter.eventually_of_mem ((hS_open a i).mem_nhds hp) fun q hq =>
      (hvel_eq a i q.1 q.2 hq.1 hq.2).symm)
  have hvel_tr : ∀ a x ζ i j, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
      curveVel φ (ℓ x) a ζ j =
        fderiv ℂ (φ i j) (atlasCoord φ (ℓ x a ζ) i) (curveVel φ (ℓ x) a ζ i) := by
    intro a x ζ i j hx hi hj
    rw [hvel_eq a i x ζ hx hi, hvel_eq a j x ζ hx hj]
    have hFi := (hF_an a i (x, ζ) ⟨hx, hi⟩).differentiableAt.hasFDerivAt
    have hmemO := obx2_atlasCoord_mem_O hA hi hj
    have hφ := ((hA.2.2.2.1 i j).differentiableAt ((hA.2.1 i j).1.mem_nhds hmemO)).hasFDerivAt
    have hev : (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) j) =ᶠ[𝓝 (x, ζ)]
        fun p : MPt × ℂ => φ i j (atlasCoord φ (ℓ p.1 a p.2) i) := by
      filter_upwards [(hS_open a i).mem_nhds ⟨hx, hi⟩, (hS_open a j).mem_nhds ⟨hx, hj⟩]
        with p hp1 hp2
      exact (obx2_atlasCoord_trans hA hp1.2 hp2.2).symm
    have hFj := (hφ.comp (x, ζ) hFi).congr_of_eventuallyEq hev
    rw [hFj.fderiv]; rfl
  have hown_chart : ∀ x ∈ B₀, ∀ a ζ, AtlasInChart O (ℓ x a ζ) (ℓ x a ζ).1 := by
    intro x hx a ζ
    obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x, ζ) ⟨hx, Set.mem_univ _⟩
    have hU : (ℓ x a ζ).2 ∈ U (ℓ x a ζ).1 := (hA.2.1 _ j).2 hj_in.self_of_nhds
    show (ℓ x a ζ).2 ∈ O (ℓ x a ζ).1 (ℓ x a ζ).1
    rwa [(hA.2.2.1 _).1]
  obtain ⟨δ, sq, hδ_pos, _hδ_le, hsq1, hsq_an, hsq_prop⟩ :=
    hRoot 2 (by norm_num) (1 / 4) (by norm_num)
  let fτ : MPt → Bool → ℂ → ι → ℂ := fun x a ζ i =>
    (if a then (1 : ℂ) else -1) * τ i (atlasCoord φ (ℓ x a ζ) i) (curveVel φ (ℓ x) a ζ i)
  let qloc : MPt → Bool → ℂ → ι → ℂ := fun x a ζ i => (κ a ζ i ^ 2 * fτ x a ζ i)⁻¹
  let rtr : MPt → Bool → ℂ → ι → ι → ℂ := fun x a ζ i j =>
    lam i j (atlasCoord φ (ℓ 0 a ζ) i) / lam i j (atlasCoord φ (ℓ x a ζ) i)
  let kloc : MPt → Bool → ℂ → ι → ℂ := fun x a ζ i => κ a ζ i * sq (qloc x a ζ i)
  have hfτ_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => fτ p.1 a p.2 i) (S_ch a i) := by
    intro a i p hp
    have hF_in_U : atlasCoord φ (ℓ p.1 a p.2) i ∈ U i := by
      have hmem := obx2_atlasCoord_mem_O hA hp.2 hp.2; rwa [(hA.2.2.1 _).1] at hmem
    have hτ_comp : ∀ c : Fin 3, AnalyticAt ℂ
        (fun q : MPt × ℂ => τ i (atlasCoord φ (ℓ q.1 a q.2) i) (Pi.single c 1)) p := by
      intro c
      have h1 : AnalyticAt ℂ (fun z => τ i z (Pi.single c 1)) (atlasCoord φ (ℓ p.1 a p.2) i) :=
        hOsg (Fin 3 → ℂ) (U i) (fun z => τ i z (Pi.single c 1)) (hA.1 i)
          (fun z hz => ((ContinuousLinearMap.apply ℂ ℂ (Pi.single c (1 : ℂ)) :
            ((Fin 3 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt
            z (hτ_diff i z hz))) _ hF_in_U
      exact h1.comp (g := fun z => τ i z (Pi.single c 1))
        (f := fun q : MPt × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (hF_an a i p hp)
    have hexp : (fun q : MPt × ℂ => fτ q.1 a q.2 i) =
        fun q : MPt × ℂ => (if a then (1 : ℂ) else -1) *
          ∑ c : Fin 3, curveVel φ (ℓ q.1) a q.2 i c *
            τ i (atlasCoord φ (ℓ q.1 a q.2) i) (Pi.single c 1) := by
      funext q; simp only [fτ]; congr 1
      have hv : curveVel φ (ℓ q.1) a q.2 i =
          ∑ c : Fin 3, curveVel φ (ℓ q.1) a q.2 i c • Pi.single c (1 : ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]
    rw [hexp]
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun c _ => ?_)
    exact (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (hvel_an a i p hp)).fun_mul (hτ_comp c)
  have hfτ_0 : ∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → κ a ζ i ^ 2 * fτ 0 a ζ i = 1 := by
    intro a ζ i hi
    have hcal := hκ_cal a ζ i hi
    simp only [fτ]
    cases a
    · simp only [Bool.false_eq_true, ite_false] at hcal ⊢; linear_combination -hcal
    · simp only [ite_true] at hcal ⊢; linear_combination hcal
  have hqloc_0 : ∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → qloc 0 a ζ i = 1 := fun a ζ i hi => by
    simp only [qloc, hfτ_0 a ζ i hi, inv_one]
  have hfτ_tr : ∀ x a ζ i j, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
      fτ x a ζ j = lam i j (atlasCoord φ (ℓ x a ζ) i) ^ 2 * fτ x a ζ i := by
    intro x a ζ i j hx hi hj
    simp only [fτ]
    rw [← obx2_atlasCoord_trans hA hi hj, hvel_tr a x ζ i j hx hi hj,
      hτ_tr i j _ (obx2_atlasCoord_mem_O hA hi hj)]
    ring
  have hqloc_tr : ∀ x a ζ i j, x ∈ B₀ →
      AtlasInChart O (ℓ 0 a ζ) i → AtlasInChart O (ℓ 0 a ζ) j →
      AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
      qloc x a ζ j = rtr x a ζ i j ^ 2 * qloc x a ζ i := by
    intro x a ζ i j hx hi0 hj0 hi hj
    have hlam0 : lam i j (atlasCoord φ (ℓ 0 a ζ) i) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi0 hj0)
    have hlamx : lam i j (atlasCoord φ (ℓ x a ζ) i) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi hj)
    simp only [qloc, rtr, hκ_tr a ζ i j hi0 hj0, hfτ_tr x a ζ i j hx hi hj]
    field_simp [hlam0, hlamx]
  have hqloc_p1 : ∀ x ζ i, x ∈ B₀ → ζ ≠ 0 →
      AtlasInChart O (ℓ 0 false ζ) i → AtlasInChart O (ℓ x false ζ) i →
      qloc x false ζ i = qloc x true ζ⁻¹ i := by
    intro x ζ i hx hζ hi0 hi
    have ⟨hi0', _⟩ := obx2_atlasSame_inChart hA
      ((hemb_B₀ 0 h0B₀).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hi0
    have ⟨_hi', hcoord⟩ := obx2_atlasSame_inChart hA
      ((hemb_B₀ x hx).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hi
    simp only [qloc, fτ, Bool.false_eq_true, ite_false, ite_true, hκ_p1 ζ i hζ hi0 hi0',
      obx2_curveVel_p1 hA hB₀_open hℓ_hol hx (hemb_B₀ x hx) hζ hi, ← hcoord, map_smul, smul_eq_mul]
    congr 1; field_simp [hζ]
  have hκ_an : ∀ a i, AnalyticOnNhd ℂ (fun ζ => κ a ζ i) {ζ | AtlasInChart O (ℓ 0 a ζ) i} := by
    intro a i
    have hopen : IsOpen {ζ | AtlasInChart O (ℓ 0 a ζ) i} := by
      have heq : {ζ : ℂ | AtlasInChart O (ℓ 0 a ζ) i} =
          (fun ζ : ℂ => ((0 : MPt), ζ)) ⁻¹' S_ch a i := by ext ζ; simp [S_ch, h0B₀]
      rw [heq]; exact (hS_open a i).preimage (continuous_const.prodMk continuous_id)
    exact hOsg ℂ _ _ hopen (hκ_diff a i)
  have hqloc_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => qloc p.1 a p.2 i)
      {p : MPt × ℂ | p ∈ S_ch a i ∧ AtlasInChart O (ℓ 0 a p.2) i ∧ fτ p.1 a p.2 i ≠ 0} := by
    intro a i p ⟨hpS, hp0, hfne⟩
    have hκp : AnalyticAt ℂ (fun q : MPt × ℂ => κ a q.2 i) p :=
      (hκ_an a i p.2 hp0).comp (g := fun ζ => κ a ζ i) (f := Prod.snd) analyticAt_snd
    exact ((hκp.pow 2).fun_mul (hfτ_an a i p hpS)).fun_inv
      (mul_ne_zero (pow_ne_zero 2 (hκ_ne a p.2 i hp0)) hfne)
  -- Finite cover of closedBall 0 2 for each a : Bool.
  let iDef : ι := (ℓ 0 false 0).1
  have hcover_disk : ∀ a : Bool, ∃ (F_a : Finset ℂ) (ic : ℂ → ι) (ηc : ℂ → ℝ) (ρc : ℂ → ℝ),
      (∀ c ∈ F_a, 0 < ηc c ∧ 0 < ρc c) ∧
      Metric.closedBall (0 : ℂ) 2 ⊆ ⋃ c ∈ F_a, Metric.ball c (ηc c / 2) ∧
      (∀ c ∈ F_a, ∀ x ∈ Metric.ball (0 : MPt) (ρc c), ∀ ζ ∈ Metric.ball c (ηc c),
        x ∈ B₀ ∧ AtlasInChart O (ℓ x a ζ) (ic c) ∧ AtlasInChart O (ℓ 0 a ζ) (ic c) ∧
        qloc x a ζ (ic c) ∈ Metric.ball (1 : ℂ) δ ∧ fτ x a ζ (ic c) ≠ 0) := by
    intro a; classical
    have hpt : ∀ ζ₀ ∈ Metric.closedBall (0 : ℂ) 2,
        ∃ (i₀ : ι) (ρ : ℝ), 0 < ρ ∧ ∃ (η : ℝ), 0 < η ∧
          ∀ x ∈ Metric.ball (0 : MPt) ρ, ∀ ζ ∈ Metric.ball ζ₀ η,
            x ∈ B₀ ∧ AtlasInChart O (ℓ x a ζ) i₀ ∧ AtlasInChart O (ℓ 0 a ζ) i₀ ∧
            qloc x a ζ i₀ ∈ Metric.ball (1 : ℂ) δ ∧ fτ x a ζ i₀ ≠ 0 := by
      intro ζ₀ _
      let i₀ := (ℓ 0 a ζ₀).1
      have hi₀ : AtlasInChart O (ℓ 0 a ζ₀) i₀ := hown_chart 0 h0B₀ a ζ₀
      have hf0 : fτ 0 a ζ₀ i₀ ≠ 0 := by
        intro h0; have h1 := hfτ_0 a ζ₀ i₀ hi₀; rw [h0, mul_zero] at h1; exact zero_ne_one h1
      have hq0 : qloc 0 a ζ₀ i₀ = 1 := hqloc_0 a ζ₀ i₀ hi₀
      have hq_cont := (hqloc_an a i₀ (0, ζ₀) ⟨⟨h0B₀, hi₀⟩, hi₀, hf0⟩).continuousAt
      have hf_cont := (hfτ_an a i₀ (0, ζ₀) ⟨h0B₀, hi₀⟩).continuousAt
      have h0_open : IsOpen {ζ : ℂ | AtlasInChart O (ℓ 0 a ζ) i₀} := by
        have heq : {ζ : ℂ | AtlasInChart O (ℓ 0 a ζ) i₀} =
            (fun ζ : ℂ => ((0 : MPt), ζ)) ⁻¹' S_ch a i₀ := by ext ζ; simp [S_ch, h0B₀]
        rw [heq]; exact (hS_open a i₀).preimage (continuous_const.prodMk continuous_id)
      have hev : ∀ᶠ p : MPt × ℂ in 𝓝 (0, ζ₀),
          p ∈ S_ch a i₀ ∧ AtlasInChart O (ℓ 0 a p.2) i₀ ∧
          qloc p.1 a p.2 i₀ ∈ Metric.ball (1 : ℂ) δ ∧ fτ p.1 a p.2 i₀ ≠ 0 := by
        filter_upwards [(hS_open a i₀).mem_nhds ⟨h0B₀, hi₀⟩,
          continuous_snd.continuousAt.preimage_mem_nhds (h0_open.mem_nhds hi₀),
          hq_cont.preimage_mem_nhds (by rw [hq0]; exact Metric.ball_mem_nhds 1 hδ_pos),
          hf_cont.eventually_ne hf0] with p h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev
      refine ⟨i₀, ρ, hρ_pos, ρ, hρ_pos, fun x hx ζ hζ => ?_⟩
      have hp : (x, ζ) ∈ Metric.ball ((0 : MPt), ζ₀) ρ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hζ)
      have ⟨h1, h2, h3, h4⟩ := hρ_sub hp
      exact ⟨h1.1, h1.2, h2, h3, h4⟩
    choose ic ρc hρc_pos ηc hηc_pos hprop using hpt
    obtain ⟨F_sub, hF_cov⟩ := (isCompact_closedBall (0 : ℂ) 2).elim_finite_subcover
      (fun p : {ζ₀ : ℂ // ζ₀ ∈ Metric.closedBall (0 : ℂ) 2} => Metric.ball p.1 (ηc p.1 p.2 / 2))
      (fun _ => Metric.isOpen_ball)
      (fun ζ hζ => Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Metric.mem_ball_self (half_pos (hηc_pos ζ hζ))⟩)
    let F_a : Finset ℂ := F_sub.image Subtype.val
    let ic' : ℂ → ι := fun c => if h : c ∈ Metric.closedBall (0 : ℂ) 2 then ic c h else iDef
    let ηc' : ℂ → ℝ := fun c => if h : c ∈ Metric.closedBall (0 : ℂ) 2 then ηc c h else 1
    let ρc' : ℂ → ℝ := fun c => if h : c ∈ Metric.closedBall (0 : ℂ) 2 then ρc c h else 1
    refine ⟨F_a, ic', ηc', ρc', ?_, ?_, ?_⟩
    · intro c hc; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
      simp only [ηc', ρc', p.2, dite_true]; exact ⟨hηc_pos p.1 p.2, hρc_pos p.1 p.2⟩
    · intro ζ hζ; obtain ⟨p, hpF, hζp⟩ := Set.mem_iUnion₂.mp (hF_cov hζ)
      refine Set.mem_iUnion₂.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hpF, rfl⟩, ?_⟩
      simpa only [ηc', p.2, dite_true] using hζp
    · intro c hc x hx ζ hζ; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
      simp only [ic', ηc', ρc', p.2, dite_true] at hx hζ ⊢; exact hprop p.1 p.2 x hx ζ hζ
  obtain ⟨F_f, ic_f, ηc_f, ρc_f, hpos_f, hcov_f, hprop_f⟩ := hcover_disk false
  obtain ⟨F_t, ic_t, ηc_t, ρc_t, hpos_t, hcov_t, hprop_t⟩ := hcover_disk true
  have hrtr_tube : ∀ (a : Bool) (i₁ i₂ : ι) (K : Set ℂ), IsCompact K →
      (∀ ζ ∈ K, AtlasInChart O (ℓ 0 a ζ) i₁ ∧ AtlasInChart O (ℓ 0 a ζ) i₂) →
      ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ, ∀ ζ ∈ K, ‖rtr x a ζ i₁ i₂ - 1‖ < 1 / 4 := by
    intro a i₁ i₂ K hK hK_in
    refine obx2_compact_tube_ball hK fun ζ₀ hζ₀ => ?_
    have ⟨hi₁, hi₂⟩ := hK_in ζ₀ hζ₀
    have hmemO0 := obx2_atlasCoord_mem_O hA hi₁ hi₂
    have hlam_cont : ContinuousAt (fun p : MPt × ℂ => lam i₁ i₂ (atlasCoord φ (ℓ p.1 a p.2) i₁))
        (0, ζ₀) :=
      ((hLB.1 i₁ i₂).continuousOn.continuousAt ((hA.2.1 i₁ i₂).1.mem_nhds hmemO0)).comp
        (g := lam i₁ i₂) (f := fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i₁)
        (hF_an a i₁ (0, ζ₀) ⟨h0B₀, hi₁⟩).continuousAt
    have hlam0_cont : ContinuousAt (fun p : MPt × ℂ => lam i₁ i₂ (atlasCoord φ (ℓ 0 a p.2) i₁))
        (0, ζ₀) :=
      ((hLB.1 i₁ i₂).continuousOn.continuousAt ((hA.2.1 i₁ i₂).1.mem_nhds hmemO0)).comp
        (g := lam i₁ i₂) (f := fun p : MPt × ℂ => atlasCoord φ (ℓ 0 a p.2) i₁)
        (((hF_an a i₁ (0, ζ₀) ⟨h0B₀, hi₁⟩).continuousAt).comp
          (g := fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i₁)
          (f := fun p : MPt × ℂ => ((0 : MPt), p.2))
          (continuousAt_const.prodMk continuousAt_snd))
    have hlam_ne : lam i₁ i₂ (atlasCoord φ (ℓ 0 a ζ₀) i₁) ≠ 0 := obx2_lam_ne_zero hA hLB hmemO0
    have hrtr_cont := hlam0_cont.div hlam_cont hlam_ne
    have hlim : Tendsto (fun p : MPt × ℂ => ‖rtr p.1 a p.2 i₁ i₂ - 1‖) (𝓝 (0, ζ₀))
        (𝓝 ‖rtr 0 a ζ₀ i₁ i₂ - 1‖) := (hrtr_cont.sub continuousAt_const).norm
    rw [show rtr 0 a ζ₀ i₁ i₂ = 1 from div_self hlam_ne, sub_self, norm_zero] at hlim
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    refine ⟨ρ, hρ_pos, ρ, hρ_pos, fun x hx ζ hζ => ?_⟩
    exact hρ_sub (show (x, ζ) ∈ Metric.ball ((0 : MPt), ζ₀) ρ from by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hζ))
  have hρ_ff_ex : ∀ p ∈ F_f ×ˢ F_f, ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ,
      ∀ ζ ∈ Metric.closedBall p.1 (ηc_f p.1 / 2) ∩ Metric.closedBall p.2 (ηc_f p.2 / 2),
        ‖rtr x false ζ (ic_f p.1) (ic_f p.2) - 1‖ < 1 / 4 := by
    intro ⟨c₁, c₂⟩ hp
    have ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hp
    exact hrtr_tube false (ic_f c₁) (ic_f c₂) _
      ((isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall) fun ζ ⟨hζ1, hζ2⟩ =>
      ⟨(hprop_f c₁ hc₁ 0 (Metric.mem_ball_self (hpos_f c₁ hc₁).2) ζ
          (Metric.closedBall_subset_ball (half_lt_self (hpos_f c₁ hc₁).1) hζ1)).2.2.1,
       (hprop_f c₂ hc₂ 0 (Metric.mem_ball_self (hpos_f c₂ hc₂).2) ζ
          (Metric.closedBall_subset_ball (half_lt_self (hpos_f c₂ hc₂).1) hζ2)).2.2.1⟩
  have hρ_tt_ex : ∀ p ∈ F_t ×ˢ F_t, ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ,
      ∀ ζ ∈ Metric.closedBall p.1 (ηc_t p.1 / 2) ∩ Metric.closedBall p.2 (ηc_t p.2 / 2),
        ‖rtr x true ζ (ic_t p.1) (ic_t p.2) - 1‖ < 1 / 4 := by
    intro ⟨c₁, c₂⟩ hp
    have ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hp
    exact hrtr_tube true (ic_t c₁) (ic_t c₂) _
      ((isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall) fun ζ ⟨hζ1, hζ2⟩ =>
      ⟨(hprop_t c₁ hc₁ 0 (Metric.mem_ball_self (hpos_t c₁ hc₁).2) ζ
          (Metric.closedBall_subset_ball (half_lt_self (hpos_t c₁ hc₁).1) hζ1)).2.2.1,
       (hprop_t c₂ hc₂ 0 (Metric.mem_ball_self (hpos_t c₂ hc₂).2) ζ
          (Metric.closedBall_subset_ball (half_lt_self (hpos_t c₂ hc₂).1) hζ2)).2.2.1⟩
  let Kcross : ℂ → ℂ → Set ℂ := fun c₁ c₂ =>
    Metric.closedBall c₁ (ηc_f c₁ / 2) ∩
      {ζ : ℂ | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 ∧ ζ⁻¹ ∈ Metric.closedBall c₂ (ηc_t c₂ / 2)}
  have hρ_ft_ex : ∀ p ∈ F_f ×ˢ F_t, ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ,
      ∀ ζ ∈ Kcross p.1 p.2, ‖rtr x false ζ (ic_f p.1) (ic_t p.2) - 1‖ < 1 / 4 := by
    intro ⟨c₁, c₂⟩ hp
    have ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hp
    have hK_closed : IsClosed {ζ : ℂ | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 ∧
        ζ⁻¹ ∈ Metric.closedBall c₂ (ηc_t c₂ / 2)} := by
      let Aset : Set ℂ := {ζ : ℂ | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2}
      have hA_closed : IsClosed Aset :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      have hinv_cont : ContinuousOn (fun ζ : ℂ => ζ⁻¹) Aset := fun ζ hζ =>
        (continuousAt_inv₀ (by
          intro h0; have hge : (1 / 2 : ℝ) ≤ ‖ζ‖ := hζ.1; rw [h0, norm_zero] at hge; linarith)).continuousWithinAt
      have heq : {ζ : ℂ | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 ∧
          ζ⁻¹ ∈ Metric.closedBall c₂ (ηc_t c₂ / 2)} =
          Aset ∩ (fun ζ : ℂ => ζ⁻¹) ⁻¹' Metric.closedBall c₂ (ηc_t c₂ / 2) := by
        ext ζ; simp [Aset, and_assoc]
      rw [heq]
      exact hinv_cont.preimage_isClosed_of_isClosed hA_closed Metric.isClosed_closedBall
    exact hrtr_tube false (ic_f c₁) (ic_t c₂) (Kcross c₁ c₂)
      ((isCompact_closedBall _ _).inter_right hK_closed) fun ζ ⟨hζ1, hge, _, hζ2⟩ => by
        have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
        have h1 := hprop_f c₁ hc₁ 0 (Metric.mem_ball_self (hpos_f c₁ hc₁).2) ζ
          (Metric.closedBall_subset_ball (half_lt_self (hpos_f c₁ hc₁).1) hζ1)
        have h2 := hprop_t c₂ hc₂ 0 (Metric.mem_ball_self (hpos_t c₂ hc₂).2) ζ⁻¹
          (Metric.closedBall_subset_ball (half_lt_self (hpos_t c₂ hc₂).1) hζ2)
        have hsame := (hemb_B₀ 0 h0B₀).1 true ζ⁻¹ false ζ
          (Or.inr ⟨by decide, inv_ne_zero hζ0, (inv_inv ζ).symm⟩)
        exact ⟨h1.2.2.1, (obx2_atlasSame_inChart hA hsame h2.2.2.1).1⟩
  classical
  choose ρ_ff hρ_ff_pos hρ_ff_prop using hρ_ff_ex
  choose ρ_tt hρ_tt_pos hρ_tt_prop using hρ_tt_ex
  choose ρ_ft hρ_ft_pos hρ_ft_prop using hρ_ft_ex
  obtain ⟨r_f, hr_f_pos, hr_f_le⟩ := obx2_finset_min_pos F_f ρc_f (fun c hc => (hpos_f c hc).2)
  obtain ⟨r_t, hr_t_pos, hr_t_le⟩ := obx2_finset_min_pos F_t ρc_t (fun c hc => (hpos_t c hc).2)
  obtain ⟨r_ff, hr_ff_pos, hr_ff_le⟩ :=
    obx2_finset_min_pos (F_f ×ˢ F_f).attach (fun p => ρ_ff p.1 p.2) (fun p _ => hρ_ff_pos p.1 p.2)
  obtain ⟨r_tt, hr_tt_pos, hr_tt_le⟩ :=
    obx2_finset_min_pos (F_t ×ˢ F_t).attach (fun p => ρ_tt p.1 p.2) (fun p _ => hρ_tt_pos p.1 p.2)
  obtain ⟨r_ft, hr_ft_pos, hr_ft_le⟩ :=
    obx2_finset_min_pos (F_f ×ˢ F_t).attach (fun p => ρ_ft p.1 p.2) (fun p _ => hρ_ft_pos p.1 p.2)
  let r : ℝ := min r₀ (min r_f (min r_t (min r_ff (min r_tt r_ft))))
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min hr_f_pos (lt_min hr_t_pos (lt_min hr_ff_pos (lt_min hr_tt_pos hr_ft_pos))))
  let B : Set MPt := Metric.ball (0 : MPt) r
  have hB_sub0 : B ⊆ B₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hB_f : ∀ c ∈ F_f, B ⊆ Metric.ball (0 : MPt) (ρc_f c) := fun c hc =>
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans (hr_f_le c hc)))
  have hB_t : ∀ c ∈ F_t, B ⊆ Metric.ball (0 : MPt) (ρc_t c) := fun c hc =>
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hr_t_le c hc))))
  have hB_ff : ∀ (p : ℂ × ℂ) (hp : p ∈ F_f ×ˢ F_f), B ⊆ Metric.ball (0 : MPt) (ρ_ff p hp) := fun p hp =>
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (hr_ff_le ⟨p, hp⟩ (Finset.mem_attach _ _))))))
  have hB_tt : ∀ (p : ℂ × ℂ) (hp : p ∈ F_t ×ˢ F_t), B ⊆ Metric.ball (0 : MPt) (ρ_tt p hp) := fun p hp =>
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (hr_tt_le ⟨p, hp⟩ (Finset.mem_attach _ _)))))))
  have hB_ft : ∀ (p : ℂ × ℂ) (hp : p ∈ F_f ×ˢ F_t), B ⊆ Metric.ball (0 : MPt) (ρ_ft p hp) := fun p hp =>
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (hr_ft_le ⟨p, hp⟩ (Finset.mem_attach _ _)))))))
  have hkloc_compat : ∀ x a ζ i₁ i₂, x ∈ B₀ →
      AtlasInChart O (ℓ 0 a ζ) i₁ → AtlasInChart O (ℓ 0 a ζ) i₂ →
      AtlasInChart O (ℓ x a ζ) i₁ → AtlasInChart O (ℓ x a ζ) i₂ →
      qloc x a ζ i₁ ∈ Metric.ball (1 : ℂ) δ → qloc x a ζ i₂ ∈ Metric.ball (1 : ℂ) δ →
      ‖rtr x a ζ i₁ i₂ - 1‖ < 1 / 4 →
      kloc x a ζ i₂ = (lam i₁ i₂ (atlasCoord φ (ℓ x a ζ) i₁))⁻¹ * kloc x a ζ i₁ := by
    intro x a ζ i₁ i₂ hx hi1_0 hi2_0 hi1 hi2 hq1 hq2 hrtr
    have ⟨hsq1_eq, hsq1_n⟩ := hsq_prop _ hq1
    have ⟨hsq2_eq, hsq2_n⟩ := hsq_prop _ hq2
    have hsq_eq : sq (qloc x a ζ i₂) ^ 2 = (rtr x a ζ i₁ i₂ * sq (qloc x a ζ i₁)) ^ 2 := by
      rw [hsq2_eq, mul_pow, hsq1_eq]; exact hqloc_tr x a ζ i₁ i₂ hx hi1_0 hi2_0 hi1 hi2
    have hprod_n : ‖rtr x a ζ i₁ i₂ * sq (qloc x a ζ i₁) - 1‖ < 3 / 4 := by
      have hid : rtr x a ζ i₁ i₂ * sq (qloc x a ζ i₁) - 1 =
          (rtr x a ζ i₁ i₂ - 1) * (sq (qloc x a ζ i₁) - 1) +
          (rtr x a ζ i₁ i₂ - 1) + (sq (qloc x a ζ i₁) - 1) := by ring
      rw [hid]
      have h1 : ‖(rtr x a ζ i₁ i₂ - 1) * (sq (qloc x a ζ i₁) - 1)‖ < 1 / 16 := by
        rw [norm_mul]
        nlinarith [norm_nonneg (rtr x a ζ i₁ i₂ - 1), norm_nonneg (sq (qloc x a ζ i₁) - 1)]
      have htri1 := norm_add_le
        ((rtr x a ζ i₁ i₂ - 1) * (sq (qloc x a ζ i₁) - 1) + (rtr x a ζ i₁ i₂ - 1))
        (sq (qloc x a ζ i₁) - 1)
      have htri2 := norm_add_le
        ((rtr x a ζ i₁ i₂ - 1) * (sq (qloc x a ζ i₁) - 1)) (rtr x a ζ i₁ i₂ - 1)
      linarith
    have hsq_id := obx2_eq_of_sq_eq_near_one hsq_eq hsq2_n hprod_n
    have hlam0 : lam i₁ i₂ (atlasCoord φ (ℓ 0 a ζ) i₁) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi1_0 hi2_0)
    have hlamx : lam i₁ i₂ (atlasCoord φ (ℓ x a ζ) i₁) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi1 hi2)
    simp only [kloc, hκ_tr a ζ i₁ i₂ hi1_0 hi2_0, hsq_id, rtr]
    field_simp [hlam0, hlamx]
  let kdisk : MPt → Bool → ℂ → ι → ℂ := fun x a ζ j =>
    match a with
    | false =>
      if h : ∃ c ∈ F_f, ζ ∈ Metric.ball c (ηc_f c / 2) then
        let c := Classical.choose h
        (lam (ic_f c) j (atlasCoord φ (ℓ x false ζ) (ic_f c)))⁻¹ * kloc x false ζ (ic_f c)
      else 0
    | true =>
      if h : ∃ c ∈ F_t, ζ ∈ Metric.ball c (ηc_t c / 2) then
        let c := Classical.choose h
        (lam (ic_t c) j (atlasCoord φ (ℓ x true ζ) (ic_t c)))⁻¹ * kloc x true ζ (ic_t c)
      else 0
  have hkdisk_eq_f : ∀ x ∈ B, ∀ ζ j c, c ∈ F_f → ζ ∈ Metric.closedBall c (ηc_f c / 2) →
      (∃ c' ∈ F_f, ζ ∈ Metric.ball c' (ηc_f c' / 2)) → AtlasInChart O (ℓ x false ζ) j →
      kdisk x false ζ j =
        (lam (ic_f c) j (atlasCoord φ (ℓ x false ζ) (ic_f c)))⁻¹ * kloc x false ζ (ic_f c) := by
    intro x hx ζ j c hc hζc hex hj
    simp only [kdisk]; split_ifs
    set c₀ := Classical.choose hex
    have ⟨hc₀, hζc₀⟩ := Classical.choose_spec hex
    have hpc₀ := hprop_f c₀ hc₀ x (hB_f c₀ hc₀ hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_f c₀ hc₀).1.le) hζc₀)
    have hpc := hprop_f c hc x (hB_f c hc hx) ζ (Metric.closedBall_subset_ball (half_lt_self (hpos_f c hc).1) hζc)
    have hmem_pair : (c₀, c) ∈ F_f ×ˢ F_f := Finset.mem_product.mpr ⟨hc₀, hc⟩
    have hrtr := hρ_ff_prop (c₀, c) hmem_pair x (hB_ff (c₀, c) hmem_pair hx) ζ ⟨Metric.ball_subset_closedBall hζc₀, hζc⟩
    have hcomp := hkloc_compat x false ζ (ic_f c₀) (ic_f c) (hB_sub0 hx)
      hpc₀.2.2.1 hpc.2.2.1 hpc₀.2.1 hpc.2.1 hpc₀.2.2.2.1 hpc.2.2.2.1 hrtr
    have hcoc := hLB.2.2 (ic_f c₀) (ic_f c) j (atlasCoord φ (ℓ x false ζ) (ic_f c₀))
      (obx2_atlasCoord_mem_O hA hpc₀.2.1 hpc.2.1)
      (by rw [obx2_atlasCoord_trans hA hpc₀.2.1 hpc.2.1]; exact obx2_atlasCoord_mem_O hA hpc.2.1 hj)
    rw [obx2_atlasCoord_trans hA hpc₀.2.1 hpc.2.1] at hcoc
    have h1 : lam (ic_f c₀) (ic_f c) (atlasCoord φ (ℓ x false ζ) (ic_f c₀)) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc₀.2.1 hpc.2.1)
    have h2 : lam (ic_f c) j (atlasCoord φ (ℓ x false ζ) (ic_f c)) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hj)
    rw [hcomp, ← hcoc]; field_simp [h1, h2]
  have hkdisk_eq_t : ∀ x ∈ B, ∀ ζ j c, c ∈ F_t → ζ ∈ Metric.closedBall c (ηc_t c / 2) →
      (∃ c' ∈ F_t, ζ ∈ Metric.ball c' (ηc_t c' / 2)) → AtlasInChart O (ℓ x true ζ) j →
      kdisk x true ζ j =
        (lam (ic_t c) j (atlasCoord φ (ℓ x true ζ) (ic_t c)))⁻¹ * kloc x true ζ (ic_t c) := by
    intro x hx ζ j c hc hζc hex hj
    simp only [kdisk]; split_ifs
    set c₀ := Classical.choose hex
    have ⟨hc₀, hζc₀⟩ := Classical.choose_spec hex
    have hpc₀ := hprop_t c₀ hc₀ x (hB_t c₀ hc₀ hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_t c₀ hc₀).1.le) hζc₀)
    have hpc := hprop_t c hc x (hB_t c hc hx) ζ (Metric.closedBall_subset_ball (half_lt_self (hpos_t c hc).1) hζc)
    have hmem_pair : (c₀, c) ∈ F_t ×ˢ F_t := Finset.mem_product.mpr ⟨hc₀, hc⟩
    have hrtr := hρ_tt_prop (c₀, c) hmem_pair x (hB_tt (c₀, c) hmem_pair hx) ζ ⟨Metric.ball_subset_closedBall hζc₀, hζc⟩
    have hcomp := hkloc_compat x true ζ (ic_t c₀) (ic_t c) (hB_sub0 hx)
      hpc₀.2.2.1 hpc.2.2.1 hpc₀.2.1 hpc.2.1 hpc₀.2.2.2.1 hpc.2.2.2.1 hrtr
    have hcoc := hLB.2.2 (ic_t c₀) (ic_t c) j (atlasCoord φ (ℓ x true ζ) (ic_t c₀))
      (obx2_atlasCoord_mem_O hA hpc₀.2.1 hpc.2.1)
      (by rw [obx2_atlasCoord_trans hA hpc₀.2.1 hpc.2.1]; exact obx2_atlasCoord_mem_O hA hpc.2.1 hj)
    rw [obx2_atlasCoord_trans hA hpc₀.2.1 hpc.2.1] at hcoc
    have h1 : lam (ic_t c₀) (ic_t c) (atlasCoord φ (ℓ x true ζ) (ic_t c₀)) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc₀.2.1 hpc.2.1)
    have h2 : lam (ic_t c) j (atlasCoord φ (ℓ x true ζ) (ic_t c)) ≠ 0 :=
      obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hj)
    rw [hcomp, ← hcoc]; field_simp [h1, h2]
  have hS_open' : ∀ a j, IsOpen {p : MPt × ℂ | p.1 ∈ B ∧ AtlasInChart O (ℓ p.1 a p.2) j} := fun a j => by
    have heq : {p : MPt × ℂ | p.1 ∈ B ∧ AtlasInChart O (ℓ p.1 a p.2) j} = (B ×ˢ Set.univ) ∩ S_ch a j := by
      ext ⟨x, ζ⟩
      exact ⟨fun h => ⟨⟨h.1, trivial⟩, hB_sub0 h.1, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
    rw [heq]; exact (Metric.isOpen_ball.prod isOpen_univ).inter (hS_open a j)
  refine ⟨r, kdisk, hr_pos, fun a p hp => hℓ_hol a p ⟨hB_sub0 hp.1, hp.2⟩,
    fun x hx => hemb_B₀ x (hB_sub0 hx), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a ζ i j hle hi hj
    cases a
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_f (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_f x hx ζ i c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hi,
        hkdisk_eq_f x hx ζ j c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hj]
      have hpc := hprop_f c hc x (hB_f c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_f c hc).1.le) hζc)
      have hcoc := hLB.2.2 (ic_f c) i j (atlasCoord φ (ℓ x false ζ) (ic_f c))
        (obx2_atlasCoord_mem_O hA hpc.2.1 hi)
        (by rw [obx2_atlasCoord_trans hA hpc.2.1 hi]; exact obx2_atlasCoord_mem_O hA hi hj)
      rw [obx2_atlasCoord_trans hA hpc.2.1 hi] at hcoc
      have h1 := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hi)
      have h2 := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi hj)
      rw [← hcoc]; field_simp [h1, h2]
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_t (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_t x hx ζ i c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hi,
        hkdisk_eq_t x hx ζ j c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hj]
      have hpc := hprop_t c hc x (hB_t c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_t c hc).1.le) hζc)
      have hcoc := hLB.2.2 (ic_t c) i j (atlasCoord φ (ℓ x true ζ) (ic_t c))
        (obx2_atlasCoord_mem_O hA hpc.2.1 hi)
        (by rw [obx2_atlasCoord_trans hA hpc.2.1 hi]; exact obx2_atlasCoord_mem_O hA hi hj)
      rw [obx2_atlasCoord_trans hA hpc.2.1 hi] at hcoc
      have h1 := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hi)
      have h2 := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi hj)
      rw [← hcoc]; field_simp [h1, h2]
  · intro x hx a ζ i hle hi
    cases a
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_f (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_f x hx ζ i c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hi]
      have hpc := hprop_f c hc x (hB_f c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_f c hc).1.le) hζc)
      have hsq_ne : sq (qloc x false ζ (ic_f c)) ≠ 0 := by
        intro h0; have h := (hsq_prop _ hpc.2.2.2.1).2; rw [h0, zero_sub, norm_neg, norm_one] at h; linarith
      exact mul_ne_zero (inv_ne_zero (obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hi)))
        (mul_ne_zero (hκ_ne false ζ (ic_f c) hpc.2.2.1) hsq_ne)
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_t (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_t x hx ζ i c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hi]
      have hpc := hprop_t c hc x (hB_t c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_t c hc).1.le) hζc)
      have hsq_ne : sq (qloc x true ζ (ic_t c)) ≠ 0 := by
        intro h0; have h := (hsq_prop _ hpc.2.2.2.1).2; rw [h0, zero_sub, norm_neg, norm_one] at h; linarith
      exact mul_ne_zero (inv_ne_zero (obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hi)))
        (mul_ne_zero (hκ_ne true ζ (ic_t c) hpc.2.2.1) hsq_ne)
  · intro x hx a ζ i hle hi
    cases a
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_f (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_f x hx ζ i c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hi]
      have hpc := hprop_f c hc x (hB_f c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_f c hc).1.le) hζc)
      have hlam_ne := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hi)
      change _ * fτ x false ζ i = 1
      rw [hfτ_tr x false ζ (ic_f c) i (hB_sub0 hx) hpc.2.1 hi]
      simp only [kloc, mul_pow, (hsq_prop _ hpc.2.2.2.1).1, qloc]
      field_simp [hlam_ne, hκ_ne false ζ (ic_f c) hpc.2.2.1, hpc.2.2.2.2]
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_t (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_t x hx ζ i c hc (Metric.ball_subset_closedBall hζc) ⟨c, hc, hζc⟩ hi]
      have hpc := hprop_t c hc x (hB_t c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_t c hc).1.le) hζc)
      have hlam_ne := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hi)
      change _ * fτ x true ζ i = 1
      rw [hfτ_tr x true ζ (ic_t c) i (hB_sub0 hx) hpc.2.1 hi]
      simp only [kloc, mul_pow, (hsq_prop _ hpc.2.2.2.1).1, qloc]
      field_simp [hlam_ne, hκ_ne true ζ (ic_t c) hpc.2.2.1, hpc.2.2.2.2]
  · intro x hx ζ hge hle j hj
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
    have hinv_le : ‖ζ⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hζ0) (by norm_num : (0 : ℝ) < 2)]; linarith
    obtain ⟨c₁, hc₁, hζc₁⟩ := Set.mem_iUnion₂.mp (hcov_f (mem_closedBall_zero_iff.mpr hle))
    obtain ⟨c₂, hc₂, hζc₂⟩ := Set.mem_iUnion₂.mp (hcov_t (mem_closedBall_zero_iff.mpr hinv_le))
    have hsame_x := (hemb_B₀ x (hB_sub0 hx)).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
    have ⟨hj', _⟩ := obx2_atlasSame_inChart hA hsame_x hj
    rw [hkdisk_eq_f x hx ζ j c₁ hc₁ (Metric.ball_subset_closedBall hζc₁) ⟨c₁, hc₁, hζc₁⟩ hj,
      hkdisk_eq_t x hx ζ⁻¹ j c₂ hc₂ (Metric.ball_subset_closedBall hζc₂) ⟨c₂, hc₂, hζc₂⟩ hj']
    have hp1 := hprop_f c₁ hc₁ x (hB_f c₁ hc₁ hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_f c₁ hc₁).1.le) hζc₁)
    have hp2 := hprop_t c₂ hc₂ x (hB_t c₂ hc₂ hx) ζ⁻¹ (Metric.ball_subset_ball (half_le_self (hpos_t c₂ hc₂).1.le) hζc₂)
    have hsame_0 := (hemb_B₀ 0 h0B₀).1 true ζ⁻¹ false ζ
      (Or.inr ⟨by decide, inv_ne_zero hζ0, (inv_inv ζ).symm⟩)
    have ⟨hi2_0, _⟩ := obx2_atlasSame_inChart hA hsame_0 hp2.2.2.1
    have ⟨hi2_x, hcoord2⟩ := obx2_atlasSame_inChart hA (obx2_atlasSame_symm hA hsame_x) hp2.2.1
    have hmem_ft : (c₁, c₂) ∈ F_f ×ˢ F_t := Finset.mem_product.mpr ⟨hc₁, hc₂⟩
    have hrtr := hρ_ft_prop (c₁, c₂) hmem_ft x (hB_ft (c₁, c₂) hmem_ft hx) ζ
      ⟨Metric.ball_subset_closedBall hζc₁, hge, hle, Metric.ball_subset_closedBall hζc₂⟩
    have hq2_eq := hqloc_p1 x ζ (ic_t c₂) (hB_sub0 hx) hζ0 hi2_0 hi2_x
    have hcomp := hkloc_compat x false ζ (ic_f c₁) (ic_t c₂) (hB_sub0 hx)
      hp1.2.2.1 hi2_0 hp1.2.1 hi2_x hp1.2.2.2.1 (by rw [hq2_eq]; exact hp2.2.2.2.1) hrtr
    have hkloc_p1_i2 : kloc x false ζ (ic_t c₂) = ζ * kloc x true ζ⁻¹ (ic_t c₂) := by
      simp only [kloc, hq2_eq, hκ_p1 ζ (ic_t c₂) hζ0 hi2_0 hp2.2.2.1]; ring
    have hcoc := hLB.2.2 (ic_f c₁) (ic_t c₂) j (atlasCoord φ (ℓ x false ζ) (ic_f c₁))
      (obx2_atlasCoord_mem_O hA hp1.2.1 hi2_x)
      (by rw [obx2_atlasCoord_trans hA hp1.2.1 hi2_x]; exact obx2_atlasCoord_mem_O hA hi2_x hj)
    rw [obx2_atlasCoord_trans hA hp1.2.1 hi2_x] at hcoc
    have h1 := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hp1.2.1 hi2_x)
    have h2 := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hi2_x hj)
    rw [← hcoord2, ← hcoc]
    have hkloc1 : kloc x false ζ (ic_f c₁) =
        lam (ic_f c₁) (ic_t c₂) (atlasCoord φ (ℓ x false ζ) (ic_f c₁)) *
          (ζ * kloc x true ζ⁻¹ (ic_t c₂)) := by
      rw [← hkloc_p1_i2, hcomp]; field_simp [h1]
    rw [hkloc1]; field_simp [h1, h2]
  · intro a ζ i hle hi
    have h0B : (0 : MPt) ∈ B := Metric.mem_ball_self hr_pos
    cases a
    · obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp (hcov_f (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_f 0 h0B ζ i c hc (Metric.ball_subset_closedBall hwc) ⟨c, hc, hwc⟩ hi]
      have hpc := hprop_f c hc 0 (Metric.mem_ball_self (hpos_f c hc).2) ζ
        (Metric.ball_subset_ball (half_le_self (hpos_f c hc).1.le) hwc)
      simp only [kloc, hqloc_0 false ζ (ic_f c) hpc.2.2.1, hsq1, mul_one]
      exact (hκ_tr false ζ (ic_f c) i hpc.2.2.1 hi).symm
    · obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp (hcov_t (mem_closedBall_zero_iff.mpr (by linarith)))
      rw [hkdisk_eq_t 0 h0B ζ i c hc (Metric.ball_subset_closedBall hwc) ⟨c, hc, hwc⟩ hi]
      have hpc := hprop_t c hc 0 (Metric.mem_ball_self (hpos_t c hc).2) ζ
        (Metric.ball_subset_ball (half_le_self (hpos_t c hc).1.le) hwc)
      simp only [kloc, hqloc_0 true ζ (ic_t c) hpc.2.2.1, hsq1, mul_one]
      exact (hκ_tr true ζ (ic_t c) i hpc.2.2.1 hi).symm
  · intro a j ⟨x, ζ⟩ hx hj hlt2
    cases a
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_f (mem_closedBall_zero_iff.mpr hlt2.le))
      have hpc := hprop_f c hc x (hB_f c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_f c hc).1.le) hζc)
      have hlam_an : AnalyticAt ℂ (fun q : MPt × ℂ =>
          lam (ic_f c) j (atlasCoord φ (ℓ q.1 false q.2) (ic_f c))) (x, ζ) :=
        (hOsg (Fin 3 → ℂ) (O (ic_f c) j) (lam (ic_f c) j) (hA.2.1 _ _).1 (hLB.1 _ _) _
          (obx2_atlasCoord_mem_O hA hpc.2.1 hj)).comp
          (g := lam (ic_f c) j) (f := fun q : MPt × ℂ => atlasCoord φ (ℓ q.1 false q.2) (ic_f c))
          (hF_an false (ic_f c) (x, ζ) ⟨hB_sub0 hx, hpc.2.1⟩)
      have hlam_ne := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hj)
      have hkloc_an : AnalyticAt ℂ (fun q : MPt × ℂ => kloc q.1 false q.2 (ic_f c)) (x, ζ) :=
        ((hκ_an false (ic_f c) ζ hpc.2.2.1).comp (g := fun w => κ false w (ic_f c))
          (f := Prod.snd) analyticAt_snd).fun_mul
          ((hsq_an _ hpc.2.2.2.1).comp (g := sq)
            (f := fun q : MPt × ℂ => qloc q.1 false q.2 (ic_f c))
            (hqloc_an false (ic_f c) (x, ζ) ⟨⟨hB_sub0 hx, hpc.2.1⟩, hpc.2.2.1, hpc.2.2.2.2⟩))
      refine ((hlam_an.fun_inv hlam_ne).fun_mul hkloc_an).congr ?_
      filter_upwards [(hS_open' false j).mem_nhds (x := (x, ζ)) ⟨hx, hj⟩,
        continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hζc)] with q hq hqc
      exact (hkdisk_eq_f q.1 hq.1 q.2 j c hc (Metric.ball_subset_closedBall hqc) ⟨c, hc, hqc⟩ hq.2).symm
    · obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hcov_t (mem_closedBall_zero_iff.mpr hlt2.le))
      have hpc := hprop_t c hc x (hB_t c hc hx) ζ (Metric.ball_subset_ball (half_le_self (hpos_t c hc).1.le) hζc)
      have hlam_an : AnalyticAt ℂ (fun q : MPt × ℂ =>
          lam (ic_t c) j (atlasCoord φ (ℓ q.1 true q.2) (ic_t c))) (x, ζ) :=
        (hOsg (Fin 3 → ℂ) (O (ic_t c) j) (lam (ic_t c) j) (hA.2.1 _ _).1 (hLB.1 _ _) _
          (obx2_atlasCoord_mem_O hA hpc.2.1 hj)).comp
          (g := lam (ic_t c) j) (f := fun q : MPt × ℂ => atlasCoord φ (ℓ q.1 true q.2) (ic_t c))
          (hF_an true (ic_t c) (x, ζ) ⟨hB_sub0 hx, hpc.2.1⟩)
      have hlam_ne := obx2_lam_ne_zero hA hLB (obx2_atlasCoord_mem_O hA hpc.2.1 hj)
      have hkloc_an : AnalyticAt ℂ (fun q : MPt × ℂ => kloc q.1 true q.2 (ic_t c)) (x, ζ) :=
        ((hκ_an true (ic_t c) ζ hpc.2.2.1).comp (g := fun w => κ true w (ic_t c))
          (f := Prod.snd) analyticAt_snd).fun_mul
          ((hsq_an _ hpc.2.2.2.1).comp (g := sq)
            (f := fun q : MPt × ℂ => qloc q.1 true q.2 (ic_t c))
            (hqloc_an true (ic_t c) (x, ζ) ⟨⟨hB_sub0 hx, hpc.2.1⟩, hpc.2.2.1, hpc.2.2.2.2⟩))
      refine ((hlam_an.fun_inv hlam_ne).fun_mul hkloc_an).congr ?_
      filter_upwards [(hS_open' true j).mem_nhds (x := (x, ζ)) ⟨hx, hj⟩,
        continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hζc)] with q hq hqc
      exact (hkdisk_eq_t q.1 hq.1 q.2 j c hc (Metric.ball_subset_closedBall hqc) ⟨c, hc, hqc⟩ hq.2).symm

/-- Proof of `T_7_1_holomorphic_central_calibration` (Block OBX-2). -/
theorem S_7_1_holomorphic_central_calibration_v1
    (hOsg : T_holo_osgood) (hRoot : T_7_1_holo_root_near_one) :
    T_7_1_holomorphic_central_calibration := by
  intro ι U O φ ℓ lam aK τ β κ hUnl
  rcases hUnl.1 with ⟨hA, _hLB, _hℓ₀, _hemb, _hnorm0, _haK_diff, _haK_tr,
    _hτ_diff, _hτ_tr, _hβ_diff, _hβ_coc, _hκ_diff, _hκ_tr, hκ_p1, _hκ_ne, _hκ_cal⟩
  obtain ⟨r, kdisk, hr_pos, hℓ_hol, hemb_B, hdisk_tr, hdisk_ne, hdisk_cal,
    hkdisk_annulus, hdisk0, hkdisk_an_at⟩ := obx2_build_kdisk hOsg hRoot hUnl
  let B : Set MPt := Metric.ball (0 : MPt) r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have h0B : (0 : MPt) ∈ B := Metric.mem_ball_self hr_pos
  let S : Bool → ι → Set (MPt × ℂ) :=
    fun a j => {p : MPt × ℂ | p.1 ∈ B ∧ AtlasInChart O (ℓ p.1 a p.2) j}
  have hS_open : ∀ a j, IsOpen (S a j) := fun a j =>
    (obx2_isOpen_and_diffOn hA hB_open hℓ_hol a j).1
  let k : MPt → Bool → ℂ → ι → ℂ := fun x a ζ j =>
    if ‖ζ‖ ≤ 1 then kdisk x a ζ j else ζ * kdisk x (!a) ζ⁻¹ j
  have hk_eq_kdisk : ∀ x ∈ B, ∀ a ζ j, ‖ζ‖ ≤ 2 → AtlasInChart O (ℓ x a ζ) j →
      k x a ζ j = kdisk x a ζ j := by
    intro x hx a ζ j hle hj
    simp only [k]; split_ifs with h1
    · rfl
    · have hgt : 1 < ‖ζ‖ := not_le.mp h1
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      cases a
      · exact (hkdisk_annulus x hx ζ (by linarith) hle j hj).symm
      · have hinv_ge : (1 / 2 : ℝ) ≤ ‖ζ⁻¹‖ := by
          rw [norm_inv, le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (norm_pos_iff.mpr hζ0)]; linarith
        have hinv_le : ‖ζ⁻¹‖ ≤ 2 := by
          rw [norm_inv]; exact (inv_le_one_of_one_le₀ hgt.le).trans (by norm_num)
        have ⟨hj', _⟩ := obx2_atlasSame_inChart hA
          ((hemb_B x hx).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hj
        have hann := hkdisk_annulus x hx ζ⁻¹ hinv_ge hinv_le j hj'
        rw [inv_inv] at hann; simp only [Bool.not_true]; rw [hann]; field_simp [hζ0]
  have hk_eq_inv : ∀ x ∈ B, ∀ a ζ j, (1 / 2 : ℝ) ≤ ‖ζ‖ → AtlasInChart O (ℓ x a ζ) j →
      k x a ζ j = ζ * kdisk x (!a) ζ⁻¹ j := by
    intro x hx a ζ j hge hj
    simp only [k]; split_ifs with h1
    · have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
      cases a
      · exact hkdisk_annulus x hx ζ hge (by linarith) j hj
      · have hinv_ge : (1 / 2 : ℝ) ≤ ‖ζ⁻¹‖ := by
          rw [norm_inv]; have := (one_le_inv₀ (norm_pos_iff.mpr hζ0)).mpr h1; linarith
        have hinv_le : ‖ζ⁻¹‖ ≤ 2 := by
          rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hζ0) (by norm_num : (0 : ℝ) < 2)]; linarith
        have ⟨hj', _⟩ := obx2_atlasSame_inChart hA
          ((hemb_B x hx).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hj
        have hann := hkdisk_annulus x hx ζ⁻¹ hinv_ge hinv_le j hj'
        rw [inv_inv] at hann; simp only [Bool.not_true]; rw [hann]; field_simp [hζ0]
    · rfl
  have hk_an : ∀ a j, AnalyticOnNhd ℂ (fun p : MPt × ℂ => k p.1 a p.2 j) (S a j) := by
    intro a j ⟨x, ζ⟩ hp
    by_cases hlt2 : ‖ζ‖ < 2
    · refine (hkdisk_an_at a j (x, ζ) hp.1 hp.2 hlt2).congr ?_
      filter_upwards [(hS_open a j).mem_nhds hp,
        (continuous_norm.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds hlt2)]
        with q hq hq2
      exact (hk_eq_kdisk q.1 hq.1 a q.2 j hq2.le hq.2).symm
    · have hgt : (1 / 2 : ℝ) < ‖ζ‖ := by linarith [not_lt.mp hlt2]
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hinv_lt2 : ‖ζ⁻¹‖ < 2 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hζ0) (by norm_num : (0 : ℝ) < 2)]; linarith
      have hsame : AtlasSame O φ (ℓ x a ζ) (ℓ x (!a) ζ⁻¹) := by
        cases a
        · exact (hemb_B x hp.1).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
        · exact (hemb_B x hp.1).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
      have ⟨hj', _⟩ := obx2_atlasSame_inChart hA hsame hp.2
      have hinv_an : AnalyticAt ℂ (fun q : MPt × ℂ => (q.1, q.2⁻¹)) (x, ζ) :=
        analyticAt_fst.prod ((analyticAt_snd (p := (x, ζ))).inv hζ0)
      have hcomp := analyticAt_snd.fun_mul
        ((hkdisk_an_at (!a) j (x, ζ⁻¹) hp.1 hj' hinv_lt2).comp
          (g := fun q : MPt × ℂ => kdisk q.1 (!a) q.2 j)
          (f := fun q : MPt × ℂ => (q.1, q.2⁻¹)) hinv_an)
      refine hcomp.congr ?_
      filter_upwards [(hS_open a j).mem_nhds hp,
        (continuous_norm.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hgt)]
        with q hq hqgt
      exact (hk_eq_inv q.1 hq.1 a q.2 j hqgt.le hq.2).symm
  refine ⟨r, k, hr_pos, hℓ_hol, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hemb_B x hx, ?_, ?_, ?_, ?_, ?_⟩
    · intro a i ζ hζ
      exact ((hk_an a i (x, ζ) ⟨hx, hζ⟩).differentiableAt.comp ζ
        ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
    · intro a ζ i j hi hj
      simp only [k]; split_ifs with h1
      · exact hdisk_tr x hx a ζ i j h1 hi hj
      · have hgt : 1 < ‖ζ‖ := not_le.mp h1
        have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
        have hsame : AtlasSame O φ (ℓ x a ζ) (ℓ x (!a) ζ⁻¹) := by
          cases a
          · exact (hemb_B x hx).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
          · exact (hemb_B x hx).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
        have ⟨hi', hcoordi⟩ := obx2_atlasSame_inChart hA hsame hi
        have ⟨hj', _⟩ := obx2_atlasSame_inChart hA hsame hj
        rw [hdisk_tr x hx (!a) ζ⁻¹ i j hinv_le hi' hj', hcoordi]; ring
    · intro ζ i hζ hi _hi'
      by_cases h1 : ‖ζ‖ ≤ 1
      · by_cases heq1 : ‖ζ‖ = 1
        · have hinv1 : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv, heq1, inv_one]
          simp only [k, h1, hinv1, ite_true]
          exact hkdisk_annulus x hx ζ (by linarith) (by linarith) i hi
        · have hinv_gt1 : ¬ ‖ζ⁻¹‖ ≤ 1 := by
            rw [norm_inv, not_le]
            exact (one_lt_inv₀ (norm_pos_iff.mpr hζ)).mpr (lt_of_le_of_ne h1 heq1)
          simp only [k, h1, hinv_gt1, ite_true, ite_false, Bool.not_true, inv_inv]; field_simp [hζ]
      · have hinv_le1 : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h1).le
        simp only [k, h1, hinv_le1, ite_false, ite_true, Bool.not_false]
    · intro a ζ i hi
      simp only [k]; split_ifs with h1
      · exact hdisk_ne x hx a ζ i h1 hi
      · have hgt : 1 < ‖ζ‖ := not_le.mp h1
        have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
        have hsame : AtlasSame O φ (ℓ x a ζ) (ℓ x (!a) ζ⁻¹) := by
          cases a
          · exact (hemb_B x hx).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
          · exact (hemb_B x hx).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
        exact mul_ne_zero hζ0 (hdisk_ne x hx (!a) ζ⁻¹ i hinv_le (obx2_atlasSame_inChart hA hsame hi).1)
    · intro a ζ i hi
      have hkf : k x a ζ i ^ 2 * ((if a then (1 : ℂ) else -1) *
          τ i (atlasCoord φ (ℓ x a ζ) i) (curveVel φ (ℓ x) a ζ i)) = 1 := by
        by_cases h1 : ‖ζ‖ ≤ 1
        · simp only [k, h1, ite_true]; exact hdisk_cal x hx a ζ i h1 hi
        · have hgt : 1 < ‖ζ‖ := not_le.mp h1
          have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
          have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
          simp only [k, h1, ite_false]
          cases a
          · have ⟨hi', hcoord⟩ := obx2_atlasSame_inChart hA
              ((hemb_B x hx).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hi
            have hv := obx2_curveVel_p1 hA hB_open hℓ_hol hx (hemb_B x hx) hζ0 hi
            have hf_rel : ((if false then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x false ζ) i) (curveVel φ (ℓ x) false ζ i)) =
                (ζ ^ 2)⁻¹ * ((if true then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x true ζ⁻¹) i) (curveVel φ (ℓ x) true ζ⁻¹ i)) := by
              simp only [Bool.false_eq_true, ite_false, ite_true, hv, ← hcoord,
                map_smul, smul_eq_mul]; ring
            rw [hf_rel, mul_pow]
            have hcal' := hdisk_cal x hx true ζ⁻¹ i hinv_le hi'
            have hsimp : (ζ ^ 2 * kdisk x true ζ⁻¹ i ^ 2) *
                ((ζ ^ 2)⁻¹ * ((if true then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x true ζ⁻¹) i) (curveVel φ (ℓ x) true ζ⁻¹ i))) =
                kdisk x true ζ⁻¹ i ^ 2 * ((if true then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x true ζ⁻¹) i) (curveVel φ (ℓ x) true ζ⁻¹ i)) := by
              field_simp [hζ0]
            simpa only [Bool.not_false] using hsimp.trans hcal'
          · have ⟨hi', hcoord⟩ := obx2_atlasSame_inChart hA
              ((hemb_B x hx).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hi
            have hv := obx2_curveVel_p1 hA hB_open hℓ_hol hx (hemb_B x hx) (inv_ne_zero hζ0) hi'
            rw [inv_inv] at hv
            have hf_rel : ((if true then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x true ζ) i) (curveVel φ (ℓ x) true ζ i)) =
                (ζ ^ 2)⁻¹ * ((if false then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x false ζ⁻¹) i) (curveVel φ (ℓ x) false ζ⁻¹ i)) := by
              simp only [Bool.false_eq_true, ite_false, ite_true, hv, ← hcoord,
                map_smul, smul_eq_mul]; field_simp [hζ0]
            rw [hf_rel, mul_pow]
            have hcal' := hdisk_cal x hx false ζ⁻¹ i hinv_le hi'
            have hsimp : (ζ ^ 2 * kdisk x false ζ⁻¹ i ^ 2) *
                ((ζ ^ 2)⁻¹ * ((if false then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x false ζ⁻¹) i) (curveVel φ (ℓ x) false ζ⁻¹ i))) =
                kdisk x false ζ⁻¹ i ^ 2 * ((if false then (1 : ℂ) else -1) *
                  τ i (atlasCoord φ (ℓ x false ζ⁻¹) i) (curveVel φ (ℓ x) false ζ⁻¹ i)) := by
              field_simp [hζ0]
            simpa only [Bool.not_true] using hsimp.trans hcal'
      cases a
      · simp only [Bool.false_eq_true, ite_false] at hkf ⊢; linear_combination -hkf
      · simp only [ite_true] at hkf ⊢; linear_combination hkf
  · intro a ζ i hi
    simp only [k]; split_ifs with h1
    · exact hdisk0 a ζ i h1 hi
    · have hgt : 1 < ‖ζ‖ := not_le.mp h1
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
      cases a
      · have ⟨hi', _⟩ := obx2_atlasSame_inChart hA
          ((hemb_B 0 h0B).1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hi
        simp only [Bool.not_false, hdisk0 true ζ⁻¹ i hinv_le hi']
        exact (hκ_p1 ζ i hζ0 hi hi').symm
      · have ⟨hi', _⟩ := obx2_atlasSame_inChart hA
          ((hemb_B 0 h0B).1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hi
        simp only [Bool.not_true, hdisk0 false ζ⁻¹ i hinv_le hi']
        have hp := hκ_p1 ζ⁻¹ i (inv_ne_zero hζ0) hi' (by simpa only [inv_inv] using hi)
        rw [inv_inv] at hp; rw [hp]; field_simp [hζ0]
  · intro a i p hp
    exact (hk_an a i p hp).differentiableAt.differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
