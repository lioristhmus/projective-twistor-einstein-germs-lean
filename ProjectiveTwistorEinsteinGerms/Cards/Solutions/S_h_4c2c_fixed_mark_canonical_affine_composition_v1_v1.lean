module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-! The chartwise proof is the §5.7 composition proof with the exterior
branches of the H.4 formula. The inverse in §5.7 supplies the target-sky
representatives used for the common target domains. -/

private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private lemma ar_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma ar_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hs := ar_atlasSame_symm hAt hpq
  have hcoc := hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hs.1 (by rw [hs.2]; exact hi)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hcoc.2, hs.2]⟩

private lemma ar_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := ar_atlasCoord_overlap hAt hk.1.self_of_nhds hi
  have hevO : ∀ᶠ x in 𝓝 x₀, atlasCoord φ (g x) k ∈ O k i :=
    hk.2.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hk.1, hevO] with x h1 h2
    exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).1
  · have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) := by
      filter_upwards [hk.1, hevO] with x h1 h2
      exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).2.symm
    have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ := by
      simpa only [Function.comp_def] using
        (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
    exact hComp.congr_of_eventuallyEq hEq

private lemma ar_atlasMap_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {i : ι}
    (hEx : ∃ k, IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  obtain ⟨k, hk⟩ := hEx
  exact ar_atlasHolAt_inChart hAt hk hi

private lemma ar_p1_unit_disk (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (w : ℂ), P1Same a z a' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using h⟩
  · push Not at h
    have hnz : z ≠ 0 := by intro hz; rw [hz, norm_zero] at h; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hnz, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt h)

private lemma ar_sky_in_nbhd
    {ι : Type} {U O φ α c Q}
    (hSky : IsSkyIncidence (ι := ι) U O φ α c Q)
    {W : ι → Set (Fin 5 → ℂ)}
    (hW : IsAtlasNbhd U O φ W {p | ∃ a b z, p = Q 0 a b z}) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), AtlasIn O φ W (Q x a b z) := by
  classical
  have hAt := hSky.1
  obtain ⟨W_h, hWh, hHol⟩ := hSky.2.2.1
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hAB : ∀ a b : Bool, ∀ᶠ x in 𝓝 (0 : MPt), ∀ z ∈ K, AtlasIn O φ W (Q x a b z) := by
    intro a b
    have hPt : ∀ z₀ ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)),
        Wx ∈ 𝓝 (0 : MPt) ∧ IsOpen Uz ∧ z₀ ∈ Uz ∧
        ∀ x ∈ Wx, ∀ z ∈ Uz, AtlasIn O φ W (Q x a b z) := by
      intro z₀ _
      obtain ⟨⟨i, y₀⟩, hpS, hy₀W⟩ := hW.2 (Q 0 a b z₀) ⟨a, b, z₀, rfl⟩
      obtain ⟨k, hk⟩ := hHol a b (0, z₀) ⟨mem_of_mem_nhds hWh, Set.mem_univ _⟩
      have hAtI := ar_atlasHolAt_inChart hAt hk hpS.1
      have hpSEq : atlasCoord φ (Q 0 a b z₀) i = y₀ := hpS.2
      have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z₀),
          AtlasInChart O (Q p.1 a b p.2) i ∧ atlasCoord φ (Q p.1 a b p.2) i ∈ W i := by
        filter_upwards [hAtI.1, hAtI.2.continuousAt.tendsto.eventually
          (by change W i ∈ 𝓝 (atlasCoord φ (Q 0 a b z₀) i); rw [hpSEq]; exact (hW.1 i).1.mem_nhds hy₀W)] with p h1 h2; exact ⟨h1, h2⟩
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
      obtain ⟨Px, hPx, Pz, hPz, hProd⟩ := hJoint
      obtain ⟨Uz, hUzSub, hUzOpen, hz₀Uz⟩ := _root_.mem_nhds_iff.mp hPz
      exact ⟨{x | Px x}, Uz, hPx, hUzOpen, hz₀Uz, fun x hx z hz =>
        let h := hProd hx (hUzSub hz)
        ⟨(i, atlasCoord φ (Q x a b z) i), ⟨h.1, rfl⟩, h.2⟩⟩
    let WxF : (ℂ × ℂ) → Set MPt := fun z₀ => if h : z₀ ∈ K then Classical.choose (hPt z₀ h) else Set.univ
    let UzF : (ℂ × ℂ) → Set (ℂ × ℂ) := fun z₀ =>
      if h : z₀ ∈ K then Classical.choose (Classical.choose_spec (hPt z₀ h)) else ∅
    have hOpenU : ∀ z₀, IsOpen (UzF z₀) := by
      intro z₀; by_cases h : z₀ ∈ K
      · simp only [UzF, dite_eq_left h]; exact (Classical.choose_spec (Classical.choose_spec (hPt z₀ h))).2.1
      · simp only [UzF, dite_eq_right h]; exact isOpen_empty
    have hCov : K ⊆ ⋃ z₀, UzF z₀ := fun z₀ hz₀ => Set.mem_iUnion.mpr ⟨z₀, by
      simp only [UzF, dite_eq_left hz₀]; exact (Classical.choose_spec (Classical.choose_spec (hPt z₀ hz₀))).2.2.1⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover UzF hOpenU hCov
    let s' := s.filter (· ∈ K)
    have hWxAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ z₀ ∈ s', x ∈ WxF z₀ := by
      rw [Filter.eventually_all_finset]; intro z₀ hz₀
      have hzK : z₀ ∈ K := (Finset.mem_filter.mp hz₀).2
      simp only [WxF, dite_eq_left hzK]; exact (Classical.choose_spec (Classical.choose_spec (hPt z₀ hzK))).1
    filter_upwards [hWxAll] with x hx z hzK
    obtain ⟨z₀, hz₀s, hzUz⟩ := Set.mem_iUnion₂.mp (hs hzK)
    by_cases hz₀K : z₀ ∈ K
    · have hmem : z₀ ∈ s' := Finset.mem_filter.mpr ⟨hz₀s, hz₀K⟩
      have hsp := Classical.choose_spec (Classical.choose_spec (hPt z₀ hz₀K))
      have hx' := hx z₀ hmem; simp only [WxF, dite_eq_left hz₀K] at hx'
      simp only [UzF, dite_eq_left hz₀K] at hzUz
      exact hsp.2.2.2 x hx' z hzUz
    · simp only [UzF, dite_eq_right hz₀K] at hzUz; exact False.elim hzUz
  have h4 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool), ∀ z ∈ K, AtlasIn O φ W (Q x a b z) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hAB a b
  filter_upwards [hSky.2.2.2, h4] with x hSkyx hKcov a b z
  obtain ⟨a₁, w₁, hp1, hw1⟩ := ar_p1_unit_disk a z.1
  obtain ⟨b₁, w₂, hp2, hw2⟩ := ar_p1_unit_disk b z.2
  obtain ⟨p, hpS, hpW⟩ := hKcov a₁ b₁ (w₁, w₂) ⟨hw1, hw2⟩
  have hSame := hSkyx.1 a b z a₁ b₁ (w₁, w₂) ⟨hp1, hp2⟩
  exact ⟨p, ar_atlasSame_trans hAt hSame hpS, hpW⟩

theorem S_h_4c2c_fixed_mark_canonical_affine_composition_v1_v1
    (hRecognition : T_5_7_affine_recognition_v1) :
    T_h_4c2c_fixed_mark_canonical_affine_composition_v1 := by
  intro Lam ι κ μ C₁ C₂ C₃ h₁₂ h₂₃ hObj₁ hObj₂ hObj₃ hc₁₂ hc₂₃
  classical
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1; have hA₃ := hObj₃.1.1
  have hLB₁ := hObj₁.1.2.1.1; have hLB₂ := hObj₂.1.2.1.1; have hLB₃ := hObj₃.1.2.1.1
  have hTor₁ := hObj₁.2.2.2.1; have hTor₂ := hObj₂.2.2.2.1; have hTor₃ := hObj₃.2.2.2.1
  obtain ⟨h₃₂, hc₃₂, _, _, _, hV₃₂, _, hF₃₂, _, _⟩ :=
    hRecognition.2.1.2.2 Lam κ μ C₂ C₃ hObj₂ hObj₃ h₂₃ hc₂₃
  obtain ⟨_, hB₃₂0, _, _, _, _, _, _, _, _, _, _, hSky₃₂⟩ := hc₃₂
  obtain ⟨r₃₂, s₃₂, hAtMark₃₂⟩ := hSky₃₂.self_of_nhds
  rw [hB₃₂0, hV₃₂, hF₃₂] at hAtMark₃₂
  obtain ⟨hB₁₂An, hB₁₂0, hB₁₂D, hV₁₂, hW₁₂, hf₁₂, hbk₁₂, hfw₁₂, hbw₁₂, hDiff₁₂, hCon₁₂, hCoc₁₂, hSky₁₂⟩ := hc₁₂
  obtain ⟨hB₂₃An, hB₂₃0, hB₂₃D, hV₂₃, hW₂₃, hf₂₃, hbk₂₃, hfw₂₃, hbw₂₃, hDiff₂₃, hCon₂₃, hCoc₂₃, hSky₂₃⟩ := hc₂₃
  let Vsrc : ι → Set (Fin 5 → ℂ) := fun i =>
    {y | y ∈ h₁₂.Vsrc i ∧ ∃ j : κ, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j}
  let Vtgt : μ → Set (Fin 5 → ℂ) := fun k =>
    {z | z ∈ h₂₃.Vtgt k ∧ ∃ j : κ, AtlasInChart C₂.O (h₂₃.fInv (k, z)) j ∧ atlasCoord C₂.phi (h₂₃.fInv (k, z)) j ∈ h₁₂.Vtgt j}
  let f₁₃ : ι × (Fin 5 → ℂ) → μ × (Fin 5 → ℂ) := fun p =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₁₂.f p) j ∧ atlasCoord C₂.phi (h₁₂.f p) j ∈ h₂₃.Vsrc j
    then h₂₃.f (Classical.choose h, atlasCoord C₂.phi (h₁₂.f p) (Classical.choose h))
    else h₂₃.f (h₁₂.f p)
  let bk₁₃ : μ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) := fun q =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₂₃.fInv q) j ∧ atlasCoord C₂.phi (h₂₃.fInv q) j ∈ h₁₂.Vtgt j
    then h₁₂.fInv (Classical.choose h, atlasCoord C₂.phi (h₂₃.fInv q) (Classical.choose h))
    else h₁₂.fInv (h₂₃.fInv q)
  let unit₁₃ : ι → μ → (Fin 5 → ℂ) → ℂ := fun i k y =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j
    then let j := Classical.choose h; let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
      h₂₃.unit j k w * h₁₂.unit i j y
    else 1
  let shift₁₃ : ι → μ → (Fin 5 → ℂ) → ℂ := fun i k y =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j
    then let j := Classical.choose h; let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
      (h₂₃.unit j k w)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k w
    else 0
  have hVsrcOpen : ∀ i, IsOpen (Vsrc i) := by
    intro i; rw [isOpen_iff_mem_nhds]; intro y ⟨hy1, j, hjIn, hjV⟩
    have hAt := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
    filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt.1,
      hAt.2.continuousAt.tendsto.eventually ((hV₂₃.1 j).1.mem_nhds hjV)] with u h1 h2 h3
    exact ⟨h1, j, h2, h3⟩
  have hVtgtOpen : ∀ k, IsOpen (Vtgt k) := by
    intro k; rw [isOpen_iff_mem_nhds]; intro z ⟨hz1, j, hjIn, hjW⟩
    have hAt := ar_atlasMap_inChart hA₂ (hbk₂₃.2 (k, z) hz1) hjIn
    filter_upwards [(hW₂₃.1 k).1.mem_nhds hz1, hAt.1,
      hAt.2.continuousAt.tendsto.eventually ((hW₁₂.1 j).1.mem_nhds hjW)] with u h1 h2 h3
    exact ⟨h1, j, h2, h3⟩
  have hVsrcNbhd : IsAtlasNbhd C₁.U C₁.O C₁.phi Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} := by
    refine ⟨fun i => ⟨hVsrcOpen i, fun y hy => (hV₁₂.1 i).2 hy.1⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    obtain ⟨r₁, r₂, hr⟩ := hSky₁₂.self_of_nhds
    rw [hB₁₂0] at hr
    obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hr a b z).1
    obtain ⟨⟨j, w⟩, hqS, hwV⟩ := hV₂₃.2 _ ⟨_, _, _, rfl⟩
    have hS := ar_atlasSame_trans hA₂ hfp₀ hqS
    have hSEq : atlasCoord C₂.phi (h₁₂.f (p₀.1, p₀.2)) j = w := hS.2
    exact ⟨p₀, hp₀S, hp₀V, j, hS.1, by rw [hSEq]; exact hwV⟩
  have hVtgtNbhd : IsAtlasNbhd C₃.U C₃.O C₃.phi Vtgt {q | ∃ a b z, q = C₃.Q 0 a b z} := by
    refine ⟨fun k => ⟨hVtgtOpen k, fun z hz => (hW₂₃.1 k).2 hz.1⟩, ?_⟩
    rintro q ⟨a', b', z', rfl⟩
    let a := (r₃₂ a' z'.1).1
    let b := (s₃₂ b' z'.2).1
    let z := ((r₃₂ a' z'.1).2, (s₃₂ b' z'.2).2)
    obtain ⟨q₀, hq₀S, hq₀W, hbkq₀⟩ := (hAtMark₃₂ a' b' z').1
    obtain ⟨⟨j, w⟩, hpS, hwW⟩ := hW₁₂.2 (C₂.Q 0 a b z) ⟨a, b, z, rfl⟩
    have hS := ar_atlasSame_trans hA₂ hbkq₀ hpS
    have hSEq : atlasCoord C₂.phi (h₂₃.fInv (q₀.1, q₀.2)) j = w := hS.2
    exact ⟨q₀, hq₀S, hq₀W, j, hS.1, by rw [hSEq]; exact hwW⟩
  -- Independence of intermediate chart `j`
  have hf₁₃_indep : ∀ i y j, y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j →
      atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j →
      AtlasSame C₃.O C₃.phi (f₁₃ (i, y)) (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j)) := by
    intro i y j _ hjIn hjV
    have hEx : ∃ j', AtlasInChart C₂.O (h₁₂.f (i, y)) j' ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j' ∈ h₂₃.Vsrc j' := ⟨j, hjIn, hjV⟩
    have hsp := Classical.choose_spec hEx
    simp only [f₁₃, dite_eq_left hEx]
    exact hf₂₃.1 _ _ hsp.2 hjV (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hsp.1, rfl⟩) ⟨hjIn, rfl⟩)
  have hbk₁₃_indep : ∀ k z j, z ∈ h₂₃.Vtgt k → AtlasInChart C₂.O (h₂₃.fInv (k, z)) j →
      atlasCoord C₂.phi (h₂₃.fInv (k, z)) j ∈ h₁₂.Vtgt j →
      AtlasSame C₁.O C₁.phi (bk₁₃ (k, z)) (h₁₂.fInv (j, atlasCoord C₂.phi (h₂₃.fInv (k, z)) j)) := by
    intro k z j _ hjIn hjW
    have hEx : ∃ j', AtlasInChart C₂.O (h₂₃.fInv (k, z)) j' ∧ atlasCoord C₂.phi (h₂₃.fInv (k, z)) j' ∈ h₁₂.Vtgt j' := ⟨j, hjIn, hjW⟩
    have hsp := Classical.choose_spec hEx
    simp only [bk₁₃, dite_eq_left hEx]
    exact hbk₁₂.1 _ _ hsp.2 hjW (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hsp.1, rfl⟩) ⟨hjIn, rfl⟩)
  have hus_indep : ∀ i k y j, y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j →
      let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
      w ∈ h₂₃.Vsrc j → AtlasInChart C₃.O (h₂₃.f (j, w)) k →
      unit₁₃ i k y = h₂₃.unit j k w * h₁₂.unit i j y ∧
      shift₁₃ i k y = (h₂₃.unit j k w)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k w := by
    intro i k y j hyV hjIn w hwV hkIn
    have hEx : ∃ j', AtlasInChart C₂.O (h₁₂.f (i, y)) j' ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j' ∈ h₂₃.Vsrc j' := ⟨j, hjIn, hwV⟩
    let j₁ := Classical.choose hEx
    have hsp := Classical.choose_spec hEx
    let w₁ := atlasCoord C₂.phi (h₁₂.f (i, y)) j₁
    simp only [unit₁₃, shift₁₃, dite_eq_left hEx]
    have hSame12 : AtlasSame C₂.O C₂.phi (j₁, w₁) (j, w) :=
      ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hsp.1, rfl⟩) ⟨hjIn, rfl⟩
    have hf₂₃S := hf₂₃.1 _ _ hsp.2 hwV hSame12
    have hk₁ := (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ hf₂₃S) hkIn).1
    have hSelf1 : AtlasSame C₁.O C₁.phi (i, y) (i, y) := ar_atlasSame_refl hA₁ ((hV₁₂.1 i).2 hyV)
    have hc1 := hCoc₁₂ i i j₁ j y y hyV hyV hSelf1 hsp.1 hjIn
    have hc2 := hCoc₂₃ j₁ j k k w₁ w hsp.2 hwV hSame12 hk₁ hkIn
    have hC1ii : C₁.c i i y = 1 := hLB₁.2.1 i y ((hV₁₂.1 i).2 hyV)
    have hA1ii : C₁.a i i y = 0 := hTor₁.2.1 i y ((hV₁₂.1 i).2 hyV)
    have hzU : atlasCoord C₃.phi (h₂₃.f (j₁, w₁)) k ∈ C₃.U k := (hA₃.2.1 k _).2 (hA₃.2.2.2.2.1 _ k hk₁)
    have hC3kk : C₃.c k k (atlasCoord C₃.phi (h₂₃.f (j₁, w₁)) k) = 1 := hLB₃.2.1 k _ hzU
    have hA3kk : C₃.a k k (atlasCoord C₃.phi (h₂₃.f (j₁, w₁)) k) = 0 := hTor₃.2.1 k _ hzU
    rw [hC1ii, mul_one, hA1ii, mul_zero, zero_add] at hc1
    dsimp only at hc2
    rw [hC3kk, one_mul, inv_one, one_mul, hA3kk, add_zero] at hc2
    have hu12 : h₂₃.unit j k w * h₁₂.unit i j y = h₂₃.unit j₁ k w₁ * h₁₂.unit i j₁ y := by
      rw [hc1.1, ← mul_assoc, hc2.1]
    refine ⟨hu12.symm, ?_⟩
    dsimp only [w₁] at hc2
    rw [hc1.2, mul_add, ← mul_assoc, ← mul_inv, hc2.1, add_assoc, hc2.2]
  have hf₁₃Map : IsAtlasMapOn C₁.O C₁.phi C₃.O C₃.phi Vsrc f₁₃ := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · obtain ⟨hp1, j₁, hj₁In, hj₁V⟩ := hp
      obtain ⟨hq1, j₂, hj₂In, hj₂V⟩ := hq
      have hfS := hf₁₂.1 p q hp1 hq1 hS
      have hMid : AtlasSame C₂.O C₂.phi (j₁, atlasCoord C₂.phi (h₁₂.f p) j₁) (j₂, atlasCoord C₂.phi (h₁₂.f q) j₂) :=
        ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hj₁In, rfl⟩) (ar_atlasSame_trans hA₂ hfS ⟨hj₂In, rfl⟩)
      exact ar_atlasSame_trans hA₃ (hf₁₃_indep p.1 p.2 j₁ hp1 hj₁In hj₁V)
        (ar_atlasSame_trans hA₃ (hf₂₃.1 _ _ hj₁V hj₂V hMid) (ar_atlasSame_symm hA₃ (hf₁₃_indep q.1 q.2 j₂ hq1 hj₂In hj₂V)))
    · obtain ⟨hp1, j, hjIn, hjV⟩ := hp
      have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 p hp1) hjIn
      obtain ⟨k, hkEv, hkD⟩ := hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f p) j) hjV
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (p.1, u)) j) (𝓝 p.2) (𝓝 (atlasCoord C₂.phi (h₁₂.f p) j)) :=
        hAt1.2.continuousAt.tendsto
      refine ⟨k, ?_, ?_⟩
      · filter_upwards [(hV₁₂.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hkEv]
          with u h1 h2 h3 h4
        exact (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep p.1 u j h1 h2 h3)) h4).1
      · have hEq : (fun u => atlasCoord C₃.phi (f₁₃ (p.1, u)) k) =ᶠ[𝓝 p.2]
            fun u => atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (p.1, u)) j)) k := by
          filter_upwards [(hV₁₂.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hkEv]
            with u h1 h2 h3 h4
          exact (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep p.1 u j h1 h2 h3)) h4).2
        exact (by simpa only [Function.comp_def] using hkD.comp p.2 hAt1.2 : DifferentiableAt ℂ _ p.2).congr_of_eventuallyEq hEq
  have hbk₁₃Map : IsAtlasMapOn C₃.O C₃.phi C₁.O C₁.phi Vtgt bk₁₃ := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · obtain ⟨hp1, j₁, hj₁In, hj₁W⟩ := hp
      obtain ⟨hq1, j₂, hj₂In, hj₂W⟩ := hq
      have hbkS := hbk₂₃.1 p q hp1 hq1 hS
      have hMid : AtlasSame C₂.O C₂.phi (j₁, atlasCoord C₂.phi (h₂₃.fInv p) j₁) (j₂, atlasCoord C₂.phi (h₂₃.fInv q) j₂) :=
        ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hj₁In, rfl⟩) (ar_atlasSame_trans hA₂ hbkS ⟨hj₂In, rfl⟩)
      exact ar_atlasSame_trans hA₁ (hbk₁₃_indep p.1 p.2 j₁ hp1 hj₁In hj₁W)
        (ar_atlasSame_trans hA₁ (hbk₁₂.1 _ _ hj₁W hj₂W hMid) (ar_atlasSame_symm hA₁ (hbk₁₃_indep q.1 q.2 j₂ hq1 hj₂In hj₂W)))
    · obtain ⟨hp1, j, hjIn, hjW⟩ := hp
      have hAt1 := ar_atlasMap_inChart hA₂ (hbk₂₃.2 p hp1) hjIn
      obtain ⟨i, hiEv, hiD⟩ := hbk₁₂.2 (j, atlasCoord C₂.phi (h₂₃.fInv p) j) hjW
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₂₃.fInv (p.1, u)) j) (𝓝 p.2) (𝓝 (atlasCoord C₂.phi (h₂₃.fInv p) j)) :=
        hAt1.2.continuousAt.tendsto
      refine ⟨i, ?_, ?_⟩
      · filter_upwards [(hW₂₃.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hW₁₂.1 j).1.mem_nhds hjW), hT.eventually hiEv]
          with u h1 h2 h3 h4
        exact (ar_atlasInChart_of_same hA₁ (ar_atlasSame_symm hA₁ (hbk₁₃_indep p.1 u j h1 h2 h3)) h4).1
      · have hEq : (fun u => atlasCoord C₁.phi (bk₁₃ (p.1, u)) i) =ᶠ[𝓝 p.2]
            fun u => atlasCoord C₁.phi (h₁₂.fInv (j, atlasCoord C₂.phi (h₂₃.fInv (p.1, u)) j)) i := by
          filter_upwards [(hW₂₃.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hW₁₂.1 j).1.mem_nhds hjW), hT.eventually hiEv]
            with u h1 h2 h3 h4
          exact (ar_atlasInChart_of_same hA₁ (ar_atlasSame_symm hA₁ (hbk₁₃_indep p.1 u j h1 h2 h3)) h4).2
        exact (by simpa only [Function.comp_def] using hiD.comp p.2 hAt1.2 : DifferentiableAt ℂ _ p.2).congr_of_eventuallyEq hEq
  have hfw₁₃ : ∀ p q, AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi Vsrc f₁₃ p q →
      AtlasMapsTo C₃.O C₃.phi C₁.O C₁.phi Vtgt bk₁₃ q p := by
    rintro p q ⟨p₀, hp₀S, ⟨hp₀V, j, hjIn, hjV⟩, hf₁₃S⟩
    have hMid := hf₁₃_indep p₀.1 p₀.2 j hp₀V hjIn hjV
    have hMap23 : AtlasMapsTo C₂.O C₂.phi C₃.O C₃.phi h₂₃.Vsrc h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f p₀) j) q :=
      ⟨(j, atlasCoord C₂.phi (h₁₂.f p₀) j), ar_atlasSame_refl hA₂ ((hV₂₃.1 j).2 hjV), hjV,
        ar_atlasSame_trans hA₃ (ar_atlasSame_symm hA₃ hMid) hf₁₃S⟩
    obtain ⟨q₀, hq₀S, hq₀W, hbk23S⟩ := hfw₂₃ _ _ hMap23
    have hMap12 : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁₂.Vsrc h₁₂.f p (j, atlasCoord C₂.phi (h₁₂.f p₀) j) :=
      ⟨p₀, hp₀S, hp₀V, ⟨hjIn, rfl⟩⟩
    obtain ⟨r₀, hr₀S, hr₀W, hbk12S⟩ := hfw₁₂ _ _ hMap12
    have hSameR : AtlasSame C₂.O C₂.phi (h₂₃.fInv q₀) r₀ := ar_atlasSame_trans hA₂ hbk23S hr₀S
    have hSameREq : atlasCoord C₂.phi (h₂₃.fInv (q₀.1, q₀.2)) r₀.1 = r₀.2 := hSameR.2
    have hq₀Vtgt : q₀.2 ∈ Vtgt q₀.1 := ⟨hq₀W, r₀.1, hSameR.1, by rw [hSameREq]; exact hr₀W⟩
    have hbk13S := ar_atlasSame_trans hA₁ (hbk₁₃_indep q₀.1 q₀.2 r₀.1 hq₀W hSameR.1 (by rw [hSameREq]; exact hr₀W))
      (by rw [hSameREq]; exact hbk12S)
    exact ⟨q₀, hq₀S, hq₀Vtgt, hbk13S⟩
  have hbw₁₃ : ∀ p q, AtlasMapsTo C₃.O C₃.phi C₁.O C₁.phi Vtgt bk₁₃ q p →
      AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi Vsrc f₁₃ p q := by
    rintro p q ⟨q₀, hq₀S, ⟨hq₀W, j, hjIn, hjW⟩, hbk₁₃S⟩
    have hMid := hbk₁₃_indep q₀.1 q₀.2 j hq₀W hjIn hjW
    have hMap12 : AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi h₁₂.Vtgt h₁₂.fInv (j, atlasCoord C₂.phi (h₂₃.fInv q₀) j) p :=
      ⟨(j, atlasCoord C₂.phi (h₂₃.fInv q₀) j), ar_atlasSame_refl hA₂ ((hW₁₂.1 j).2 hjW), hjW,
        ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hMid) hbk₁₃S⟩
    obtain ⟨p₀, hp₀S, hp₀V, hf12S⟩ := hbw₁₂ _ _ hMap12
    have hMap23 : AtlasMapsTo C₃.O C₃.phi C₂.O C₂.phi h₂₃.Vtgt h₂₃.fInv q (j, atlasCoord C₂.phi (h₂₃.fInv q₀) j) :=
      ⟨q₀, hq₀S, hq₀W, ⟨hjIn, rfl⟩⟩
    obtain ⟨r₀, hr₀S, hr₀V, hf23S⟩ := hbw₂₃ _ _ hMap23
    have hSameR : AtlasSame C₂.O C₂.phi (h₁₂.f p₀) r₀ := ar_atlasSame_trans hA₂ hf12S hr₀S
    have hSameREq : atlasCoord C₂.phi (h₁₂.f (p₀.1, p₀.2)) r₀.1 = r₀.2 := hSameR.2
    have hp₀Vsrc : p₀.2 ∈ Vsrc p₀.1 := ⟨hp₀V, r₀.1, hSameR.1, by rw [hSameREq]; exact hr₀V⟩
    have hf13S := ar_atlasSame_trans hA₃ (hf₁₃_indep p₀.1 p₀.2 r₀.1 hp₀V hSameR.1 (by rw [hSameREq]; exact hr₀V))
      (by rw [hSameREq]; exact hf23S)
    exact ⟨p₀, hp₀S, hp₀Vsrc, hf13S⟩
  change IsCalibratedAffineComparison C₁ C₃
    (⟨h₂₃.base ∘ h₁₂.base, Vsrc, Vtgt, f₁₃, bk₁₃, unit₁₃, shift₁₃⟩ : CalibratedAffineHom ι μ)
  refine ⟨by rw [← hB₁₂0] at hB₂₃An; exact hB₂₃An.comp hB₁₂An,
    by simp only [Function.comp_apply, hB₁₂0, hB₂₃0],
    by have h1 : HasFDerivAt h₂₃.base (ContinuousLinearMap.id ℂ MPt) (h₁₂.base 0) := by rwa [hB₁₂0]
       simpa only [ContinuousLinearMap.id_comp] using h1.comp 0 hB₁₂D,
    hVsrcNbhd, hVtgtNbhd, hf₁₃Map, hbk₁₃Map, hfw₁₃, hbw₁₃, ?_, ?_, ?_, ?_⟩
  · intro i k
    refine ⟨fun y ⟨⟨hy1, j, hjIn, hjV⟩, hkIn⟩ => ?_, fun y ⟨⟨hy1, j, hjIn, hjV⟩, hkIn⟩ => ?_⟩
    · have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
      have hk23 := (ar_atlasInChart_of_same hA₃ (hf₁₃_indep i y j hy1 hjIn hjV) hkIn).1
      have hAt2 := ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j) hjV) hk23
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) (𝓝 y) (𝓝 (atlasCoord C₂.phi (h₁₂.f (i, y)) j)) :=
        hAt1.2.continuousAt.tendsto
      have hEq : unit₁₃ i k =ᶠ[𝓝 y] fun u => h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j) * h₁₂.unit i j u := by
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hAt2.1]
          with u h1 h2 h3 h4
        exact (hus_indep i k u j h1 h2 h3 h4).1
      have hOpen1 : IsOpen {u | u ∈ h₁₂.Vsrc i ∧ AtlasInChart C₂.O (h₁₂.f (i, u)) j} := by
        rw [isOpen_iff_mem_nhds]; intro u ⟨hu1, hu2⟩
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hu1, (ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, u) hu1) hu2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hOpen2 : IsOpen {w | w ∈ h₂₃.Vsrc j ∧ AtlasInChart C₃.O (h₂₃.f (j, w)) k} := by
        rw [isOpen_iff_mem_nhds]; intro w ⟨hw1, hw2⟩
        filter_upwards [(hV₂₃.1 j).1.mem_nhds hw1, (ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, w) hw1) hw2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hu1D : DifferentiableAt ℂ (h₁₂.unit i j) y := ((hDiff₁₂ i j).1 y ⟨hy1, hjIn⟩).differentiableAt (hOpen1.mem_nhds ⟨hy1, hjIn⟩)
      have hu2D : DifferentiableAt ℂ (fun u => h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j)) y := by
        have h1 : DifferentiableAt ℂ (h₂₃.unit j k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j) :=
          ((hDiff₂₃ j k).1 _ ⟨hjV, hk23⟩).differentiableAt (hOpen2.mem_nhds ⟨hjV, hk23⟩)
        simpa only [Function.comp_def] using h1.comp y hAt1.2
      exact ((hu2D.mul hu1D).congr_of_eventuallyEq hEq).differentiableWithinAt
    · have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
      have hk23 := (ar_atlasInChart_of_same hA₃ (hf₁₃_indep i y j hy1 hjIn hjV) hkIn).1
      have hAt2 := ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j) hjV) hk23
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) (𝓝 y) (𝓝 (atlasCoord C₂.phi (h₁₂.f (i, y)) j)) :=
        hAt1.2.continuousAt.tendsto
      have hEq : shift₁₃ i k =ᶠ[𝓝 y] fun u =>
          (h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j))⁻¹ * h₁₂.shift i j u +
          h₂₃.shift j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j) := by
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hAt2.1]
          with u h1 h2 h3 h4
        exact (hus_indep i k u j h1 h2 h3 h4).2
      have hOpen1 : IsOpen {u | u ∈ h₁₂.Vsrc i ∧ AtlasInChart C₂.O (h₁₂.f (i, u)) j} := by
        rw [isOpen_iff_mem_nhds]; intro u ⟨hu1, hu2⟩
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hu1, (ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, u) hu1) hu2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hOpen2 : IsOpen {w | w ∈ h₂₃.Vsrc j ∧ AtlasInChart C₃.O (h₂₃.f (j, w)) k} := by
        rw [isOpen_iff_mem_nhds]; intro w ⟨hw1, hw2⟩
        filter_upwards [(hV₂₃.1 j).1.mem_nhds hw1, (ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, w) hw1) hw2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hs1D : DifferentiableAt ℂ (h₁₂.shift i j) y := ((hDiff₁₂ i j).2 y ⟨hy1, hjIn⟩).differentiableAt (hOpen1.mem_nhds ⟨hy1, hjIn⟩)
      have hu2D : DifferentiableAt ℂ (fun u => h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j)) y := by
        have h1 : DifferentiableAt ℂ (h₂₃.unit j k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j) :=
          ((hDiff₂₃ j k).1 _ ⟨hjV, hk23⟩).differentiableAt (hOpen2.mem_nhds ⟨hjV, hk23⟩)
        simpa only [Function.comp_def] using h1.comp y hAt1.2
      have hs2D : DifferentiableAt ℂ (fun u => h₂₃.shift j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j)) y := by
        have h1 : DifferentiableAt ℂ (h₂₃.shift j k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j) :=
          ((hDiff₂₃ j k).2 _ ⟨hjV, hk23⟩).differentiableAt (hOpen2.mem_nhds ⟨hjV, hk23⟩)
        simpa only [Function.comp_def] using h1.comp y hAt1.2
      exact ((((hu2D.inv (hCon₂₃ j _ k hjV hk23).1).mul hs1D).add hs2D).congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro i y k ⟨hy1, j, hjIn, hjV⟩ hkIn
    have hMid := hf₁₃_indep i y j hy1 hjIn hjV
    have hk23 := ar_atlasInChart_of_same hA₃ hMid hkIn
    dsimp only
    rw [(hus_indep i k y j hy1 hjIn hjV hk23.1).1]
    refine ⟨mul_ne_zero (hCon₂₃ j _ k hjV hk23.1).1 (hCon₁₂ i y j hy1 hjIn).1, fun v => ?_⟩
    have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
    have hAt2 := ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j) hjV) hk23.1
    have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) (𝓝 y) (𝓝 (atlasCoord C₂.phi (h₁₂.f (i, y)) j)) :=
      hAt1.2.continuousAt.tendsto
    have hEq : (fun u => atlasCoord C₃.phi (f₁₃ (i, u)) k) =ᶠ[𝓝 y]
        fun u => atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, u)) j)) k := by
      filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hAt2.1]
        with u h1 h2 h3 h4
      exact (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep i u j h1 h2 h3)) h4).2
    have hFD : HasFDerivAt (fun u => atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, u)) j)) k)
        ((fderiv ℂ (fun w => atlasCoord C₃.phi (h₂₃.f (j, w)) k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j)).comp
          (fderiv ℂ (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) y)) y := by
      simpa only [Function.comp_def] using hAt2.2.hasFDerivAt.comp y hAt1.2.hasFDerivAt
    rw [hEq.fderiv_eq, hFD.fderiv, ContinuousLinearMap.comp_apply, ← hk23.2,
      (hCon₂₃ j _ k hjV hk23.1).2, (hCon₁₂ i y j hy1 hjIn).2, mul_assoc]
  · intro i i₂ k k₂ y y₂ ⟨hy1, j, hjIn, hjV⟩ ⟨hy2, j₂, hj₂In, hj₂V⟩ hS hkIn hk₂In z'
    have hMid1 := hf₁₃_indep i y j hy1 hjIn hjV
    have hMid2 := hf₁₃_indep i₂ y₂ j₂ hy2 hj₂In hj₂V
    have hk23 := ar_atlasInChart_of_same hA₃ hMid1 hkIn
    have hk₂23 := ar_atlasInChart_of_same hA₃ hMid2 hk₂In
    dsimp only
    rw [(hus_indep i k y j hy1 hjIn hjV hk23.1).1, (hus_indep i k y j hy1 hjIn hjV hk23.1).2,
        (hus_indep i₂ k₂ y₂ j₂ hy2 hj₂In hj₂V hk₂23.1).1, (hus_indep i₂ k₂ y₂ j₂ hy2 hj₂In hj₂V hk₂23.1).2]
    have hf12S := hf₁₂.1 (i, y) (i₂, y₂) hy1 hy2 hS
    have hMidJ : AtlasSame C₂.O C₂.phi (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j)
        (j₂, atlasCoord C₂.phi (h₁₂.f (i₂, y₂)) j₂) :=
      ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hjIn, rfl⟩) (ar_atlasSame_trans hA₂ hf12S ⟨hj₂In, rfl⟩)
    have hc1 := hCoc₁₂ i i₂ j j₂ y y₂ hy1 hy2 hS hjIn hj₂In
    have hc2 := hCoc₂₃ j j₂ k k₂ _ _ hjV hj₂V hMidJ hk23.1 hk₂23.1
    have hz'Eq : atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j)) k = z' := hk23.2
    rw [hz'Eq] at hc2
    refine ⟨?_, ?_⟩
    · calc (h₂₃.unit j₂ k₂ _ * h₁₂.unit i₂ j₂ y₂) * C₁.c i i₂ y
          = h₂₃.unit j₂ k₂ _ * (h₁₂.unit i₂ j₂ y₂ * C₁.c i i₂ y) := by ring
        _ = h₂₃.unit j₂ k₂ _ * (C₂.c j j₂ _ * h₁₂.unit i j y) := by rw [hc1.1]
        _ = (h₂₃.unit j₂ k₂ _ * C₂.c j j₂ _) * h₁₂.unit i j y := by ring
        _ = C₃.c k k₂ z' * (h₂₃.unit j k _ * h₁₂.unit i j y) := by rw [hc2.1]; ring
    · calc (h₂₃.unit j₂ k₂ _ * h₁₂.unit i₂ j₂ y₂)⁻¹ * C₁.a i i₂ y +
            ((h₂₃.unit j₂ k₂ _)⁻¹ * h₁₂.shift i₂ j₂ y₂ + h₂₃.shift j₂ k₂ _)
          = (h₂₃.unit j₂ k₂ _)⁻¹ * ((h₁₂.unit i₂ j₂ y₂)⁻¹ * C₁.a i i₂ y + h₁₂.shift i₂ j₂ y₂) + h₂₃.shift j₂ k₂ _ := by
              rw [mul_inv]; ring
        _ = (h₂₃.unit j₂ k₂ _)⁻¹ * ((C₂.c j j₂ _)⁻¹ * h₁₂.shift i j y + C₂.a j j₂ _) + h₂₃.shift j₂ k₂ _ := by rw [hc1.2]
        _ = (h₂₃.unit j₂ k₂ _ * C₂.c j j₂ _)⁻¹ * h₁₂.shift i j y +
            ((h₂₃.unit j₂ k₂ _)⁻¹ * C₂.a j j₂ _ + h₂₃.shift j₂ k₂ _) := by rw [mul_inv]; ring
        _ = (C₃.c k k₂ z' * h₂₃.unit j k _)⁻¹ * h₁₂.shift i j y +
            ((C₃.c k k₂ z')⁻¹ * h₂₃.shift j k _ + C₃.a k k₂ z') := by rw [hc2.1, hc2.2]
        _ = (C₃.c k k₂ z')⁻¹ * ((h₂₃.unit j k _)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k _) + C₃.a k k₂ z' := by
            rw [mul_inv]; ring
  · have hBT : Tendsto h₁₂.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hB₁₂0] using hB₁₂An.continuousAt.tendsto
    have hInV23 := ar_sky_in_nbhd hObj₂.1 hV₂₃
    filter_upwards [hSky₁₂, hBT.eventually hSky₂₃, hBT.eventually hInV23] with x ⟨r₁, r₂, hr₁⟩ ⟨s₁, s₂, hr₂⟩ hV23x
    refine ⟨fun a z => s₁ (r₁ a z).1 (r₁ a z).2, fun b z => s₂ (r₂ b z).1 (r₂ b z).2, fun a b z => ?_⟩
    let a₁ := (r₁ a z.1).1; let b₁ := (r₂ b z.2).1; let z₁ := ((r₁ a z.1).2, (r₂ b z.2).2)
    let a₂ := (s₁ a₁ z₁.1).1; let b₂ := (s₂ b₁ z₁.2).1; let z₂ := ((s₁ a₁ z₁.1).2, (s₂ b₁ z₁.2).2)
    obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hr₁ a b z).1
    obtain ⟨q₀, hq₀S, hq₀V, hfq₀⟩ := (hr₂ a₁ b₁ z₁).1
    have hMidS := ar_atlasSame_trans hA₂ hfp₀ hq₀S
    have hMidEq : atlasCoord C₂.phi (h₁₂.f (p₀.1, p₀.2)) q₀.1 = q₀.2 := hMidS.2
    have hp₀Vsrc : p₀.2 ∈ Vsrc p₀.1 := ⟨hp₀V, q₀.1, hMidS.1, by rw [hMidEq]; exact hq₀V⟩
    have hf13S := ar_atlasSame_trans hA₃ (hf₁₃_indep p₀.1 p₀.2 q₀.1 hp₀V hMidS.1 (by rw [hMidEq]; exact hq₀V))
      (by rw [hMidEq]; exact hfq₀)
    refine ⟨⟨p₀, hp₀S, hp₀Vsrc, hf13S⟩, fun i k hiX hyVsrc hkF hkQ => ?_⟩
    let y := atlasCoord C₁.phi (C₁.Q x a b z) i
    obtain ⟨hyV12, j, hjIn, hjV23⟩ := hyVsrc
    have hMid := hf₁₃_indep i y j hyV12 hjIn hjV23
    have hk23 := ar_atlasInChart_of_same hA₃ hMid hkF
    dsimp only
    rw [(hus_indep i k y j hyV12 hjIn hjV23 hk23.1).1, (hus_indep i k y j hyV12 hjIn hjV23 hk23.1).2]
    have hQ2S : AtlasSame C₂.O C₂.phi (h₁₂.f (i, y)) (C₂.Q (h₁₂.base x) a₁ b₁ z₁) :=
      ar_atlasSame_trans hA₂ (hf₁₂.1 (i, y) p₀ hyV12 hp₀V (ar_atlasSame_trans hA₁
        (ar_atlasSame_symm hA₁ (⟨hiX, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (i, y))) hp₀S)) hfp₀
    have hjQ2 := ar_atlasInChart_of_same hA₂ hQ2S hjIn
    have hTau12 := (hr₁ a b z).2 i j hiX hyV12 hjIn hjQ2.1
    have hTau23 := (hr₂ a₁ b₁ z₁).2 j k hjQ2.1 (by rw [hjQ2.2]; exact hjV23)
      (by rw [hjQ2.2]; exact hk23.1) hkQ
    rw [hjQ2.2] at hTau23
    dsimp only [Function.comp_def, a₁, b₁, z₁] at hTau23 ⊢
    rw [hTau23, hTau12, mul_inv]; ring

end ProjectiveTwistorEinsteinGerms.Cards

end
