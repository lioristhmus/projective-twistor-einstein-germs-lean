module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Atlas, Sky-Cover Openness, and Local Sky Helpers -/

private lemma h3c1a_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c1a_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3c1a_cal hO).1.1

private lemma h3c1a_locMod {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c1a_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3c1a_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3c1a_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h := h3c1a_same_trans hA (h3c1a_same_symm hA (show AtlasSame O φ p (i, atlasCoord φ p i) from ⟨hi, rfl⟩))
    (show AtlasSame O φ p (j, atlasCoord φ p j) from ⟨hj, rfl⟩)
  exact ⟨h.1, h.2⟩

private lemma h3c1a_same_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (h : AtlasSame O φ p q) : AtlasInChart O p i ↔ AtlasInChart O q i :=
  ⟨fun hp => (h3c1a_same_trans hA (h3c1a_same_symm hA h)
      (show AtlasSame O φ p (i, atlasCoord φ p i) from ⟨hp, rfl⟩)).1,
   fun hq => (h3c1a_same_trans hA h
      (show AtlasSame O φ q (i, atlasCoord φ q i) from ⟨hq, rfl⟩)).1⟩

private lemma h3c1a_same_coord {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (h : AtlasSame O φ p q) (hp : AtlasInChart O p i) (_hq : AtlasInChart O q i) :
    atlasCoord φ p i = atlasCoord φ q i :=
  (h3c1a_same_trans hA (h3c1a_same_symm hA h)
    (show AtlasSame O φ p (i, atlasCoord φ p i) from ⟨hp, rfl⟩)).2.symm

private lemma h3c1a_atlas_inChart_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {D : Set E} {f : E → ι × P9Pt} {y : E} {i : ι}
    (hA : IsHoloAtlas 5 U O φ) (hHol : IsAtlasHolOn O φ D f) (hy : y ∈ D) (hIn : AtlasInChart O (f y) i) :
    (∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') i) ∧
      DifferentiableAt ℂ (fun y' => atlasCoord φ (f y') i) y := by
  rcases hHol y hy with ⟨k, hkEv, hkD⟩
  have hov := h3c1a_in_overlap hA hkEv.self_of_nhds hIn
  have hPre : ∀ᶠ y' in 𝓝 y, atlasCoord φ (f y') k ∈ O k i :=
    hkD.continuousAt.preimage_mem_nhds ((hA.2.1 k i).1.mem_nhds hov.1)
  have hEq : (fun y' => atlasCoord φ (f y') i) =ᶠ[𝓝 y] (fun y' => φ k i (atlasCoord φ (f y') k)) := by
    filter_upwards [hkEv, hPre] with y' hk' hp'
    exact (hA.2.2.2.2.2.2.1 (f y').1 k i (f y').2 hk' hp').2.symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hkEv, hPre] with y' hk' hp'
    exact (hA.2.2.2.2.2.2.1 (f y').1 k i (f y').2 hk' hp').1
  · have hPhiD : DifferentiableAt ℂ (φ k i) (atlasCoord φ (f y) k) :=
      (hA.2.2.2.1 k i).differentiableAt ((hA.2.1 k i).1.mem_nhds hov.1)
    exact (hPhiD.comp y hkD).congr_of_eventuallyEq hEq

private lemma h3c1a_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases he : σ.1 = τ.1
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
  · by_cases he : σ.2 = τ.2
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩

private lemma h3c1a_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩ <;> simp [p1p1Coord, p1FactorCoord, *]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩ <;> simp [p1p1Coord, p1FactorCoord, *]

private lemma h3c1a_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {q1 q2 q3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 q1 a2 b2 q2) (h23 : P1P1Same a2 b2 q2 a3 b3 q3) :
    P1P1Same a1 b1 q1 a3 b3 q3 := by
  have factor : ∀ {c1 c2 c3 : Bool} {u1 u2 u3 : ℂ},
      P1Same c1 u1 c2 u2 → P1Same c2 u2 c3 u3 → P1Same c1 u1 c3 u3 := by
    intro c1 c2 c3 u1 u2 u3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hu1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hu1, rfl⟩
      · have heq : c1 = c3 := by cases c1 <;> cases c2 <;> cases c3 <;> simp_all
        exact Or.inl ⟨heq, by rw [inv_inv]⟩
  exact ⟨factor h12.1 h23.1, factor h12.2 h23.2⟩

private lemma h3c1a_p1_disk (c : Bool) (u : ℂ) :
    ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hu : ‖u‖ ≤ 1
  · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
  · push Not at hu
    have hnz : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
    exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hu.le⟩

private lemma h3c1a_chartsCoverSky_open_near {Lam : ℂ} {ι : Type}
    {O : IndependentOperatorTuple ι} {x0 : MPt} {V : ι → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLoc : h4HasLocalSkyModuleDataV1 O x0)
    (hVo : ∀ i, IsOpen (V i) ∧ V i ⊆ O.UY i)
    (hCov0 : ∀ ab1 ab2 z i, AtlasInChart O.OY (O.Q x0 ab1 ab2 z) i →
      atlasCoord O.phiY (O.Q x0 ab1 ab2 z) i ∈ V i) :
    ∃ W ∈ 𝓝 x0, IsOpen W ∧ ∀ x ∈ W,
      h4c2c_chartsCoverSky O x id V ∧
      IsAtlasNbhd O.UY O.OY O.phiY V {p | ∃ a b z, p = O.Q x a b z} := by
  have hAt := h3c1a_at hO
  rcases hLoc with ⟨Wloc, hWloc_mem, _, hQhol, hLocAt⟩
  have hMod0 : OpIsLocallyStandardModuleAtV2 O x0 := (hLocAt x0 (mem_of_mem_nhds hWloc_mem)).2.2
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hAB : ∀ a b : Bool, ∀ᶠ x in 𝓝 x0, ∀ z ∈ K, ∃ j : ι,
      let τ := O.modPatch j
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∧
      atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∈ V j := by
    intro a b
    have hPt : ∀ z0 ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)),
        Wx ∈ 𝓝 x0 ∧ IsOpen Uz ∧ z0 ∈ Uz ∧
        ∀ x ∈ Wx, ∀ z ∈ Uz, ∃ j : ι,
          let τ := O.modPatch j
          (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∧
          atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∈ V j := by
      intro z0 _
      obtain ⟨j, hj1, hj2, hjIn⟩ := hMod0.2.2.2.1 a b z0
      set τ := O.modPatch j
      set w0 := p1p1Coord (a, b) τ z0
      have hjV : atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) j ∈ V j := hCov0 τ.1 τ.2 w0 j hjIn
      obtain ⟨k, hkEv, hkD⟩ := hQhol τ.1 τ.2 (x0, w0) ⟨mem_of_mem_nhds hWloc_mem, Set.mem_univ _⟩
      have hkj := h3c1a_in_overlap hAt hkEv.self_of_nhds hjIn
      have hCoordCont : ContinuousAt (fun z : ℂ × ℂ => p1p1Coord (a, b) τ z) z0 := by
        refine ContinuousAt.prodMk ?_ ?_
        · by_cases h1 : a = τ.1
          · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuous_fst.continuousAt
          · simp only [p1FactorCoord, h1, ↓reduceIte]
            exact (continuousAt_inv₀ (hj1 h1)).comp (g := Inv.inv) (f := Prod.fst) continuous_fst.continuousAt
        · by_cases h2 : b = τ.2
          · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuous_snd.continuousAt
          · simp only [p1FactorCoord, h2, ↓reduceIte]
            exact (continuousAt_inv₀ (hj2 h2)).comp (g := Inv.inv) (f := Prod.snd) continuous_snd.continuousAt
      have hMapCont : ContinuousAt (fun p : MPt × (ℂ × ℂ) => (p.1, p1p1Coord (a, b) τ p.2)) (x0, z0) :=
        continuous_fst.continuousAt.prodMk
          (hCoordCont.comp (g := p1p1Coord (a, b) τ) (f := Prod.snd) continuous_snd.continuousAt)
      have hContK : ContinuousAt (fun p : MPt × (ℂ × ℂ) =>
          atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k) (x0, z0) :=
        hkD.continuousAt.comp
          (g := fun q : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q q.1 τ.1 τ.2 q.2) k)
          (f := fun p : MPt × (ℂ × ℂ) => (p.1, p1p1Coord (a, b) τ p.2)) hMapCont
      have hCphi : ContinuousAt (O.phiY k j) (atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) k) :=
        (hAt.2.2.2.1 k j).continuousOn.continuousAt ((hAt.2.1 k j).1.mem_nhds hkj.1)
      have hP1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          AtlasInChart O.OY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k := hMapCont.tendsto.eventually hkEv
      have hP2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k ∈ O.OY k j :=
        hContK.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj.1)
      have hP3 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          O.phiY k j (atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k) ∈ V j :=
        (hCphi.comp (g := O.phiY k j)
          (f := fun p : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k)
          hContK).preimage_mem_nhds (by dsimp only [Function.comp_apply]; rw [hkj.2]; exact (hVo j).1.mem_nhds hjV)
      have hNz1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0), a ≠ τ.1 → p.2.1 ≠ 0 := by
        by_cases h1 : a = τ.1
        · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
        · exact Filter.Eventually.mono
            (((continuous_fst.comp continuous_snd).continuousAt (x := (x0, z0))).preimage_mem_nhds
              (isOpen_ne.mem_nhds (hj1 h1))) fun _ hp _ => hp
      have hNz2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0), b ≠ τ.2 → p.2.2 ≠ 0 := by
        by_cases h2 : b = τ.2
        · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
        · exact Filter.Eventually.mono
            (((continuous_snd.comp continuous_snd).continuousAt (x := (x0, z0))).preimage_mem_nhds
              (isOpen_ne.mem_nhds (hj2 h2))) fun _ hp _ => hp
      have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z0),
          (a ≠ τ.1 → p.2.1 ≠ 0) ∧ (b ≠ τ.2 → p.2.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) j ∧
          atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) j ∈ V j := by
        filter_upwards [hNz1, hNz2, hP1, hP2, hP3] with p h1 h2 h3 h4 h5
        have hS : AtlasSame O.OY O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2))
            (j, O.phiY k j (atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k)) :=
          h3c1a_same_trans hAt (q := (k, atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k))
            ⟨h3, rfl⟩ ⟨h4, rfl⟩
        exact ⟨h1, h2, hS.1, by rw [show atlasCoord O.phiY _ j = _ from hS.2]; exact h5⟩
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
      rcases hJoint with ⟨Px, hPx, Pz, hPz, hProd⟩
      rcases _root_.mem_nhds_iff.mp hPz with ⟨Uz, hUzSub, hUzO, hz0Uz⟩
      exact ⟨{x | Px x}, Uz, hPx, hUzO, hz0Uz, fun x hx z hz => ⟨j, hProd hx (hUzSub hz)⟩⟩
    let WxF : ℂ × ℂ → Set MPt := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose else Set.univ
    let UzF : ℂ × ℂ → Set (ℂ × ℂ) := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose_spec.choose else ∅
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover UzF (fun z0 => by
        by_cases hz : z0 ∈ K
        · simp only [UzF, hz, ↓reduceDIte]; exact (hPt z0 hz).choose_spec.choose_spec.2.1
        · simp only [UzF, hz, ↓reduceDIte]; exact isOpen_empty)
      (fun z0 hz0 => Set.mem_iUnion.mpr ⟨z0, by
        simp only [UzF, hz0, ↓reduceDIte]; exact (hPt z0 hz0).choose_spec.choose_spec.2.2.1⟩)
    have hAll : ∀ᶠ x in 𝓝 x0, ∀ z0 ∈ s.filter (· ∈ K), x ∈ WxF z0 := by
      rw [Filter.eventually_all_finset]; intro z0 hz0
      have hK0 : z0 ∈ K := (Finset.mem_filter.mp hz0).2
      simp only [WxF, dite_eq_left hK0]; exact (hPt z0 hK0).choose_spec.choose_spec.1
    filter_upwards [hAll] with x hx z hzK
    rcases Set.mem_iUnion₂.mp (hs hzK) with ⟨z0, hz0s, hzUz⟩
    by_cases hz0K : z0 ∈ K
    · have hx0 := hx z0 (Finset.mem_filter.mpr ⟨hz0s, hz0K⟩)
      simp only [WxF, dite_eq_left hz0K] at hx0; simp only [UzF, dite_eq_left hz0K] at hzUz
      exact (hPt z0 hz0K).choose_spec.choose_spec.2.2.2 x hx0 z hzUz
    · simp only [UzF, dite_eq_right hz0K] at hzUz; exact hzUz.elim
  have h4 : ∀ᶠ x in 𝓝 x0, ∀ a b : Bool, ∀ z ∈ K, ∃ j : ι,
      let τ := O.modPatch j
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∧
      atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) j ∈ V j := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hAB a b
  have hEv : ∀ᶠ x in 𝓝 x0,
      h4c2c_chartsCoverSky O x id V ∧
      IsAtlasNbhd O.UY O.OY O.phiY V {p | ∃ a b z, p = O.Q x a b z} := by
    filter_upwards [hWloc_mem, h4] with x hxW hKc
    have hSkyx : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x := (hLocAt x hxW).1
    have hCov : h4c2c_chartsCoverSky O x id V := by
      intro a b z
      obtain ⟨a1, w1, hp1, hw1⟩ := h3c1a_p1_disk a z.1
      obtain ⟨b1, w2, hp2, hw2⟩ := h3c1a_p1_disk b z.2
      obtain ⟨j, h1, h2, hIn, hV⟩ := hKc a1 b1 (w1, w2) ⟨hw1, hw2⟩
      have hSame := h3c1a_p1p1Same_trans ⟨hp1, hp2⟩ (h3c1a_p1p1Same_of_coord (σ := (a1, b1)) (τ := O.modPatch j) h1 h2)
      obtain ⟨hc1, hc2, hEq⟩ := h3c1a_p1p1Coord_of_same hSame
      rw [Prod.mk.eta] at hEq
      exact ⟨j, hc1, hc2, by simpa only [id_eq, hEq] using hIn, by simpa only [id_eq, hEq] using hV⟩
    refine ⟨hCov, hVo, ?_⟩
    rintro _ ⟨a, b, z, rfl⟩
    obtain ⟨j, h1, h2, hIn, hV⟩ := hCov a b z
    have hSame := hSkyx.1 a b z (O.modPatch j).1 (O.modPatch j).2
      (p1p1Coord (a, b) (O.modPatch j) z) (h3c1a_p1p1Same_of_coord (σ := (a, b)) (τ := O.modPatch j) h1 h2)
    exact ⟨(j, atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2
      (p1p1Coord (a, b) (O.modPatch j) z)) j), h3c1a_same_trans hAt hSame ⟨hIn, rfl⟩, hV⟩
  rcases _root_.mem_nhds_iff.mp hEv with ⟨W, hWsub, hWo, hx0W⟩
  exact ⟨W, hWo.mem_nhds hx0W, hWo, fun x hx => hWsub hx⟩

/-! ### Section 2: Refinement-Pullback Transfer of `IsCalibratedAffineObject` & Reindexing -/

private lemma h3c1a_ref_cal_pullback {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ}
    {ref : κ → ι} {F : MPt → MPt}
    (_hO : IsIndependentOperatorObjectV2 Λ O)
    (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hFan : AnalyticAt ℂ F 0)
    (hCal : IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O)))
    (hLoc' : h4HasLocalSkyModuleDataV1 O' (F 0))
    (hNear' : h4IsOpRefinementNear O O' ref (F 0)) :
    IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O')) := by
  let C := calibratedAffineBasePullback F (opToCalibratedAffine O)
  let C' := calibratedAffineBasePullback F (opToCalibratedAffine O')
  have hAt := hCal.1.1; have hCon := hCal.1.2.1; have hTor := hCal.2.2.2.1; have hLift := hCal.2.2.2.2.1
  have hCal'0 := h3c1a_cal hO'
  have hAt' := hCal'0.1.1; have hCon' := hCal'0.1.2.1; have hTor' := hCal'0.2.2.2.1
  rcases _root_.mem_nhds_iff.mp hFan.eventually_analyticAt with ⟨Wfan, hWfan_sub, hWfan_o, h0_Wfan⟩
  have hFcont : ContinuousOn F Wfan := fun x hx => (hWfan_sub hx).continuousAt.continuousWithinAt
  rcases hLoc' with ⟨Wloc', hWloc'_mem, hWloc'_o, hQhol', hLocAt'⟩
  rcases _root_.mem_nhds_iff.mp hNear' with ⟨Wnear', hWnear'_sub, hWnear'_o, hF0_Wnear'⟩
  rcases hCal.1.2.2.1 with ⟨W_QC, hWQC_mem, hQ_hol⟩
  rcases _root_.mem_nhds_iff.mp hWQC_mem with ⟨W_QCo, hWQCo_sub, hWQCo_o, h0_WQCo⟩
  let W_cov : Set MPt := Wfan ∩ W_QCo ∩ F ⁻¹' (Wloc' ∩ Wnear')
  have hWcov_o : IsOpen W_cov :=
    (hFcont.mono Set.inter_subset_left).isOpen_inter_preimage (hWfan_o.inter hWQCo_o) (hWloc'_o.inter hWnear'_o)
  have h0_Wcov : (0 : MPt) ∈ W_cov := ⟨⟨h0_Wfan, h0_WQCo⟩, mem_of_mem_nhds hWloc'_mem, hF0_Wnear'⟩
  have hWcov_nhds : W_cov ∈ 𝓝 (0 : MPt) := hWcov_o.mem_nhds h0_Wcov
  have hQ'_hol : ∀ ab1 ab2, IsAtlasHolOn C'.O C'.phi (W_cov ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C'.Q y.1 ab1 ab2 y.2) := by
    intro ab1 ab2 y hy
    rcases hQhol' ab1 ab2 (F y.1, y.2) ⟨hy.1.2.1, trivial⟩ with ⟨k, hkEv, hkD⟩
    have hPairAn : AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) y :=
      ((hWfan_sub hy.1.1.1).comp analyticAt_fst).prod analyticAt_snd
    exact ⟨k, hPairAn.continuousAt.tendsto.eventually hkEv,
      hkD.comp (g := fun p : MPt × (ℂ × ℂ) => atlasCoord O'.phiY (O'.Q p.1 ab1 ab2 p.2) k)
        (f := fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) y hPairAn.differentiableAt⟩
  have hQ'_coord_eq : ∀ u ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q u ab1 ab2 z) a →
      AtlasInChart C.O (C.Q u ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q u ab1 ab2 z) a = atlasCoord C.phi (C.Q u ab1 ab2 z) (ref a) ∧
      C'.tau u ab1 ab2 z a = C.tau u ab1 ab2 z (ref a) := by
    intro u hu ab1 ab2 z a hIn
    rcases ((hWnear'_sub hu.2.2).1 ab1 ab2 z).2 a hIn with ⟨hS, hT⟩
    have hSs := h3c1a_same_symm hAt hS
    exact ⟨hSs.1, hSs.2.symm, hT⟩
  have hQ'_coord_ev : ∀ u ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q u ab1 ab2 z) a →
      (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (u, z)]
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (ref a)) ∧
      (fun y : MPt × (ℂ × ℂ) => C'.tau y.1 ab1 ab2 y.2 a) =ᶠ[𝓝 (u, z)]
        (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) := by
    intro u hu ab1 ab2 z a hIn
    have hInEv := (h3c1a_atlas_inChart_open hAt' (hQ'_hol ab1 ab2) (y := (u, z)) ⟨hu, trivial⟩ hIn).1
    have hWprod : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (u, z), y.1 ∈ W_cov :=
      continuous_fst.continuousAt.preimage_mem_nhds (hWcov_o.mem_nhds hu)
    constructor
    · filter_upwards [hInEv, hWprod] with y hyIn hyW; exact (hQ'_coord_eq y.1 hyW ab1 ab2 y.2 a hyIn).2.1
    · filter_upwards [hInEv, hWprod] with y hyIn hyW; exact (hQ'_coord_eq y.1 hyW ab1 ab2 y.2 a hyIn).2.2
  have hSkyKod_eq : ∀ u ∈ W_cov, ∀ (v : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q u ab1 ab2 z) a →
      skyKod C'.phi C'.alpha C'.Q u v ab1 ab2 z a = skyKod C.phi C.alpha C.Q u v ab1 ab2 z (ref a) := by
    intro u hu v ab1 ab2 z a hIn
    have hEqX : (fun u' => atlasCoord C'.phi (C'.Q u' ab1 ab2 z) a) =ᶠ[𝓝 u]
        (fun u' => atlasCoord C.phi (C.Q u' ab1 ab2 z) (ref a)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hQ'_coord_ev u hu ab1 ab2 z a hIn).1
    have hwU' : atlasCoord C'.phi (C'.Q u ab1 ab2 z) a ∈ O'.UY a :=
      (hAt'.2.1 a _).2 (hAt'.2.2.2.2.1 _ a hIn)
    dsimp only [skyKod]
    rw [hEqX.fderiv_eq]
    have hAl : C'.alpha a (atlasCoord C'.phi (C'.Q u ab1 ab2 z) a) =
        C.alpha (ref a) (atlasCoord C.phi (C.Q u ab1 ab2 z) (ref a)) := by
      change O'.alphaY a _ = O.alphaY (ref a) _
      rw [hRef.2.2.2.2.2.2.2.1 a _ hwU', (hQ'_coord_eq u hu ab1 ab2 z a hIn).2.1]
    rw [hAl]
  have hInc' : IsSkyIncidence C'.U C'.O C'.phi C'.alpha C'.c C'.Q := by
    refine ⟨hAt', hCon', ⟨W_cov, hWcov_nhds, hQ'_hol⟩, ?_⟩
    filter_upwards [hWcov_nhds, hCal.1.2.2.2] with u hu hSkyC
    have hLoc := (hLocAt' (F u) hu.2.1).1
    have hKodCoc : ∀ (v : MPt) (a b : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C.O (C.Q u a b z) i → AtlasInChart C.O (C.Q u a b z) j →
        skyKod C.phi C.alpha C.Q u v a b z j =
          C.c i j (atlasCoord C.phi (C.Q u a b z) i) * skyKod C.phi C.alpha C.Q u v a b z i := by
      intro v a b z i j hi hj
      have hQ1 := h3c1a_atlas_inChart_open hAt (hQ_hol a b) (y := (u, z)) ⟨hWQCo_sub hu.1.2, trivial⟩ hi
      have hQ2 := h3c1a_atlas_inChart_open hAt (hQ_hol a b) (y := (u, z)) ⟨hWQCo_sub hu.1.2, trivial⟩ hj
      have hEvX : (fun u' => atlasCoord C.phi (C.Q u' a b z) j) =ᶠ[𝓝 u]
          (fun u' => C.phi i j (atlasCoord C.phi (C.Q u' a b z) i)) := by
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hQ1.1,
          (continuous_id.prodMk continuous_const).continuousAt.eventually hQ2.1] with u' h1 h2
        exact (h3c1a_in_overlap hAt h1 h2).2.symm
      have hDiff1 : DifferentiableAt ℂ (fun u' => atlasCoord C.phi (C.Q u' a b z) i) u :=
        DifferentiableAt.comp (g := fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q p.1 a b p.2) i)
          (f := fun u' : MPt => (u', z)) u hQ1.2 (differentiableAt_id.prodMk (differentiableAt_const z))
      have hOv := h3c1a_in_overlap hAt hi hj
      have hDiffPhi : DifferentiableAt ℂ (C.phi i j) (atlasCoord C.phi (C.Q u a b z) i) :=
        (hAt.2.2.2.1 i j).differentiableAt ((hAt.2.1 i j).1.mem_nhds hOv.1)
      dsimp only [skyKod]
      rw [hEvX.fderiv_eq]
      change (C.alpha j (atlasCoord C.phi (C.Q u a b z) j))
        ((fderiv ℂ (C.phi i j ∘ fun u' => atlasCoord C.phi (C.Q u' a b z) i) u) v) = _
      rw [fderiv_comp u hDiffPhi hDiff1, ContinuousLinearMap.comp_apply, ← hOv.2]
      exact hCon.2.2.2.2 i j _ hOv.1 _
    refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, ?_, ?_, ?_⟩
    · intro v hv
      apply hSkyC.2.2.2.2.1 v
      intro a b z j hj
      rcases ((hWnear'_sub hu.2.2).1 a b z).1 with ⟨i, hi, _⟩
      rw [hKodCoc v a b z (ref i) j (hQ'_coord_eq u hu a b z i hi).1 hj,
        ← hSkyKod_eq u hu v a b z i hi, hv a b z i hi, mul_zero]
    · intro s' hs'
      let s : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a b z j =>
        let i := (((hWnear'_sub hu.2.2).1 a b z).1).choose
        C.c (ref i) j (atlasCoord C.phi (C.Q u a b z) (ref i)) * s' a b z i
      have hs_eq : ∀ a b z i j, AtlasInChart C'.O (C'.Q u a b z) i → AtlasInChart C.O (C.Q u a b z) j →
          s a b z j = C.c (ref i) j (atlasCoord C.phi (C.Q u a b z) (ref i)) * s' a b z i := by
        intro a b z i j hi hj
        dsimp only [s]
        set i0 := (((hWnear'_sub hu.2.2).1 a b z).1).choose
        have hi0 : AtlasInChart C'.O (C'.Q u a b z) i0 := (((hWnear'_sub hu.2.2).1 a b z).1).choose_spec.1
        have hOv' := h3c1a_in_overlap hAt' hi0 hi
        have hEqO := hRef.2.2.2.2.2.2.1 i0 i _ hOv'.1
        have hCoc := hCon.1.2.2 (ref i0) (ref i) j (atlasCoord C.phi (C.Q u a b z) (ref i0))
          (h3c1a_in_overlap hAt (hQ'_coord_eq u hu a b z i0 hi0).1 (hQ'_coord_eq u hu a b z i hi).1).1
          (by rw [(h3c1a_in_overlap hAt (hQ'_coord_eq u hu a b z i0 hi0).1 (hQ'_coord_eq u hu a b z i hi).1).2];
              exact (h3c1a_in_overlap hAt (hQ'_coord_eq u hu a b z i hi).1 hj).1)
        rw [hs'.2.1 a b z i0 i hi0 hi, ← mul_assoc]
        congr 1
        have hcEq : C'.c i0 i (atlasCoord C'.phi (C'.Q u a b z) i0) =
            C.c (ref i0) (ref i) (atlasCoord C.phi (C.Q u a b z) (ref i0)) := by
          change O'.cY i0 i (atlasCoord (opToCalibratedAffine O').phi (C'.Q u a b z) i0) = _
          rw [hEqO.2.1]; exact congrArg (O.cY (ref i0) (ref i)) (hQ'_coord_eq u hu a b z i0 hi0).2.1
        rw [hcEq, ← (h3c1a_in_overlap hAt (hQ'_coord_eq u hu a b z i0 hi0).1 (hQ'_coord_eq u hu a b z i hi).1).2]
        exact hCoc.symm
      have hs_sec : IsSkyLineSection C.O C.phi C.c (C.Q u) 0 0 s := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b j z0 hz0
          rcases ((hWnear'_sub hu.2.2).1 a b z0).1 with ⟨i0, hi0, _⟩
          have hOpenI0 := (h3c1a_atlas_inChart_open hAt' (hQ'_hol a b) (y := (u, z0)) ⟨hu, trivial⟩ hi0)
          have hOpenJ := (h3c1a_atlas_inChart_open hAt (hQ_hol a b) (y := (u, z0)) ⟨hWQCo_sub hu.1.2, trivial⟩ hz0)
          have hEvZ : ∀ᶠ z in 𝓝 z0, AtlasInChart C'.O (C'.Q u a b z) i0 ∧ AtlasInChart C.O (C.Q u a b z) j :=
            ((continuous_const.prodMk continuous_id).continuousAt.eventually hOpenI0.1).and
              ((continuous_const.prodMk continuous_id).continuousAt.eventually hOpenJ.1)
          have hDiffC : DifferentiableAt ℂ (fun z => C.c (ref i0) j (atlasCoord C.phi (C.Q u a b z) (ref i0))) z0 := by
            have hQ1 := h3c1a_atlas_inChart_open hAt (hQ_hol a b) (y := (u, z0)) ⟨hWQCo_sub hu.1.2, trivial⟩
              (hQ'_coord_eq u hu a b z0 i0 hi0).1
            exact ((hCon.1.1 (ref i0) j).differentiableAt ((hAt.2.1 (ref i0) j).1.mem_nhds
              (h3c1a_in_overlap hAt (hQ'_coord_eq u hu a b z0 i0 hi0).1 hz0).1)).comp z0
              (hQ1.2.comp z0 ((differentiableAt_const u).prodMk differentiableAt_id))
          have hDiffS' : DifferentiableAt ℂ (fun z => s' a b z i0) z0 :=
            (hs'.1 a b i0).differentiableAt
              ((continuous_const.prodMk continuous_id).continuousAt.eventually hOpenI0.1)
          have hEqLoc : (fun z => s a b z j) =ᶠ[𝓝 z0]
              (fun z => C.c (ref i0) j (atlasCoord C.phi (C.Q u a b z) (ref i0)) * s' a b z i0) := by
            filter_upwards [hEvZ] with z hz; exact hs_eq a b z i0 j hz.1 hz.2
          exact (hDiffC.mul hDiffS').congr_of_eventuallyEq hEqLoc |>.differentiableWithinAt
        · intro a b z j1 j2 hj1 hj2
          rcases ((hWnear'_sub hu.2.2).1 a b z).1 with ⟨i0, hi0, _⟩
          rw [hs_eq a b z i0 j1 hi0 hj1, hs_eq a b z i0 j2 hi0 hj2, ← mul_assoc]
          congr 1
          have hOv1 := h3c1a_in_overlap hAt (hQ'_coord_eq u hu a b z i0 hi0).1 hj1
          have hOv2 := h3c1a_in_overlap hAt hj1 hj2
          rw [← hOv1.2]
          exact (hCon.1.2.2 (ref i0) j1 j2 _ hOv1.1 (hOv1.2 ▸ hOv2.1)).symm
        · intro b z j hz h1 h2
          rcases ((hWnear'_sub hu.2.2).1 false b z).1 with ⟨i0, hi0, _⟩
          have hP1 : P1P1Same false b z true b (z.1⁻¹, z.2) :=
            ⟨Or.inr ⟨Bool.false_ne_true, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          have hi0' : AtlasInChart C'.O (C'.Q u true b (z.1⁻¹, z.2)) i0 :=
            (h3c1a_same_inChart hAt' (hLoc.1 false b z true b (z.1⁻¹, z.2) hP1)).mp hi0
          have hEqPt : atlasCoord C.phi (C.Q u false b z) (ref i0) =
              atlasCoord C.phi (C.Q u true b (z.1⁻¹, z.2)) (ref i0) :=
            h3c1a_same_coord hAt (hSkyC.1 false b z true b (z.1⁻¹, z.2) hP1)
              (hQ'_coord_eq u hu false b z i0 hi0).1 (hQ'_coord_eq u hu true b (z.1⁻¹, z.2) i0 hi0').1
          rw [hs_eq false b z i0 j hi0 h1, hs_eq true b (z.1⁻¹, z.2) i0 j hi0' h2,
            hs'.2.2.1 b z i0 hz hi0 hi0', hEqPt, zpow_zero, one_mul, one_mul]
        · intro a z j hz h1 h2
          rcases ((hWnear'_sub hu.2.2).1 a false z).1 with ⟨i0, hi0, _⟩
          have hP1 : P1P1Same a false z a true (z.1, z.2⁻¹) :=
            ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz, rfl⟩⟩
          have hi0' : AtlasInChart C'.O (C'.Q u a true (z.1, z.2⁻¹)) i0 :=
            (h3c1a_same_inChart hAt' (hLoc.1 a false z a true (z.1, z.2⁻¹) hP1)).mp hi0
          have hEqPt : atlasCoord C.phi (C.Q u a false z) (ref i0) =
              atlasCoord C.phi (C.Q u a true (z.1, z.2⁻¹)) (ref i0) :=
            h3c1a_same_coord hAt (hSkyC.1 a false z a true (z.1, z.2⁻¹) hP1)
              (hQ'_coord_eq u hu a false z i0 hi0).1 (hQ'_coord_eq u hu a true (z.1, z.2⁻¹) i0 hi0').1
          rw [hs_eq a false z i0 j hi0 h1, hs_eq a true (z.1, z.2⁻¹) i0 j hi0' h2,
            hs'.2.2.2 a z i0 hz hi0 hi0', hEqPt, zpow_zero, one_mul, one_mul]
      rcases hSkyC.2.2.2.2.2.1 s hs_sec with ⟨v, hv⟩
      refine ⟨v, fun a b z i hi => ?_⟩
      have hInC := (hQ'_coord_eq u hu a b z i hi).1
      have hU : atlasCoord C.phi (C.Q u a b z) (ref i) ∈ C.U (ref i) :=
        (hAt.2.1 (ref i) _).2 (hAt.2.2.2.2.1 _ (ref i) hInC)
      rw [hSkyKod_eq u hu v a b z i hi, ← hv a b z (ref i) hInC,
        hs_eq a b z i (ref i) hi hInC, hCon.1.2.1 (ref i) _ hU, one_mul]
    · intro a b z i hi
      rw [(hQ'_coord_ev u hu a b z i hi).1.fderiv_eq]
      exact hSkyC.2.2.2.2.2.2 a b z (ref i) (hQ'_coord_eq u hu a b z i hi).1
  have hLift' : IsCalibratedAffineSkyLift C'.O C'.phi C'.c C'.Q C'.a C'.tau := by
    filter_upwards [hLift, hWcov_nhds] with u hLu hu
    refine ⟨fun a b z i hIn =>
        (hLu.1 a b z (ref i) (hQ'_coord_eq u hu a b z i hIn).1).congr_of_eventuallyEq
          (hQ'_coord_ev u hu a b z i hIn).2,
      fun b z i hz h1 h2 => by
        rw [(hQ'_coord_eq u hu false b z i h1).2.2, (hQ'_coord_eq u hu true b _ i h2).2.2]
        exact hLu.2.1 b z (ref i) hz (hQ'_coord_eq u hu false b z i h1).1 (hQ'_coord_eq u hu true b _ i h2).1,
      fun a z i hz h1 h2 => by
        rw [(hQ'_coord_eq u hu a false z i h1).2.2, (hQ'_coord_eq u hu a true _ i h2).2.2]
        exact hLu.2.2.1 a z (ref i) hz (hQ'_coord_eq u hu a false z i h1).1 (hQ'_coord_eq u hu a true _ i h2).1,
      fun a b z i j hi hj => by
        have hOv := (h3c1a_in_overlap hAt' hi hj).1
        have hEqO := hRef.2.2.2.2.2.2.1 i j _ hOv
        dsimp only [opToCalibratedAffine] at hEqO
        rw [(hQ'_coord_eq u hu a b z i hi).2.2, (hQ'_coord_eq u hu a b z j hj).2.2]
        change C.tau u a b z (ref j) = (O'.cY i j (atlasCoord O'.phiY (C'.Q u a b z) i))⁻¹ *
            C.tau u a b z (ref i) + O'.u1Shift i j (atlasCoord O'.phiY (C'.Q u a b z) i)
        rw [hEqO.2.1, hEqO.2.2]
        change C.tau u a b z (ref j) = (O.cY (ref i) (ref j) (atlasCoord C'.phi (C'.Q u a b z) i))⁻¹ *
            C.tau u a b z (ref i) + O.u1Shift (ref i) (ref j) (atlasCoord C'.phi (C'.Q u a b z) i)
        rw [(hQ'_coord_eq u hu a b z i hi).2.1]
        exact hLu.2.2.2.1 a b z (ref i) (ref j) (hQ'_coord_eq u hu a b z i hi).1 (hQ'_coord_eq u hu a b z j hj).1,
      fun a b z i hi v w hKer hne => by
        rw [(hQ'_coord_ev u hu a b z i hi).1.fderiv_eq] at hKer
        rw [(hQ'_coord_ev u hu a b z i hi).2.fderiv_eq]
        exact hLu.2.2.2.2 a b z (ref i) (hQ'_coord_eq u hu a b z i hi).1 v w hKer hne⟩
  have hProj' : IsCalibratedAffineProjectiveExt C' := by
    obtain ⟨W_p, hWp_nhds, hWp⟩ := hCal.2.2.2.2.2.2.2.2.2.1
    refine ⟨W_p ∩ W_cov, Filter.inter_mem hWp_nhds hWcov_nhds, ?_⟩
    intro a zc ab1 ab2 gamma z e f D Sgr hTG
    dsimp only
    intro u0 hu0 hgu0
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_cov
    have hOD' : IsOpen D' := hTG.2.2.2.1.continuousOn.isOpen_inter_preimage hTG.2.2.1 hWcov_o
    have hu0' : u0 ∈ D' := ⟨hu0, hgu0.2⟩
    have hzcU' : zc ∈ O'.UY a := by
      have hgu0 := hTG.2.2.2.2.2.2 u0 hu0
      rw [← hgu0.2.1]
      exact (hAt'.2.1 a _).2 (hAt'.2.2.2.2.1 _ a hgu0.1)
    have hAlphaEv : C'.alpha a =ᶠ[𝓝 zc] C.alpha (ref a) :=
      Filter.Eventually.mono ((hAt'.1 a).mem_nhds hzcU') fun y hy => hRef.2.2.2.2.2.2.2.1 a y hy
    have hTG_C : IsTangentSkyGraph C.O C.phi C.alpha C.Q (ref a) zc ab1 ab2 gamma z e f D' Sgr := by
      refine ⟨by simpa [hAlphaEv.eq_of_nhds] using hTG.1,
        by simpa [formDeriv, hAlphaEv.fderiv_eq] using hTG.2.1,
        hOD', hTG.2.2.2.1.mono Set.inter_subset_left,
        hTG.2.2.2.2.1.mono Set.inter_subset_left, hTG.2.2.2.2.2.1.mono Set.inter_subset_left, ?_⟩
      intro u hu
      have hgu := hTG.2.2.2.2.2.2 u hu.1
      have hCe := hQ'_coord_eq (gamma u) hu.2 ab1 ab2 (z u) a hgu.1
      have hEq_w : (fun w' => atlasCoord C'.phi (C'.Q (gamma u) ab1 ab2 w') a) =ᶠ[𝓝 (z u)]
          (fun w' => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 w') (ref a)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (hQ'_coord_ev (gamma u) hu.2 ab1 ab2 (z u) a hgu.1).1
      refine ⟨hCe.1, by rw [← hCe.2.1, hgu.2.1], hgu.2.2.1, hgu.2.2.2.1, ?_, ?_⟩
      · intro k; obtain ⟨t, ht⟩ := hgu.2.2.2.2.1 k
        exact ⟨t, by rw [← hEq_w.fderiv_eq]; exact ht⟩
      · intro t; obtain ⟨c, hc⟩ := hgu.2.2.2.2.2 t
        exact ⟨c, by rw [← hEq_w.fderiv_eq]; exact hc⟩
    have hTauD' : ∀ u ∈ D', C'.tau (gamma u) ab1 ab2 (z u) a = C.tau (gamma u) ab1 ab2 (z u) (ref a) :=
      fun u hu => (hQ'_coord_eq (gamma u) hu.2 ab1 ab2 (z u) a (hTG.2.2.2.2.2.2 u hu.1).1).2.2
    have hTauEv : (fun u => C'.tau (gamma u) ab1 ab2 (z u) a) =ᶠ[𝓝 u0]
        (fun u => C.tau (gamma u) ab1 ab2 (z u) (ref a)) :=
      Filter.Eventually.mono (hOD'.mem_nhds hu0') hTauD'
    have hRes := hWp (ref a) zc ab1 ab2 gamma z e f D' Sgr hTG_C u0 hu0' hgu0.1
    refine ⟨hRes.1.congr hTauEv.symm, by rw [hTauEv.deriv_eq]; exact hRes.2.1,
      by dsimp only [scalarSchwarzian]
         rw [hTauEv.deriv_eq, (hTauEv.iteratedDeriv 2).eq_of_nhds, (hTauEv.iteratedDeriv 3).eq_of_nhds]
         exact hRes.2.2.1, ?_⟩
    intro y1 y2 hy1 hy2 hy1_ne hWronsk
    have hTauRes := hRes.2.2.2 y1 y2
      ⟨hOD', hy1.2.1.mono Set.inter_subset_left, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hOD', hy2.2.1.mono Set.inter_subset_left, fun u hu => hy2.2.2 u hu.1⟩
      hy1_ne hWronsk
    rcases hTauRes with ⟨c0, c1, c2, hc1ne, hEvTau⟩
    refine ⟨c0, c1, c2, hc1ne, ?_⟩
    filter_upwards [hEvTau, hOD'.mem_nhds hu0'] with u hu hD'u
    exact ⟨hu.1, by rw [hTauD' u hD'u]; exact hu.2⟩
  refine ⟨hInc', ?_, ?_, hTor', hLift', hCal'0.2.2.2.2.2.1, hCal'0.2.2.2.2.2.2.1,
    hCal'0.2.2.2.2.2.2.2.1, ?_, hProj', ?_⟩
  · intro b z2
    obtain ⟨pi, hpi, hR⟩ := hCal.2.1 b z2
    refine ⟨pi, hpi, fun ab1 z1 a hIn => ?_⟩
    obtain ⟨lam, hlam⟩ := hR ab1 z1 (ref a) (hQ'_coord_eq 0 h0_Wcov ab1 b (z1, z2) a hIn).1
    exact ⟨lam, fun v => by rw [hSkyKod_eq 0 h0_Wcov v ab1 b (z1, z2) a hIn]; exact hlam v⟩
  · intro ab1 z1
    obtain ⟨lam, hlam, hR⟩ := hCal.2.2.1 ab1 z1
    refine ⟨lam, hlam, fun b z2 a hIn => ?_⟩
    obtain ⟨pi, hpi⟩ := hR b z2 (ref a) (hQ'_coord_eq 0 h0_Wcov ab1 b (z1, z2) a hIn).1
    exact ⟨pi, fun v => by rw [hSkyKod_eq 0 h0_Wcov v ab1 b (z1, z2) a hIn]; exact hpi v⟩
  · intro ab1 ab2 z a hIn v w hKer u
    have hEv := hQ'_coord_ev 0 h0_Wcov ab1 ab2 z a hIn
    rw [hEv.1.fderiv_eq] at hKer
    dsimp only [affineVerticalPairing]
    rw [hEv.2.fderiv_eq, hSkyKod_eq 0 h0_Wcov u ab1 ab2 z a hIn]
    exact hCal.2.2.2.2.2.2.2.2.1 ab1 ab2 z (ref a) (hQ'_coord_eq 0 h0_Wcov ab1 ab2 z a hIn).1 v w hKer u
  · intro g hRec'
    apply hCal.2.2.2.2.2.2.2.2.2.2 g
    refine ⟨hRec'.1, ?_⟩
    filter_upwards [hRec'.2, eventually_eventually_nhds.mpr hLift, hWcov_nhds] with x hRx hLx_ev hx
    have hLx := hLx_ev.self_of_nhds
    refine ⟨hRx.1, hRx.2.1, ?_⟩
    intro ab1 ab2 z i hIn v w hKer u
    obtain ⟨a, haIn', _⟩ := ((hWnear'_sub hx.2.2).1 ab1 ab2 z).1
    have haIn : AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) := (hQ'_coord_eq x hx ab1 ab2 z a haIn').1
    let Fa : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (ref a)
    let Fi : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
    have hInA := h3c1a_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hWQCo_sub hx.1.2, trivial⟩ haIn
    have hInI := h3c1a_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hWQCo_sub hx.1.2, trivial⟩ hIn
    have hDiff_a : DifferentiableAt ℂ Fa (x, z) := hInA.2
    have hDiff_i : DifferentiableAt ℂ Fi (x, z) := hInI.2
    have hov_ai := h3c1a_in_overlap hAt haIn hIn
    have hov_ia := h3c1a_in_overlap hAt hIn haIn
    have hFa_eq : Fa =ᶠ[𝓝 (x, z)] (fun y => C.phi i (ref a) (Fi y)) := by
      have hMem := hDiff_i.continuousAt.preimage_mem_nhds ((hAt.2.1 i (ref a)).1.mem_nhds hov_ia.1)
      filter_upwards [hInI.1, hMem] with y hyi hym
      exact (hAt.2.2.2.2.2.2.1 (C.Q y.1 ab1 ab2 y.2).1 i (ref a) (C.Q y.1 ab1 ab2 y.2).2 hyi hym).2.symm
    have hPhi_ia_diff : DifferentiableAt ℂ (C.phi i (ref a)) (Fi (x, z)) :=
      (hAt.2.2.2.1 i (ref a)).differentiableAt ((hAt.2.1 i (ref a)).1.mem_nhds hov_ia.1)
    have hKer_a : fderiv ℂ Fa (x, z) (v, w) = 0 := by
      have hfc := fderiv_comp (x, z) hPhi_ia_diff hDiff_i
      change fderiv ℂ (fun y => C.phi i (ref a) (Fi y)) (x, z) = _ at hfc
      rw [hFa_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply, hKer, map_zero]
    have hEv_a := hQ'_coord_ev x hx ab1 ab2 z a haIn'
    have hKer_a' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0 := by
      rw [hEv_a.1.fderiv_eq]; exact hKer_a
    have hRec_a := hRx.2.2 ab1 ab2 z a haIn' v w hKer_a' u
    have hFi_x_eq : (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) i) =ᶠ[𝓝 x]
        (fun x' => C.phi (ref a) i (atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a))) := by
      have hMem := hDiff_a.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hInA.1,
        (continuous_id.prodMk continuous_const).continuousAt.eventually hMem] with x' hx1 hx2
      exact (hAt.2.2.2.2.2.2.1 (C.Q x' ab1 ab2 z).1 (ref a) i (C.Q x' ab1 ab2 z).2 hx1 hx2).2.symm
    have hDiff_ax : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) x := by
      change DifferentiableAt ℂ (Fa ∘ fun x' => (x', z)) x
      exact hDiff_a.comp x (differentiableAt_id.prodMk (differentiableAt_const z))
    have hPhi_ai_diff : DifferentiableAt ℂ (C.phi (ref a) i) (Fa (x, z)) :=
      (hAt.2.2.2.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
    have hSky_rel : skyKod C.phi C.alpha C.Q x u ab1 ab2 z i =
        C.c (ref a) i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a) := by
      dsimp only [skyKod]
      have hfc := fderiv_comp x hPhi_ai_diff hDiff_ax
      change fderiv ℂ (fun x' => C.phi (ref a) i (atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a))) x = _ at hfc
      rw [hFi_x_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply, ← hov_ai.2, hCon.2.2.2.2 (ref a) i (Fa (x, z)) hov_ai.1]
    have hc_ne : C.c (ref a) i (Fa (x, z)) ≠ 0 := by
      intro h0
      have h1 := hCon.1.2.2 (ref a) i (ref a) (Fa (x, z)) hov_ai.1 (by rw [hov_ai.2]; exact hov_ia.1)
      rw [h0, mul_zero, hCon.1.2.1 (ref a) (Fa (x, z)) ((hAt.2.1 (ref a) i).2 hov_ai.1)] at h1
      exact one_ne_zero h1.symm
    have hLift_ev : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) =ᶠ[𝓝 (x, z)]
        (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹ * C.tau y.1 ab1 ab2 y.2 (ref a) + C.a (ref a) i (Fa y)) := by
      filter_upwards [(continuous_fst.continuousAt (x := (x, z))).eventually hLx_ev, hInA.1, hInI.1] with y hyL hya hyi
      exact hyL.2.2.2.1 ab1 ab2 y.2 (ref a) i hya hyi
    have hc_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) (x, z) :=
      (((hCon.1.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).comp (x, z) hDiff_a).inv hc_ne
    have ha_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.a (ref a) i (Fa y)) (x, z) :=
      ((hTor.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).comp (x, z) hDiff_a
    have htau_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) :=
      hLx.1 ab1 ab2 z (ref a) haIn
    have hdc_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) (x, z) (v, w) = 0 := by
      have h1 : DifferentiableAt ℂ (fun y : P9Pt => (C.c (ref a) i y)⁻¹) (Fa (x, z)) :=
        ((hCon.1.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).inv hc_ne
      change fderiv ℂ ((fun y : P9Pt => (C.c (ref a) i y)⁻¹) ∘ Fa) (x, z) (v, w) = 0
      rw [fderiv_comp (x, z) h1 hDiff_a, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
    have hda_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a (ref a) i (Fa y)) (x, z) (v, w) = 0 := by
      have h1 : DifferentiableAt ℂ (C.a (ref a) i) (Fa (x, z)) :=
        (hTor.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
      change fderiv ℂ (C.a (ref a) i ∘ Fa) (x, z) (v, w) = 0
      rw [fderiv_comp (x, z) h1 hDiff_a, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
    have hTau_rel : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) =
        (C.c (ref a) i (Fa (x, z)))⁻¹ *
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) := by
      have hfd := ((hc_diff.hasFDerivAt.mul htau_diff.hasFDerivAt).add ha_diff.hasFDerivAt).fderiv
      rw [hLift_ev.fderiv_eq]
      change (fderiv ℂ (((fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) *
          fun y => C.tau y.1 ab1 ab2 y.2 (ref a)) + fun y => C.a (ref a) i (Fa y)) (x, z)) (v, w) = _
      rw [hfd]; simp only [add_apply, smul_apply, smul_eq_mul, hdc_zero, hda_zero]; ring
    rw [hRec_a]; dsimp only [affineVerticalPairing]
    rw [hTau_rel, hSky_rel, hSkyKod_eq x hx u ab1 ab2 z a haIn', hEv_a.2.fderiv_eq]
    field_simp [hc_ne]

private lemma h3c1a_reindex_op {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hFan : AnalyticAt ℂ F 0)
    (hCal : IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O)))
    {Wph Wmod Wmar : Set MPt}
    (hWph : IsOpen Wph ∧ F 0 ∈ Wph ∧ ∀ x ∈ Wph, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l))
    (hWmod : IsOpen Wmod ∧ F 0 ∈ Wmod ∧
      (∀ x ∈ Wmod, OpIsLocallyStandardModuleAtV2 O x) ∧
      (∀ i, ∀ x ∈ Wmod, ∀ pt ∈ O.modDom x i, AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
        O.rootTrans i j x ab1 ab2 p ≠ 0 ∧ (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
        O.totalCanonCocycle i j x ab1 ab2 p = O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ, AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
        O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
      (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
        O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
        O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p = O.rootSquareId i k x ab1 ab2 p) ∧
      (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ Wmod →
        (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
        AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
        O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
        O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
      (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) Wmod ∧ ∀ x ∈ Wmod, O.baseCanonFactor i j x ≠ 0) ∧
      (∀ i, ∀ x ∈ Wmod, O.baseCanonFactor i i x = 1) ∧
      (∀ i j k, ∀ x ∈ Wmod, O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
      (∀ x ∈ Wmod, f1IsConeLocalSystem (O.coneLocSys x)) ∧
      (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J, AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) Wmod) ∧
      AnalyticOnNhd ℂ O.coneFrame Wmod ∧ (∀ x ∈ Wmod, O.coneFrame x ≠ 0) ∧
      (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        (∀ x ∈ Wmod, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
        (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) Wmod) ∧
        ∀ x ∈ Wmod, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x))
    (hWmar : IsOpen Wmar ∧ F 0 ∈ Wmar ∧ ∃ rLo rHi fLo fHi : ℝ,
      0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧
      (∀ x ∈ Wmar, fLo ≤ ‖O.coneFrame x‖ ∧ ‖O.coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmar, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        rLo ≤ ‖O.rootTrans i j x ab1 ab2 p‖ ∧ ‖O.rootTrans i j x ab1 ab2 p‖ ≤ rHi)) :
    IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0 := by
  obtain ⟨Wfan, hWfan_sub, hWfan_o, h0_Wfan⟩ := _root_.mem_nhds_iff.mp hFan.eventually_analyticAt
  have hFcont : ContinuousOn F Wfan := fun x hx => (hWfan_sub hx).continuousAt.continuousWithinAt
  let W1 : Set MPt := Wfan ∩ F ⁻¹' Wph
  have hW1_o : IsOpen W1 := hFcont.isOpen_inter_preimage hWfan_o hWph.1
  have h0_W1 : (0 : MPt) ∈ W1 := ⟨h0_Wfan, hWph.2.1⟩
  let W2 : Set MPt := Wfan ∩ F ⁻¹' Wmod
  have hW2_o : IsOpen W2 := hFcont.isOpen_inter_preimage hWfan_o hWmod.1
  have h0_W2 : (0 : MPt) ∈ W2 := ⟨h0_Wfan, hWmod.2.1⟩
  let W3 : Set MPt := Wfan ∩ F ⁻¹' Wmar
  have hW3_o : IsOpen W3 := hFcont.isOpen_inter_preimage hWfan_o hWmar.1
  have h0_W3 : (0 : MPt) ∈ W3 := ⟨h0_Wfan, hWmar.2.1⟩
  rcases hWmod.2.2 with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    ⟨hCone, hCone1, hCone2, hCone3⟩⟩
  rcases hWmar.2.2 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
  have hInd : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O F) := by
    refine ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1,
      ⟨W1, hW1_o.mem_nhds h0_W1, hW1_o, fun x hx => hWph.2.2 (F x) hx.2⟩,
      hO.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1,
      hCal, ?_, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨W3, hW3_o.mem_nhds h0_W3, rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => hMf (F x) hx.2, fun i j a b x hx => hMr i j a b (F x) hx.2⟩⟩
    refine ⟨W2, hW2_o.mem_nhds h0_W2, hW2_o,
      fun x hx => hm1 (F x) hx.2,
      fun i x hx pt hpt =>
        AnalyticAt.comp (g := fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2)
          (f := fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (hm2 i (F x) hx.2 pt hpt)
          (((show AnalyticAt ℂ F x from hWfan_sub hx.1).comp analyticAt_fst).prod analyticAt_snd),
      fun i j a b x hx p h1 h2 =>
        let h := hm3 i j a b (F x) hx.2 p h1 h2
        ⟨AnalyticAt.comp (g := fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 a b xp.2)
          (f := fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) h.1
          (((show AnalyticAt ℂ F x from hWfan_sub hx.1).comp analyticAt_fst).prod analyticAt_snd), h.2⟩,
      fun i a b x hx p h1 => hm4 i a b (F x) hx.2 p h1,
      fun i j k a b x hx p h1 h2 h3 => hm5 i j k a b (F x) hx.2 p h1 h2 h3,
      fun i j x σ τ p hx => hm6 i j (F x) σ τ p hx.2,
      fun i j => ⟨fun x hx => ((hm7 i j).1 (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => (hm7 i j).2 (F x) hx.2⟩,
      fun i x hx => hm8 i (F x) hx.2,
      fun i j k x hx => hm9 i j k (F x) hx.2,
      fun x hx => hm10 (F x) hx.2,
      fun I J q hq x hx => (hm11 I J q hq (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => (hm12 (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => hm13 (F x) hx.2,
      ⟨fun x => hCone (F x), fun x hx => hCone1 (F x) hx.2,
        fun I q hq x hx => (hCone2 I q hq (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => hCone3 (F x) hx.2⟩⟩
  rcases hCal.1.2.2.1 with ⟨Whol, hWhol_mem, hWhol⟩
  rcases _root_.mem_nhds_iff.mp hWhol_mem with ⟨W4, hW4_sub, hW4_o, h0_W4⟩
  rcases _root_.mem_nhds_iff.mp hCal.1.2.2.2 with ⟨W5, hW5_sub, hW5_o, h0_W5⟩
  let Wloc : Set MPt := W1 ∩ W2 ∩ W4 ∩ W5
  have hWloc_o : IsOpen Wloc := ((hW1_o.inter hW2_o).inter hW4_o).inter hW5_o
  have h0_Wloc : (0 : MPt) ∈ Wloc := ⟨⟨⟨h0_W1, h0_W2⟩, h0_W4⟩, h0_W5⟩
  refine ⟨hInd, Wloc, hWloc_o.mem_nhds h0_Wloc, hWloc_o,
    fun a b y hy => hWhol a b y ⟨hW4_sub hy.1.1.2, hy.2⟩,
    fun x hx => ⟨hW5_sub hx.2, hWph.2.2 (F x) hx.1.1.1.2, hm1 (F x) hx.1.1.2.2⟩⟩

/-! ### Section 3: Clauses (1) and (2) Assembly -/

private lemma h3c1a_clause1 {Λ : ℂ} {ι : Type} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    ∃ W_re : Set MPt,
      IsOpen W_re ∧ (0 : MPt) ∈ W_re ∧
      (∀ x ∈ W_re, h4HasLocalSkyModuleDataV1 O x ∧ h4MovingAffineClockAtV1 O x) ∧
      (∀ (F : MPt → MPt),
        AnalyticAt ℂ F 0 → F 0 ∈ W_re →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O)) →
        IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O F) ∧
        h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0) ∧
      (∀ {κ : Type} [Fintype κ] (O' : IndependentOperatorTuple κ) (ref : κ → ι) (F : MPt → MPt),
        IsIndependentOperatorObjectV2 Λ O' →
        IsOpFiniteRefinementV2 O O' ref →
        AnalyticAt ℂ F 0 → F 0 ∈ W_re →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O)) →
        h4HasLocalSkyModuleDataV1 O' (F 0) →
        h4IsOpRefinementNear O O' ref (F 0) →
        IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O' F) ∧
        h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O' F) 0) := by
  have hCal := h3c1a_cal hO
  rcases hCal.1.2.2.1 with ⟨W_hol, hWholN, hHol⟩
  rcases _root_.mem_nhds_iff.mp hWholN with ⟨U_hol, hUholSub, hUholO, h0Uhol⟩
  rcases _root_.mem_nhds_iff.mp hCal.1.2.2.2 with ⟨U_sky, hUskySub, hUskyO, h0Usky⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W_ph, hWphN, hWphO, hPh⟩
  rcases h3c1a_locMod hO with ⟨W_mod, hWmodN, hWmodO, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hCone⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨W_mar0, hWmar0N, hMar0⟩
  rcases _root_.mem_nhds_iff.mp hWmar0N with ⟨W_mar, hWmarSub, hWmarO, h0Wmar⟩
  rcases _root_.mem_nhds_iff.mp hCal.2.2.2.2.1 with ⟨U_clk, hUclkSub, hUclkO, h0Uclk⟩
  let W_re : Set MPt := U_hol ∩ U_sky ∩ W_ph ∩ W_mod ∩ W_mar ∩ U_clk
  have hWreO : IsOpen W_re := ((((hUholO.inter hUskyO).inter hWphO).inter hWmodO).inter hWmarO).inter hUclkO
  have h0Wre : (0 : MPt) ∈ W_re := ⟨⟨⟨⟨⟨h0Uhol, h0Usky⟩, mem_of_mem_nhds hWphN⟩, mem_of_mem_nhds hWmodN⟩, h0Wmar⟩, h0Uclk⟩
  refine ⟨W_re, hWreO, h0Wre, fun x hx => ⟨⟨W_re, hWreO.mem_nhds hx, hWreO,
      fun a b y hy => hHol a b y ⟨hUholSub hy.1.1.1.1.1.1, hy.2⟩,
      fun u hu => ⟨hUskySub hu.1.1.1.1.2, hPh u hu.1.1.1.2, hm1 u hu.1.1.2⟩⟩,
    (hUclkSub hx.2).2.2.2.1⟩, ?_, ?_⟩
  · intro F hFan hF0 hCalF
    rcases hMar0 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
    exact h3c1a_reindex_op hO hFan hCalF ⟨hWphO, hF0.1.1.1.2, hPh⟩
      ⟨hWmodO, hF0.1.1.2, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hCone⟩
      ⟨hWmarO, hF0.1.2, rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => hMf x (hWmarSub hx), fun i j a b x hx => hMr i j a b x (hWmarSub hx)⟩
  · intro κ _ O' ref F hO' hRef hFan hF0 hCalF hLoc' hNear'
    have hCalF' := h3c1a_ref_cal_pullback hO hO' hRef hFan hCalF hLoc' hNear'
    rcases hLoc' with ⟨Wloc', hWloc'N, hWloc'O, _, hLocAt'⟩
    rcases _root_.mem_nhds_iff.mp hNear' with ⟨Wnear', hWnear'Sub, hWnear'O, hF0Wnear'⟩
    let W' : Set MPt := Wloc' ∩ Wnear' ∩ W_mod ∩ W_mar
    have hW'O : IsOpen W' := ((hWloc'O.inter hWnear'O).inter hWmodO).inter hWmarO
    have hF0W' : F 0 ∈ W' := ⟨⟨⟨mem_of_mem_nhds hWloc'N, hF0Wnear'⟩, hF0.1.1.2⟩, hF0.1.2⟩
    have hAtO := h3c1a_at hO
    have hInO : ∀ x ∈ W', ∀ a b z i, AtlasInChart O'.OY (O'.Q x a b z) i → AtlasInChart O.OY (O.Q x a b z) (ref i) :=
      fun x hx a b z i hi => (h3c1a_same_symm hAtO (((hWnear'Sub hx.1.1.2).1 a b z).2 i hi).1).1
    have hRefTail := hRef.2.2.2.2.2.2.2.2.2.2.2.2
    have hRT_eq : ∀ i j, O'.rootTrans i j = O.rootTrans (ref i) (ref j) := fun i j => by
      funext x a b p; exact hRefTail.1 i j x a b p
    have hRS_eq : ∀ i j, O'.rootSquareId i j = O.rootSquareId (ref i) (ref j) := fun i j => by
      funext x a b p; exact hRefTail.2.1 i j x a b p
    have hBF_eq : ∀ i j, O'.baseCanonFactor i j = O.baseCanonFactor (ref i) (ref j) := fun i j => by
      funext x; exact hRefTail.2.2.1 i j x
    have hTC_eq : ∀ i j, O'.totalCanonCocycle i j = O.totalCanonCocycle (ref i) (ref j) := fun i j => by
      funext x a b p; exact hRefTail.2.2.2.1 i j x a b p
    have hCL_eq : O'.coneLocSys = O.coneLocSys := hRefTail.2.2.2.2.2.2.1
    have hCF_eq : O'.coneFrame = O.coneFrame := hRefTail.2.2.2.2.2.2.2
    rcases hMar0 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
    refine h3c1a_reindex_op hO' hFan hCalF' ⟨hW'O, hF0W', fun x hx => (hLocAt' x hx.1.1.1).2.1⟩
      ⟨hW'O, hF0W', fun x hx => (hLocAt' x hx.1.1.1).2.2,
        fun i x hx pt hpt => by
          have hSkyEq : (fun xq : MPt × (ℂ × ℂ) => O'.skyFrame xq.1 i xq.2) =ᶠ[𝓝 (x, pt.1)]
              (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 (ref i) xq.2) := by
            filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hWnear'O.mem_nhds hx.1.1.2)] with xq hxq
            exact (hWnear'Sub hxq).2.2.2.2.2 i xq.2
          exact (hm2 (ref i) x hx.1.2 pt ((hWnear'Sub hx.1.1.2).2.2.1 i hpt)).congr hSkyEq.symm,
        fun i j a b x hx p h1 h2 => by
          simp only [hRT_eq, hRS_eq, hTC_eq, hBF_eq]
          exact hm3 (ref i) (ref j) a b x hx.1.2 p (hInO x hx a b p i h1) (hInO x hx a b p j h2),
        fun i a b x hx p h1 => by
          simp only [hRT_eq, hRS_eq]; exact hm4 (ref i) a b x hx.1.2 p (hInO x hx a b p i h1),
        fun i j k a b x hx p h1 h2 h3 => by
          simp only [hRT_eq, hRS_eq]
          exact hm5 (ref i) (ref j) (ref k) a b x hx.1.2 p (hInO x hx a b p i h1) (hInO x hx a b p j h2) (hInO x hx a b p k h3),
        fun i j x σ τ p hx h1 h2 h3 h4 => by
          simp only [hRT_eq, hRS_eq]
          exact hm6 (ref i) (ref j) x σ τ p hx.1.2 h1 h2 (hInO x hx σ.1 σ.2 p i h3) (hInO x hx σ.1 σ.2 p j h4),
        fun i j => ⟨fun x hx => by simp only [hBF_eq]; exact (hm7 (ref i) (ref j)).1 x hx.1.2,
          fun x hx => by simp only [hBF_eq]; exact (hm7 (ref i) (ref j)).2 x hx.1.2⟩,
        fun i x hx => by simp only [hBF_eq]; exact hm8 (ref i) x hx.1.2,
        fun i j k x hx => by simp only [hBF_eq]; exact hm9 (ref i) (ref j) (ref k) x hx.1.2,
        fun x hx => by rw [hCL_eq]; exact hm10 x hx.1.2,
        fun I J q hq x hx => by simp only [hCL_eq]; exact hm11 I J q hq x hx.1.2,
        fun x hx => by rw [hCF_eq]; exact hm12 x hx.1.2,
        fun x hx => by rw [hCF_eq]; exact hm13 x hx.1.2,
        let ⟨hC, hC1, hC2, hC3⟩ := hCone
        ⟨hC, fun x hx => by rw [hCL_eq]; exact hC1 x hx.1.2,
          fun I q hq x hx => hC2 I q hq x hx.1.2,
          fun x hx => by rw [hCF_eq]; exact hC3 x hx.1.2⟩⟩
      ⟨hW'O, hF0W', rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => by rw [hCF_eq]; exact hMf x (hWmarSub hx.2),
        fun i j a b x hx p hp1 hp2 h1 h2 => by
          rw [hRT_eq]; exact hMr (ref i) (ref j) a b x (hWmarSub hx.2) p hp1 hp2 (hInO x hx a b p i h1) (hInO x hx a b p j h2)⟩

private lemma h3c1a_ref_near_open {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧ ∀ x ∈ W, h4IsOpRefinementNear O O' ref x := by
  have hEv : ∀ᶠ x in 𝓝 (0 : MPt),
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧
          AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
          O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a))) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
        (∀ a b : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b)) ∧
      (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) := by
    filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  rcases _root_.mem_nhds_iff.mp hEv with ⟨W, hWsub, hWO, h0W⟩
  exact ⟨W, hWO, h0W, fun x hx => Filter.mem_of_superset (hWO.mem_nhds hx) hWsub⟩

theorem S_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1_v1 :
    T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1 := by
  refine ⟨fun O hO => h3c1a_clause1 O hO, ?_⟩
  intro Λ ι₁ ι₂ α₀ β₀ _ _ O₁ O₂ h g oldS oldT L _ _ hhb hL
  rcases hL with ⟨hSrcInd, hTgtInd, hSrcRef, hTgtRef, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCtoBase, _, hCtoCmp, _, _, _, _, _, hTo0, _, hCtoRoot, _⟩
  have hCtoId : L.cTo.affHom.base = id := hCtoBase.trans hhb
  rcases h3c1a_clause1 L.srcObj hSrcInd with ⟨W_sre, hWsreO, h0Wsre, hWsreLoc, hWsreId, hWsreRef⟩
  rcases h3c1a_clause1 L.tgtObj hTgtInd with ⟨W_tre, hWtreO, h0Wtre, hWtreLoc, _, _⟩
  rcases h3c1a_ref_near_open hSrcRef with ⟨W_sn, hWsnO, h0Wsn, hWsn⟩
  rcases h3c1a_ref_near_open hTgtRef with ⟨W_tn, hWtnO, h0Wtn, hWtn⟩
  rcases h3c1a_chartsCoverSky_open_near hSrcInd (hWsreLoc 0 h0Wsre).1 hCtoCmp.2.2.2.1.1 hCtoRoot.2.2.1 with
    ⟨W_sc, hWscN, hWscO, hWsc⟩
  rcases h3c1a_chartsCoverSky_open_near hTgtInd (hWtreLoc 0 h0Wtre).1 hCtoCmp.2.2.2.2.1.1
      (fun a b z j hj => by have h1 := (hCtoRoot.2.2.2.1 a b z j (by rwa [hTo0])).1; rwa [hTo0] at h1) with
    ⟨W_tc, hWtcN, hWtcO, hWtc⟩
  rcases _root_.mem_nhds_iff.mp hCtoCmp.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨W_sky, hWskySub, hWskyO, h0Wsky⟩
  rcases hCtoRoot.2.2.2.2.2.2.2.2.2.1 with ⟨hF_L, hFL_ev⟩
  rcases _root_.mem_nhds_iff.mp hFL_ev with ⟨W_cone, hWconeSub, hWconeO, h0Wcone⟩
  let W_L : Set MPt := W_sre ∩ W_tre ∩ W_sn ∩ W_tn ∩ W_sc ∩ W_tc ∩ W_sky ∩ W_cone
  have hWLO : IsOpen W_L := ((((((hWsreO.inter hWtreO).inter hWsnO).inter hWtnO).inter hWscO).inter hWtcO).inter hWskyO).inter hWconeO
  have h0WL : (0 : MPt) ∈ W_L :=
    ⟨⟨⟨⟨⟨⟨⟨h0Wsre, h0Wtre⟩, h0Wsn⟩, h0Wtn⟩, mem_of_mem_nhds hWscN⟩, mem_of_mem_nhds hWtcN⟩, h0Wsky⟩, h0Wcone⟩
  refine ⟨W_L, hF_L, hWLO, h0WL, fun x hx => ?_,
    fun F hFan hF0 hCalF => hWsreId F hFan hF0.1.1.1.1.1.1.1 hCalF,
    fun Q' r2 F hQ' hRef hFan hF0 hCalF hLoc' hNear' => hWsreRef Q' r2 F hQ' hRef hFan hF0.1.1.1.1.1.1.1 hCalF hLoc' hNear'⟩
  have hConeX : L.srcObj.coneFrame x ≠ 0 ∧ L.tgtObj.coneFrame x ≠ 0 ∧
      f1IsConeLocalSystemIso (L.tgtObj.coneLocSys x) (L.srcObj.coneLocSys x) (hF_L x) ∧
      hF_L x ((false, false), false) f1CalibratedConePt * L.srcObj.coneFrame x = L.tgtObj.coneFrame x := by
    have h := hWconeSub hx.2
    rw [hCtoId] at h
    exact h
  exact ⟨(hWsreLoc x hx.1.1.1.1.1.1.1).1, hWsn x hx.1.1.1.1.1.2,
    (hWtreLoc x hx.1.1.1.1.1.1.2).1, hWtn x hx.1.1.1.1.2,
    (hWtreLoc x hx.1.1.1.1.1.1.2).2,
    (hWsc x hx.1.1.1.2).1, (hWsc x hx.1.1.1.2).2,
    (hWtc x hx.1.1.2).1, (hWtc x hx.1.1.2).2,
    hWskySub hx.1.2, hConeX.1, hConeX.2.1, hConeX.2.2.1, hConeX.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
