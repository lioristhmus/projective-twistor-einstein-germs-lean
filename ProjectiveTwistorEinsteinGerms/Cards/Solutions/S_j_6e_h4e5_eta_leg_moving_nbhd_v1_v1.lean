module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e5_eta_leg_moving_nbhd_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h4e5_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4e5_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4e5_cal hO).1.1

private lemma h4e5_locMod {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4e5_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4e5_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h4e5_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h := h4e5_same_trans hA (h4e5_same_symm hA (show AtlasSame O φ p (i, atlasCoord φ p i) from ⟨hi, rfl⟩))
    (show AtlasSame O φ p (j, atlasCoord φ p j) from ⟨hj, rfl⟩)
  exact ⟨h.1, h.2⟩

private lemma h4e5_same_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (h : AtlasSame O φ p q) : AtlasInChart O p i ↔ AtlasInChart O q i :=
  ⟨fun hp => (h4e5_same_trans hA (h4e5_same_symm hA h)
      (show AtlasSame O φ p (i, atlasCoord φ p i) from ⟨hp, rfl⟩)).1,
   fun hq => (h4e5_same_trans hA h
      (show AtlasSame O φ q (i, atlasCoord φ q i) from ⟨hq, rfl⟩)).1⟩

private lemma h4e5_same_coord {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (h : AtlasSame O φ p q) (hp : AtlasInChart O p i) (_hq : AtlasInChart O q i) :
    atlasCoord φ p i = atlasCoord φ q i :=
  (h4e5_same_trans hA (h4e5_same_symm hA h)
    (show AtlasSame O φ p (i, atlasCoord φ p i) from ⟨hp, rfl⟩)).2.symm

private lemma h4e5_atlas_inChart_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {D : Set E} {f : E → ι × P9Pt} {y : E} {i : ι}
    (hA : IsHoloAtlas 5 U O φ) (hHol : IsAtlasHolOn O φ D f) (hy : y ∈ D) (hIn : AtlasInChart O (f y) i) :
    (∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') i) ∧
      DifferentiableAt ℂ (fun y' => atlasCoord φ (f y') i) y := by
  rcases hHol y hy with ⟨k, hkEv, hkD⟩
  have hov := h4e5_in_overlap hA hkEv.self_of_nhds hIn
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

private lemma h4e5_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases he : σ.1 = τ.1
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
  · by_cases he : σ.2 = τ.2
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩

private lemma h4e5_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩ <;> simp [p1p1Coord, p1FactorCoord, *]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩ <;> simp [p1p1Coord, p1FactorCoord, *]

private lemma h4e5_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {q1 q2 q3 : ℂ × ℂ}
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

private lemma h4e5_p1_disk (c : Bool) (u : ℂ) :
    ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hu : ‖u‖ ≤ 1
  · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
  · push Not at hu
    have hnz : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
    exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hu.le⟩

private lemma h4e5_chartsCoverSky_open_near {Lam : ℂ} {ι : Type}
    {O : IndependentOperatorTuple ι} {x0 : MPt} {V : ι → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLoc : h4HasLocalSkyModuleDataV1 O x0)
    (hVo : ∀ i, IsOpen (V i) ∧ V i ⊆ O.UY i)
    (hCov0 : ∀ ab1 ab2 z i, AtlasInChart O.OY (O.Q x0 ab1 ab2 z) i →
      atlasCoord O.phiY (O.Q x0 ab1 ab2 z) i ∈ V i) :
    ∃ W ∈ 𝓝 x0, IsOpen W ∧ ∀ x ∈ W,
      h4c2c_chartsCoverSky O x id V ∧
      IsAtlasNbhd O.UY O.OY O.phiY V {p | ∃ a b z, p = O.Q x a b z} := by
  have hAt := h4e5_at hO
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
      have hkj := h4e5_in_overlap hAt hkEv.self_of_nhds hjIn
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
          h4e5_same_trans hAt (q := (k, atlasCoord O.phiY (O.Q p.1 τ.1 τ.2 (p1p1Coord (a, b) τ p.2)) k))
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
      obtain ⟨a1, w1, hp1, hw1⟩ := h4e5_p1_disk a z.1
      obtain ⟨b1, w2, hp2, hw2⟩ := h4e5_p1_disk b z.2
      obtain ⟨j, h1, h2, hIn, hV⟩ := hKc a1 b1 (w1, w2) ⟨hw1, hw2⟩
      have hSame := h4e5_p1p1Same_trans ⟨hp1, hp2⟩ (h4e5_p1p1Same_of_coord (σ := (a1, b1)) (τ := O.modPatch j) h1 h2)
      obtain ⟨hc1, hc2, hEq⟩ := h4e5_p1p1Coord_of_same hSame
      rw [Prod.mk.eta] at hEq
      exact ⟨j, hc1, hc2, by simpa only [id_eq, hEq] using hIn, by simpa only [id_eq, hEq] using hV⟩
    refine ⟨hCov, hVo, ?_⟩
    rintro _ ⟨a, b, z, rfl⟩
    obtain ⟨j, h1, h2, hIn, hV⟩ := hCov a b z
    have hSame := hSkyx.1 a b z (O.modPatch j).1 (O.modPatch j).2
      (p1p1Coord (a, b) (O.modPatch j) z) (h4e5_p1p1Same_of_coord (σ := (a, b)) (τ := O.modPatch j) h1 h2)
    exact ⟨(j, atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2
      (p1p1Coord (a, b) (O.modPatch j) z)) j), h4e5_same_trans hAt hSame ⟨hIn, rfl⟩, hV⟩
  rcases _root_.mem_nhds_iff.mp hEv with ⟨W, hWsub, hWo, hx0W⟩
  exact ⟨W, hWo.mem_nhds hx0W, hWo, fun x hx => hWsub hx⟩

private lemma h4e5_ref_near_open {ι κ : Type} [Fintype κ]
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

theorem S_j_6e_h4e5_eta_leg_moving_nbhd_v1_v1
    (hh3c1a : T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1) :
    T_j_6e_h4e5_eta_leg_moving_nbhd_v1 := by
  intro Λ ι₁ ι₂ α₀ β₀ _ _ O₁ O₂ h g oldS oldT L _ _ hL
  rcases hL with ⟨hSrcInd, hTgtInd, hSrcRef, hTgtRef, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCtoCmp, _, _, _, _, _, hTo0, _, hCtoRoot, _⟩
  rcases hh3c1a.1 L.srcObj hSrcInd with ⟨W_sre, hWsreO, h0Wsre, hWsreLoc, hWsreId, hWsreRef⟩
  rcases hh3c1a.1 L.tgtObj hTgtInd with ⟨W_tre, hWtreO, h0Wtre, hWtreLoc, _, _⟩
  rcases h4e5_ref_near_open hSrcRef with ⟨W_sn, hWsnO, h0Wsn, hWsn⟩
  rcases h4e5_ref_near_open hTgtRef with ⟨W_tn, hWtnO, h0Wtn, hWtn⟩
  rcases h4e5_chartsCoverSky_open_near hSrcInd (hWsreLoc 0 h0Wsre).1 hCtoCmp.2.2.2.1.1 hCtoRoot.2.2.1 with
    ⟨W_sc, hWscN, hWscO, hWsc⟩
  rcases h4e5_chartsCoverSky_open_near hTgtInd (hWtreLoc 0 h0Wtre).1 hCtoCmp.2.2.2.2.1.1
      (fun a b z j hj => by have h1 := (hCtoRoot.2.2.2.1 a b z j (by rwa [hTo0])).1; rwa [hTo0] at h1) with
    ⟨W_tc, hWtcN, hWtcO, hWtc⟩
  have h0Wtc : (0 : MPt) ∈ W_tc := mem_of_mem_nhds hWtcN
  rcases _root_.mem_nhds_iff.mp hCtoCmp.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨W_sky, hWskySub, hWskyO, h0Wsky⟩
  rcases hCtoRoot.2.2.2.2.2.2.2.2.2.1 with ⟨hF_L, hFL_ev⟩
  rcases _root_.mem_nhds_iff.mp hFL_ev with ⟨W_cone, hWconeSub, hWconeO, h0Wcone⟩
  let T : Set MPt := W_tre ∩ W_tn ∩ W_tc
  have hTN : L.cTo.affHom.base ⁻¹' T ∈ 𝓝 (0 : MPt) :=
    hCtoCmp.1.continuousAt.preimage_mem_nhds
      (by rw [hCtoCmp.2.1]; exact ((hWtreO.inter hWtnO).inter hWtcO).mem_nhds ⟨⟨h0Wtre, h0Wtn⟩, h0Wtc⟩)
  rcases _root_.mem_nhds_iff.mp hTN with ⟨W_b, hWbSub, hWbO, h0Wb⟩
  let W_L : Set MPt := W_sre ∩ W_sn ∩ W_sc ∩ W_sky ∩ W_cone ∩ W_b
  have hWLO : IsOpen W_L := ((((hWsreO.inter hWsnO).inter hWscO).inter hWskyO).inter hWconeO).inter hWbO
  have h0WL : (0 : MPt) ∈ W_L :=
    ⟨⟨⟨⟨⟨h0Wsre, h0Wsn⟩, mem_of_mem_nhds hWscN⟩, h0Wsky⟩, h0Wcone⟩, h0Wb⟩
  refine ⟨W_L, hF_L, hWLO, h0WL, fun x hx => ?_,
    fun F hFan hF0 hCalF => hWsreId F hFan hF0.1.1.1.1.1 hCalF,
    fun Q' r2 F hQ' hRef hFan hF0 hCalF hLoc' hNear' => hWsreRef Q' r2 F hQ' hRef hFan hF0.1.1.1.1.1 hCalF hLoc' hNear'⟩
  have hT : L.cTo.affHom.base x ∈ T := hWbSub hx.2
  have hConeX := hWconeSub hx.1.2
  exact ⟨(hWsreLoc x hx.1.1.1.1.1).1, (hWsreLoc x hx.1.1.1.1.1).2, hWsn x hx.1.1.1.1.2,
    (hWtreLoc _ hT.1.1).1, hWtn _ hT.1.2, (hWtreLoc _ hT.1.1).2,
    (hWsc x hx.1.1.1.2).1, (hWsc x hx.1.1.1.2).2,
    (hWtc _ hT.2).1, (hWtc _ hT.2).2,
    hWskySub hx.1.1.2, hConeX.1, hConeX.2.1, hConeX.2.2.1, hConeX.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
