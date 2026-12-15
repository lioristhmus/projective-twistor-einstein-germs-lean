module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Sky, Root Transport, and Gluing Utilities -/

private lemma h3c1b_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c1b_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3c1b_cal hO).1.1

private lemma h3c1b_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3c1b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3c1b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3c1b_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x :=
  (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).2.2

private lemma h3c1b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {r : κ → ι}
    (hR : IsOpFiniteRefinementV2 O O' r) : h4IsOpRefinementNear O O' r 0 := by
  filter_upwards [hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3c1b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3c1b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3c1b_same_in_chart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (hS : AtlasSame O phi p q) {j : ι} (hIn : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord phi p j = atlasCoord phi q j := by
  have hT := h3c1b_same_trans hA hS (⟨hIn, rfl⟩ : AtlasSame O phi q (j, atlasCoord phi q j))
  exact ⟨hT.1, hT.2⟩

private lemma h3c1b_p1 (a b : Bool × Bool) (z : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → z.1 ≠ 0) (h2 : a.2 ≠ b.2 → z.2 ≠ 0) :
    P1P1Same a.1 a.2 z b.1 b.2 (p1p1Coord a b z) := by
  constructor
  · by_cases h : a.1 = b.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : a.2 = b.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h3c1b_cinv (a b : Bool × Bool) (z : ℂ × ℂ) :
    p1p1Coord b a (p1p1Coord a b z) = z := by
  ext <;> dsimp [p1p1Coord, p1FactorCoord]
  · by_cases h : a.1 = b.1
    · simp [h]
    · simp [h, Ne.symm h]
  · by_cases h : a.2 = b.2
    · simp [h]
    · simp [h, Ne.symm h]

private lemma h3c1b_cne (σ τ : Bool × Bool) (z : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    (τ.1 ≠ σ.1 → (p1p1Coord σ τ z).1 ≠ 0) ∧ (τ.2 ≠ σ.2 → (p1p1Coord σ τ z).2 ≠ 0) :=
  ⟨fun h => by simpa [p1p1Coord, p1FactorCoord, Ne.symm h] using inv_ne_zero (h1 (Ne.symm h)),
   fun h => by simpa [p1p1Coord, p1FactorCoord, Ne.symm h] using inv_ne_zero (h2 (Ne.symm h))⟩

private lemma h3c1b_phs (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun k => ?_); fin_cases k <;> simp [f1ContactToPhase] <;> ring

private lemma h3c1b_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) := by
  have hC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun k => by fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  exact (hV.preimage hC).inter (isOpen_ne.preimage continuous_snd)

private lemma h3c1b_scale_ov {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    (i j : ι) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ opModDomOv O x i j) (c : ℂ) (hc : c ≠ 0) :
    (p.1, c * p.2) ∈ opModDomOv O x i j := by
  have hMod := h3c1b_modAt hSky
  refine ⟨((hMod.1 i).2 p hp.1).2 c hc, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_,
    ((hMod.1 j).2 _ hp.2.2.2.2.2.2).2 c hc⟩
  rw [← h3c1b_phs]; exact (hO.1.2.1 i j).2.1 _ hp.2.2.2.2.2.1 c hc

private lemma h3c1b_ov_open {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hSky : h4HasLocalSkyModuleDataV1 O x) (i j : ι) :
    IsOpen (opModDomOv O x i j) := by
  have hA := h3c1b_at hO
  rcases hSky with ⟨WO, hWOn, _, hQholO, hWOat⟩
  have hxWO : x ∈ WO := mem_of_mem_nhds hWOn
  have hModO := (hWOat x hxWO).2.2
  rw [isOpen_iff_mem_nhds]; intro pt hpt
  let σ := O.modPatch i; let τ := O.modPatch j
  rcases hQholO σ.1 σ.2 (x, pt.1) ⟨hxWO, trivial⟩ with ⟨k, hkEv, hkD⟩
  have hki := h3c1b_same_trans hA
    (h3c1b_same_symm hA (⟨hkEv.self_of_nhds, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (k, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) k)))
    (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))
  have hCk : ContinuousAt (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q x σ.1 σ.2 q) k) pt.1 :=
    hkD.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hEvK : ∀ᶠ q in 𝓝 pt.1, AtlasInChart O.OY (O.Q x σ.1 σ.2 q) k :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun q : ℂ × ℂ => (x, q)) pt.1).eventually hkEv
  have hEvKI : ∀ᶠ q in 𝓝 pt.1, atlasCoord O.phiY (O.Q x σ.1 σ.2 q) k ∈ O.OY k i :=
    hCk.eventually ((hA.2.1 k i).1.mem_nhds hki.1)
  have hEqI : (fun q => atlasCoord O.phiY (O.Q x σ.1 σ.2 q) i) =ᶠ[𝓝 pt.1]
      (fun q => O.phiY k i (atlasCoord O.phiY (O.Q x σ.1 σ.2 q) k)) := by
    filter_upwards [hEvK, hEvKI] with q h1 h2; exact (hA.2.2.2.2.2.2.1 _ k i _ h1 h2).2.symm
  have hki1 : atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) k ∈ O.OY k i := hki.1
  have hCi : ContinuousAt (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q x σ.1 σ.2 q) i) pt.1 :=
    (ContinuousAt.comp (g := O.phiY k i) (f := fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q x σ.1 σ.2 q) k)
      ((hA.2.2.2.1 k i).differentiableAt ((hA.2.1 k i).1.mem_nhds hki1)).continuousAt hCk).congr hEqI.symm
  have hC2p : Continuous (fun yt : P9Pt × ℂ => f1ContactToPhase yt.1 yt.2) :=
    (continuous_pi fun r => by
      fin_cases r
      · exact (continuous_apply (0 : Fin 5)).comp continuous_fst
      · exact (continuous_apply (1 : Fin 5)).comp continuous_fst
      · exact (continuous_apply (4 : Fin 5)).comp continuous_fst).prodMk
    (continuous_pi fun r => by
      fin_cases r
      · exact continuous_snd
      · exact continuous_snd.mul ((continuous_apply (2 : Fin 5)).comp continuous_fst)
      · exact continuous_snd.mul ((continuous_apply (3 : Fin 5)).comp continuous_fst))
  have hCp1 : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt := by
    have h1 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord σ.1 τ.1 q.1) pt.1 := by
      by_cases he : σ.1 = τ.1; · simpa [p1FactorCoord, he] using continuousAt_fst
      · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hpt.2.1 he)).comp continuousAt_fst
    have h2 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord σ.2 τ.2 q.2) pt.1 := by
      by_cases he : σ.2 = τ.2; · simpa [p1FactorCoord, he] using continuousAt_snd
      · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hpt.2.2.1 he)).comp continuousAt_snd
    exact ((h1.prodMk h2).comp continuousAt_fst).prodMk continuousAt_snd
  have hij := (h3c1b_same_trans hA
    (h3c1b_same_symm hA (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i)))
    (⟨hpt.2.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (j, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) j))).1
  have hNe1 : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 pt, σ.1 ≠ τ.1 → p.1.1 ≠ 0 := by
    by_cases h : σ.1 ≠ τ.1
    · filter_upwards [(isOpen_ne.preimage (continuous_fst.comp continuous_fst)).mem_nhds (hpt.2.1 h)] with p hp _; exact hp
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have hNe2 : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 pt, σ.2 ≠ τ.2 → p.1.2 ≠ 0 := by
    by_cases h : σ.2 ≠ τ.2
    · filter_upwards [(isOpen_ne.preimage (continuous_snd.comp continuous_fst)).mem_nhds (hpt.2.2.1 h)] with p hp _; exact hp
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [(hModO.1 i).1.mem_nhds hpt.1, hNe1, hNe2,
    (hCi.comp continuousAt_fst).eventually ((hA.2.1 i j).1.mem_nhds hij),
    (hC2p.continuousAt.comp ((hCi.comp continuousAt_fst).prodMk continuousAt_snd)).eventually ((hO.1.2.1 i j).1.mem_nhds hpt.2.2.2.2.2.1),
    hCp1.eventually ((hModO.1 j).1.mem_nhds hpt.2.2.2.2.2.2)] with p hp1 hp2 hp3 hp4 hp5 hp6
  have hinI : AtlasInChart O.OY (O.Q x σ.1 σ.2 p.1) i := ((hModO.2.1 i p.1 p.2).mp hp1).2
  exact ⟨hp1, hp2, hp3, hinI, (hA.2.2.2.2.2.2.1 _ i j _ hinI hp4).1, hp5, hp6⟩

private lemma h3c1b_ov_flip {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    (i j : ι) (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ opModDomOv O x i j) :
    (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j i := by
  have hA := h3c1b_at hO; have hCon := (h3c1b_cal hO).1.2.1
  let σ := O.modPatch i; let τ := O.modPatch j
  have hSkyAt := (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).1.1
  have hSame := hSkyAt σ.1 σ.2 pt.1 τ.1 τ.2 (p1p1Coord σ τ pt.1) (h3c1b_p1 σ τ pt.1 hpt.2.1 hpt.2.2.1)
  have hSi := h3c1b_same_trans hA (h3c1b_same_symm hA hSame) (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))
  have hSj := h3c1b_same_trans hA (h3c1b_same_symm hA hSame) (⟨hpt.2.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (j, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) j))
  have hOij := h3c1b_same_trans hA (h3c1b_same_symm hA hSi) hSj
  have hy : atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i ∈ O.OY i j := hOij.1
  have hphi : O.phiY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) =
      atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord σ τ pt.1)) j := hOij.2.trans hSj.2.symm
  have hmap := (hO.2.2.2.2.2.1 i j).2 hpt.2.2.2.2.2.1
  have htz : pt.2 ≠ 0 := ((h3c1b_modAt hSky).2.1 i pt.1 pt.2 |>.mp hpt.1).1
  have hsymp : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2) =
      f1ContactToPhase (O.phiY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))
        ((O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))⁻¹ * pt.2) := by
    have hp2c : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2) =
        atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i := by
      ext r; fin_cases r <;> simp [f1PhaseToContact, f1ContactToPhase, htz]
    unfold f1ContactSymplect; rw [hp2c]; rfl
  rw [hsymp] at hmap
  have hcne : O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) ≠ 0 :=
    right_ne_zero_of_mul_eq_one ((hCon.1.2.2 i j i _ hy (hA.2.2.2.2.1 i j hy)).trans (hCon.1.2.1 i _ ((hA.2.1 i j).2 hy)))
  have hOji := (hO.1.2.1 j i).2.1 _ hmap _ hcne
  rw [h3c1b_phs, mul_inv_cancel_left₀ hcne, hphi] at hOji
  exact ⟨hpt.2.2.2.2.2.2, (h3c1b_cne σ τ pt.1 hpt.2.1 hpt.2.2.1).1, (h3c1b_cne σ τ pt.1 hpt.2.1 hpt.2.2.1).2,
    hSj.1, hSi.1, hOji, by show (p1p1Coord τ σ (p1p1Coord σ τ pt.1), pt.2) ∈ O.modDom x i; rw [h3c1b_cinv]; exact hpt.1⟩

private lemma h3c1b_dom_sub_at {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {r : κ → ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hR : IsOpFiniteRefinementV2 O O' r) (hNear : h4IsOpRefinementNear O O' r x)
    (i j : κ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ opModDomOv O' x i j) :
    p ∈ opModDomOv O x (r i) (r j) := by
  have hA := h3c1b_at hO
  have hNx := hNear.self_of_nhds
  have hmi := (hR.1 i).1; have hmj := (hR.1 j).1
  have hSi := ((hNx.1 (O'.modPatch i).1 (O'.modPatch i).2 p.1).2 i hp.2.2.2.1).1
  have hSj := ((hNx.1 (O'.modPatch i).1 (O'.modPatch i).2 p.1).2 j hp.2.2.2.2.1).1
  have hEqI : atlasCoord O.phiY (O.Q x (O.modPatch (r i)).1 (O.modPatch (r i)).2 p.1) (r i) =
      atlasCoord O'.phiY (O'.Q x (O'.modPatch i).1 (O'.modPatch i).2 p.1) i := by
    rw [← hmi]; exact (h3c1b_same_symm hA hSi).2
  exact ⟨hNx.2.2.1 i hp.1,
    by rw [← hmi, ← hmj]; exact hp.2.1,
    by rw [← hmi, ← hmj]; exact hp.2.2.1,
    by rw [← hmi]; exact (h3c1b_same_symm hA hSi).1,
    by rw [← hmi]; exact (h3c1b_same_symm hA hSj).1,
    by rw [hEqI]; exact (hR.2.1 i j).2 hp.2.2.2.2.2.1,
    by rw [← hmi, ← hmj]; exact hNx.2.2.1 j hp.2.2.2.2.2.2⟩

private lemma h3c1b_atlasMap_hol_at {ι κ : Type}
    {U2 : κ → Set (Fin 5 → ℂ)} {O2 : κ → κ → Set (Fin 5 → ℂ)} {φ2 : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {O1 : ι → ι → Set (Fin 5 → ℂ)} {φ1 : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V f)
    {i : ι} {y : Fin 5 → ℂ} {j : κ} (hy : y ∈ V i) (hIn : AtlasInChart O2 (f (i, y)) j) :
    (∀ᶠ y' in 𝓝 y, y' ∈ V i ∧ AtlasInChart O2 (f (i, y')) j) ∧
    DifferentiableAt ℂ (fun y' => atlasCoord φ2 (f (i, y')) j) y := by
  rcases hMap.2 (i, y) hy with ⟨j1, hEv1, hDiff1⟩
  have hIn1 : AtlasInChart O2 (f (i, y)) j1 := hEv1.self_of_nhds
  have h10 : atlasCoord φ2 (f (i, y)) j1 ∈ O2 j1 j :=
    (h3c1b_same_in_chart hA2 (h3c1b_same_symm hA2 (⟨hIn1, rfl⟩ : AtlasSame O2 φ2 (f (i, y)) (j1, atlasCoord φ2 (f (i, y)) j1))) hIn).1
  have hEv10 : ∀ᶠ y' in 𝓝 y, atlasCoord φ2 (f (i, y')) j1 ∈ O2 j1 j :=
    hDiff1.continuousAt.preimage_mem_nhds ((hA2.2.1 j1 j).1.mem_nhds h10)
  have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ V i ∧ AtlasInChart O2 (f (i, y')) j ∧
      atlasCoord φ2 (f (i, y')) j = φ2 j1 j (atlasCoord φ2 (f (i, y')) j1) := by
    filter_upwards [(hVo i).mem_nhds hy, hEv1, hEv10] with y' hy' hIn1' h10'
    have hT := hA2.2.2.2.2.2.2.1 (f (i, y')).1 j1 j (f (i, y')).2 hIn1' h10'
    exact ⟨hy', hT.1, hT.2.symm⟩
  refine ⟨hEv.mono fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
  exact (((hA2.2.2.2.1 j1 j).differentiableAt ((hA2.2.1 j1 j).1.mem_nhds h10)).comp y hDiff1).congr_of_eventuallyEq
    (hEv.mono fun _ h => h.2.2)

private def h3c1b_const_slice {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (hr_indep : ∀ s1 s2 i q, r s1 i q ↔ r s2 i q)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r where
  index := N.index
  X a := { _s : MPt | x ∈ N.X a }
  V := N.V
  open_base _ := isOpen_const
  open_angle := N.open_angle
  standard a _ := N.standard a x
  line a :=
    let L := N.line a
    { frame :=
        { line := fun p => L.frame.line (x, p.2)
          line_analytic := L.frame.line_analytic.comp
            (analyticOnNhd_const.prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare := fun p => L.frame.relativeSquare (x, p.2)
          relativeSquare_analytic := L.frame.relativeSquare_analytic.comp
            (analyticOnNhd_const.prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare_ne := fun _ hp => L.frame.relativeSquare_ne _ hp
          baseFrame := fun _ => L.frame.baseFrame x
          baseFrame_analytic := analyticOnNhd_const
          baseFrame_ne := fun _ hs => L.frame.baseFrame_ne x hs }
      model := fun _ hs => L.model x hs
      model_reads := fun _ hs => L.model_reads x hs }
  lift a _ hs := N.lift a x hs
  cover s i q hq := N.cover x i q ((hr_indep s x i q).mp hq)
  flat _ := N.flat x
  flat_iso _ := fun ⟨a, ha⟩ => N.flat_iso x ⟨a, ha⟩
  square a b _ hs := N.square a b x hs
  angular a b _ hsa hsb := N.angular a b x hsa hsb

private lemma h3c1b_fiber_quot_to {ι : Type} {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    {j : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    {s1 s2 : H1SymbolSection W}
    (h : Quot.mk (H1SymbolFiberRel (h4ReindexPointV1 O F) 0 j U W p) s1 = Quot.mk _ s2) :
    Quot.mk (H1SymbolFiberRel O (F 0) j U W p) s1 = Quot.mk _ s2 :=
  Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono fun a b hab => by
    cases hab with
    | agree h => exact .agree h
    | lower v hv ha => exact .lower v hv ha
    | balance P hP v w ha hb => exact .balance P hP v w ha hb)

private lemma h3c1b_fiber_quot_from {ι : Type} {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    {j : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    {s1 s2 : H1SymbolSection W}
    (h : Quot.mk (H1SymbolFiberRel O (F 0) j U W p) s1 = Quot.mk _ s2) :
    Quot.mk (H1SymbolFiberRel (h4ReindexPointV1 O F) 0 j U W p) s1 = Quot.mk _ s2 :=
  Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono fun a b hab => by
    cases hab with
    | agree h => exact .agree h
    | lower v hv ha => exact .lower v hv ha
    | balance P hP v w ha hb => exact .balance P hP v w ha hb)

private def h3c1b_reindex_germ_equiv {ι : Type} (O : IndependentOperatorTuple ι) (F : MPt → MPt)
    (j : ι) (p : (ℂ × ℂ) × ℂ) :
    H1RootGermV1 (h4ReindexPointV1 O F) 0 j p ≃ H1RootGermV1 O (F 0) j p where
  toFun := Quot.lift (fun v => Quot.mk _ ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩)
    (fun _ _ ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, hEq⟩ =>
      Quot.sound ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, h3c1b_fiber_quot_to hEq⟩)
  invFun := Quot.lift (fun v => Quot.mk _ ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩)
    (fun _ _ ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, hEq⟩ =>
      Quot.sound ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, h3c1b_fiber_quot_from hEq⟩)
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quot.ind fun _ => rfl

private lemma h3c1b_cast_std {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x j))
    (hStd : h4RootSliceStandardAtV1 C) :
    h4RootSliceStandardAtV1 (h.symm ▸ C) := by
  subst h; exact hStd

private lemma h3c1b_cast_flat {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x j))
    (hFl : C.flat x ((false, false), false) f1CalibratedConePt = O.coneFrame x) :
    (h.symm ▸ C).flat y ((false, false), false) f1CalibratedConePt = O.coneFrame y := by
  subst h; exact hFl

private lemma h3c1b_cast_anc_symm {ι κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {r : κ → ι}
    {x y : MPt} (h : y = x) {old : H4OriginalRootAtEndpointV1 (α := α) O x}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O') (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x j))
    (hA : j6eRefRootSliceAnchoredTo r old C) :
    j6eRefRootSliceAnchoredTo r old (h ▸ (h.symm ▸ C)) := by
  subst h; exact hA

private def h3c1b_transport_root {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} (F : MPt → MPt)
    (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => F 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom (F 0) j)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => h4ReindexPointV1 O F) (fun _ => (0 : MPt))
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 O F).modDom 0 j) where
  index := C_x.index
  X a := (fun s : MPt => s + F 0) ⁻¹' C_x.X a
  V := C_x.V
  open_base a := (C_x.open_base a).preimage (continuous_id.add continuous_const)
  open_angle := C_x.open_angle
  standard a s := C_x.standard a (s + F 0)
  line a :=
    let L := C_x.line a
    { frame :=
        { line := fun p => L.frame.line (p.1 + F 0, p.2)
          line_analytic := L.frame.line_analytic.comp
            ((analyticOnNhd_fst.add analyticOnNhd_const).prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare := fun p => L.frame.relativeSquare (p.1 + F 0, p.2)
          relativeSquare_analytic := L.frame.relativeSquare_analytic.comp
            ((analyticOnNhd_fst.add analyticOnNhd_const).prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare_ne := fun _ hp => L.frame.relativeSquare_ne _ hp
          baseFrame := fun s => L.frame.baseFrame (s + F 0)
          baseFrame_analytic := L.frame.baseFrame_analytic.comp
            (analyticOnNhd_id.add analyticOnNhd_const) (fun _ hs => hs)
          baseFrame_ne := fun _ hs => L.frame.baseFrame_ne _ hs }
      model := fun s hs p hp => (h3c1b_reindex_germ_equiv O F (C_x.index a) p).trans (L.model (s + F 0) hs p hp)
      model_reads := fun s hs p hp v hW => L.model_reads (s + F 0) hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hW }
  lift a s hs := C_x.lift a (s + F 0) hs
  cover s i q hq := C_x.cover (s + F 0) i q hq
  flat s := C_x.flat (s + F 0)
  flat_iso s := fun ⟨a, ha⟩ => C_x.flat_iso (s + F 0) ⟨a, ha⟩
  square a b s hs := C_x.square a b (s + F 0) hs
  angular a b s hsa hsb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv :=
    C_x.angular a b (s + F 0) hsa hsb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv

private lemma h3c1b_transport_props {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} (F : MPt → MPt)
    (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => F 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom (F 0) j))
    (hStd : h4RootSliceStandardAtV1 C_x)
    (hFl : C_x.flat (F 0) ((false, false), false) f1CalibratedConePt = O.coneFrame (F 0)) :
    let C_pb := h3c1b_transport_root F C_x
    j6eTransportedRootAt C_x C_pb ∧
    h4RootSliceStandardAtV1 C_pb ∧
    C_pb.flat 0 ((false, false), false) f1CalibratedConePt = (h4ReindexPointV1 O F).coneFrame 0 := by
  refine ⟨⟨fun a => ⟨rfl, rfl, by simp [h3c1b_transport_root]⟩,
    fun a => by simp [h3c1b_transport_root], by simp [h3c1b_transport_root],
    fun a q => ⟨by simp [h3c1b_transport_root], by simp [h3c1b_transport_root]⟩,
    fun a => by simp [h3c1b_transport_root]⟩,
    fun a ha V hVo hVsub => by
      have ha' : F 0 ∈ C_x.X a := by simpa [h3c1b_transport_root] using ha
      simpa [h3c1b_transport_root] using hStd a ha' V hVo hVsub,
    by simpa [h3c1b_transport_root, h4ReindexPointV1] using hFl⟩

private lemma h3c1b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3c1b_same_of_f {ι κ : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {f g : κ × P9Pt → ι × P9Pt} (hf : f = g) {p : κ × P9Pt} {j : ι}
    (h : AtlasInChart O (f p) j) : AtlasSame O φ (g p) (j, atlasCoord φ (f p) j) := by
  subst hf; exact ⟨h, rfl⟩

private lemma h3c1b_clause1
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    {Λ : ℂ} {ι α₀ : Type} [Fintype α₀] {m : ℕ}
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple (Fin m))
    (ref : Fin m → ι) (x : MPt)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hSkyO : h4HasLocalSkyModuleDataV1 O x)
    (hSkyO' : h4HasLocalSkyModuleDataV1 O' x)
    (hNear : h4IsOpRefinementNear O O' ref x) :
    ∃ (k : ℕ)
      (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => x)
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a))
      (old' : H4OriginalRootAtEndpointV1 (α := Fin k) O' x),
      old'.keep = (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a) ∧
      HEq old'.atlas N ∧
      j6eRefRootSliceAnchoredTo ref old N ∧
      h4RootSliceStandardAtV1 N ∧
      N.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x := by
  have hA := h3c1b_at hO
  have hModO := h3c1b_modAt hSkyO
  have hModO' := h3c1b_modAt hSkyO'
  rcases hh3m2.1 O O' ref x old hO hO' hRef hSkyO hSkyO' hNear with ⟨k, N0, hAnc0, hStd0, hFl0⟩
  let N := h3c1b_const_slice (fun _ _ _ _ => Iff.rfl) N0
  have hAnc : j6eRefRootSliceAnchoredTo ref old N := by
    rcases hAnc0.2 with ⟨C, oldN, hAncC, hIdx, hFl, hSame⟩
    refine ⟨hAnc0.1, C, oldN, hAncC, hIdx, fun _ => hFl x,
      hSame.1, fun a _ => hSame.2.1 a x, fun a _ q => hSame.2.2.1 a x q,
      fun a _ => hSame.2.2.2.1 a x, fun a _ hs p hp => hSame.2.2.2.2 a x hs p hp⟩
  have hStd : h4RootSliceStandardAtV1 N := fun a ha V hVo hVsub => hStd0 a ha V hVo hVsub
  have hFlN : N.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x := hFl0
  let old' : H4OriginalRootAtEndpointV1 (α := Fin k) O' x :=
    { keep := (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a)
      atlas := N
      cover := by
        intro l m z; rcases hModO'.2.2.2.1 l m z with ⟨i, h1, h2, hIn⟩
        let q0 := p1p1Coord (l, m) (O'.modPatch i) z; let q : H3ModQ := ![q0.1, q0.2]
        have hdom : ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x i :=
          (hModO'.2.1 i (q 0, q 1) 1).mpr ⟨one_ne_zero, by simpa [q] using hIn⟩
        rcases N.cover 0 i q hdom with ⟨a, hIdx, hXa, hqV⟩
        exact ⟨a, q, hXa, hqV, by rw [hIdx]; simpa [q, q0] using h3c1b_p1 (l, m) (O'.modPatch i) z h1 h2⟩
      standard := by
        intro a hXa V hVo hVsub
        refine ⟨(hStd a hXa V hVo hVsub).1, (hStd a hXa V hVo hVsub).2, fun v w hv hw hEq d pt hpt => ?_⟩
        rcases hAnc.2 with ⟨C, oldN, hAncC, _, _, hSameN⟩
        rcases hOb : oldN a with ⟨n, a'⟩
        have hStdEq : N.standard a 0 = C.standard (n, a') 0 := hOb ▸ hSameN.2.1 a 0
        have hSubC : V ⊆ C.V (n, a') := hVsub.trans (hOb ▸ (hSameN.1 a).2)
        have h0Xa' : (0 : MPt) ∈ old.atlas.X a' := ((hAncC.2.2.1 n a' 0).mp (hOb ▸ (hSameN.1 a).1)).1
        let i := ref n; let j := old.atlas.index a'; let σ := O.modPatch i; let τ := O.modPatch j
        let W_tgt : Set ((ℂ × ℂ) × ℂ) := {p ∈ opModDomOv O x j i | (p1p1Coord τ σ p.1, p.2) ∈ h1SymbolCone V} ∩ h1SymbolCone (old.atlas.V a')
        have hWto : IsOpen W_tgt := by
          refine IsOpen.inter ?_ (h3c1b_cone_open (old.atlas.open_angle a'))
          rw [isOpen_iff_mem_nhds]; intro p hp
          have hCp : ContinuousAt (fun p' : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ p'.1, p'.2)) p := by
            have h1 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.1 σ.1 q.1) p.1 := by
              by_cases he : τ.1 = σ.1
              · simpa [p1FactorCoord, he] using continuousAt_fst
              · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.1 he)).comp continuousAt_fst
            have h2 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.2 σ.2 q.2) p.1 := by
              by_cases he : τ.2 = σ.2
              · simpa [p1FactorCoord, he] using continuousAt_snd
              · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.2.1 he)).comp continuousAt_snd
            exact ((h1.prodMk h2).comp continuousAt_fst).prodMk continuousAt_snd
          filter_upwards [(h3c1b_ov_open hO hSkyO j i).mem_nhds hp.1, hCp.eventually ((h3c1b_cone_open hVo).mem_nhds hp.2)] with p' h1 h2
          exact ⟨h1, h2⟩
        let V' : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W_tgt}
        have hV'o : IsOpen V' := hWto.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
        have hV'sub : V' ⊆ old.atlas.V a' := fun q hq => by
          have hqEq : ![q 0, q 1] = q := by ext k; fin_cases k <;> rfl
          simpa [h1SymbolCone, hqEq] using hq.2.1
        have hConeV' : h1SymbolCone V' = W_tgt := by
          ext p; constructor
          · intro hp
            have h1 : ((p.1.1, p.1.2), (1 : ℂ)) ∈ W_tgt := by simpa [V', h1SymbolCone] using hp.1
            exact ⟨⟨by simpa using h3c1b_scale_ov hO hSkyO j i _ h1.1.1 p.2 hp.2, ⟨h1.1.2.1, hp.2⟩⟩, ⟨h1.2.1, hp.2⟩⟩
          · intro hp
            have ht : p.2 ≠ 0 := hp.2.2
            refine ⟨?_, ht⟩
            have h1 := h3c1b_scale_ov hO hSkyO j i p hp.1.1 p.2⁻¹ (inv_ne_zero ht)
            rw [inv_mul_cancel₀ ht] at h1
            exact ⟨⟨h1, ⟨hp.1.2.1, one_ne_zero⟩⟩, ⟨hp.2.1, one_ne_zero⟩⟩
        have hOvPair : OpModOvPair O x j i (h1SymbolCone V) (h1SymbolCone V') := by
          refine ⟨h3c1b_cone_open hVo, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, fun p hp => ?_,
            h3c1b_cone_open hV'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
            fun p hp => (hConeV' ▸ hp).1.1, fun p hp => (hConeV' ▸ hp).1.2⟩
          have hC := hAncC.2.1 n a' ▸ hSubC hp.1
          have h1 : ((p.1.1, p.1.2), (1 : ℂ)) ∈ opModDomOv O x i j := by simpa using hC.1
          simpa using h3c1b_scale_ov hO hSkyO i j _ h1 p.2 hp.2
        have hTau := hModO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i (h1SymbolCone V) (h1SymbolCone V') hOvPair
        have hOldEq := (old.standard a' h0Xa' V' hV'o hV'sub).2.2 _ _
          (hTau.2.2.2 0 v hv) (hTau.2.2.2 0 w hw) (hTau.1 0 v w hv hw hEq)
        have hPtOv : pt ∈ opModDomOv O x i j := hOvPair.2.2.1 hpt
        have hPtTgt : (p1p1Coord σ τ pt.1, pt.2) ∈ h1SymbolCone V' := by
          rw [hConeV']
          have hC := hAncC.2.1 n a' ▸ hSubC hpt.1
          exact ⟨⟨h3c1b_ov_flip hO hSkyO i j pt hPtOv, by simpa [h3c1b_cinv] using hpt⟩, ⟨by simpa [h1ProjectiveAngleV1] using hC.2, hpt.2⟩⟩
        change N.standard a 0 v d pt.1 pt.2 = N.standard a 0 w d pt.1 pt.2
        rw [hStdEq, hAncC.2.2.2.2.2.1 n a' 0, hAncC.2.2.2.2.2.1 n a' 0]
        exact hOldEq d (p1p1Coord σ τ pt.1, pt.2) hPtTgt
      rootAnalytic := by
        intro i j
        have hEq : (fun q : H3ModQ => O'.rootTrans i j x (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)) =
            (fun q : H3ModQ => O.rootTrans (ref i) (ref j) x (O.modPatch (ref i)).1 (O.modPatch (ref i)).2 (q 0, q 1)) := by
          funext q; rw [(hRef.1 i).1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hEq]; exact (old.rootAnalytic (ref i) (ref j)).mono fun q hq => h3c1b_dom_sub_at hO hRef hNear i j _ hq
      canonical := by
        intro i j q hq
        have h := old.canonical (ref i) (ref j) q (h3c1b_dom_sub_at hO hRef hNear i j _ hq)
        simpa [(hRef.1 i).1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h
      canonicalBase := by
        intro i j k q hq
        have h3 : ((q 0, q 1), (1 : ℂ)) ∈ opModDom3 O x (ref i) (ref j) (ref k) := by
          have hmi := (hRef.1 i).1; have hmj := (hRef.1 j).1; have hmk := (hRef.1 k).1
          have hNx := hNear.self_of_nhds
          have hSi := ((hNx.1 (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)).2 i hq.1.1.2.2.2.1).1
          have hSk := ((hNx.1 (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)).2 k hq.2.2.2.2.2.1).1
          have hEqCoord : atlasCoord O.phiY (O.Q x (O.modPatch (ref i)).1 (O.modPatch (ref i)).2 (q 0, q 1)) (ref i) =
              atlasCoord O'.phiY (O'.Q x (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)) i := by
            rw [← hmi]; exact (h3c1b_same_symm hA hSi).2
          refine ⟨⟨h3c1b_dom_sub_at hO hRef hNear i j _ hq.1.1, h3c1b_dom_sub_at hO hRef hNear i k _ hq.1.2⟩,
            by rw [← hmi, ← hmk]; exact hq.2.1,
            by rw [← hmi, ← hmk]; exact hq.2.2.1,
            by rw [← hmi, ← hmj, ← hmk]; exact hq.2.2.2.1,
            by rw [← hmi, ← hmj, ← hmk]; exact hq.2.2.2.2.1,
            by rw [← hmi]; exact (h3c1b_same_symm hA hSk).1,
            by rw [hEqCoord]; exact hRef.2.2.1 i j k hq.2.2.2.2.2.2.1,
            by rw [← hmi, ← hmj]; exact h3c1b_dom_sub_at hO hRef hNear j k _ hq.2.2.2.2.2.2.2⟩
        simpa [hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using old.canonicalBase (ref i) (ref j) (ref k) q h3
      reference := hFlN }
  exact ⟨k, N, old', rfl, HEq.rfl, hAnc, hStd, hFlN⟩

/-! ### Section 3: Clause (2) — Direct Recentered Leg Gluing -/

private lemma h3c1b_clause2
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    {Λ : ℂ} {ι₁ ι₂ α₀ β₀ α₁ β₁ : Type}
    [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype β₁]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {h : CalibratedAffineHom ι₁ ι₂} {g : CalibratedAffineHom ι₂ ι₁}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ 0}
    (L : J6eFixedMarkLegData Λ O₁ O₂)
    (W_L : Set MPt) (hF_L : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (F : MPt → MPt)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin)
    (old₁_x : H4OriginalRootAtEndpointV1 (α := α₁) O₁ (F 0))
    (old₂_x : H4OriginalRootAtEndpointV1 (α := β₁) O₂ (F 0))
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hhb : h.base = id)
    (hL : IsValidJ6eFixedMarkLegData Λ O₁ O₂ h g oldS oldT L)
    (hWLo : IsOpen W_L) (_h0WL : (0 : MPt) ∈ W_L)
    (hWL : ∀ x ∈ W_L,
      h4HasLocalSkyModuleDataV1 L.srcObj x ∧
      h4IsOpRefinementNear O₁ L.srcObj L.srcRef x ∧
      h4HasLocalSkyModuleDataV1 L.tgtObj x ∧
      h4IsOpRefinementNear O₂ L.tgtObj L.tgtRef x ∧
      h4MovingAffineClockAtV1 L.tgtObj x ∧
      h4c2c_chartsCoverSky L.srcObj x id L.cTo.affHom.Vsrc ∧
      IsAtlasNbhd L.srcObj.UY L.srcObj.OY L.srcObj.phiY L.cTo.affHom.Vsrc
        {p | ∃ a b z, p = L.srcObj.Q x a b z} ∧
      h4c2c_chartsCoverSky L.tgtObj x id L.cTo.affHom.Vtgt ∧
      IsAtlasNbhd L.tgtObj.UY L.tgtObj.OY L.tgtObj.phiY L.cTo.affHom.Vtgt
        {p | ∃ a b z, p = L.tgtObj.Q x a b z} ∧
      h4c2c_affineSkyMapAt (opToCalibratedAffine L.srcObj)
        (opToCalibratedAffine L.tgtObj) L.cTo.affHom x ∧
      L.srcObj.coneFrame x ≠ 0 ∧ L.tgtObj.coneFrame x ≠ 0 ∧
      f1IsConeLocalSystemIso (L.tgtObj.coneLocSys x) (L.srcObj.coneLocSys x) (hF_L x) ∧
      hF_L x ((false, false), false) f1CalibratedConePt * L.srcObj.coneFrame x =
        L.tgtObj.coneFrame x)
    (hSky1 : h4HasLocalSkyModuleDataV1 O₁ (F 0))
    (hSky2 : h4HasLocalSkyModuleDataV1 O₂ (F 0))
    (hFan : AnalyticAt ℂ F 0) (hF0 : F 0 ∈ W_L)
    (hOpb : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 L.srcObj F))
    (hSkyPb : h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 L.srcObj F) 0)
    (hBall : ψ (F 0) ∈ Metric.ball (0 : Point) ρ)
    (hPhiPsi : φ (ψ (F 0)) = F 0)
    (hFderiv : HasFDerivAt F
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
        FullSpinGroup.vectorMatrix K)).toContinuousLinearMap 0) :
    let O_pb := h4ReindexPointV1 L.srcObj F
    let g_pb : CalibratedAffineHom (Fin L.m) (Fin L.n) :=
      { L.cTo.affHom with base := fun u => L.cTo.affHom.base (F u) }
    ∃ (k_pb k_tgt : ℕ)
      (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ => L.srcObj)
        (fun _ => F 0) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L.srcObj.modDom (F 0) j))
      (C_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ => O_pb)
        (fun _ => (0 : MPt)) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O_pb.modDom 0 j))
      (C_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tgt) (fun _ => L.tgtObj)
        (fun _ => g_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L.tgtObj.modDom (g_pb.base 0) b))
      (_M_top : h4HasSliceGluedModuleMapsV1 O_pb L.tgtObj g_pb L.cTo.kOp L.cTo.TOp C_pb C_tgt),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_pb)
        (opToCalibratedAffine L.tgtObj) ρ E φ ψ g_pb K ∧
      j6eRefRootSliceAnchoredTo L.srcRef old₁_x C_x ∧
      h4RootSliceStandardAtV1 C_x ∧
      C_x.flat (F 0) ((false, false), false) f1CalibratedConePt = L.srcObj.coneFrame (F 0) ∧
      j6eTransportedRootAt C_x C_pb ∧
      h4RootSliceStandardAtV1 C_pb ∧
      C_pb.flat 0 ((false, false), false) f1CalibratedConePt = O_pb.coneFrame 0 ∧
      (∃ hgb0 : g_pb.base 0 = F 0,
        j6eRefRootSliceAnchoredTo L.tgtRef old₂_x (hgb0 ▸ C_tgt)) ∧
      h4RootSliceStandardAtV1 C_tgt ∧
      C_tgt.flat (g_pb.base 0) ((false, false), false) f1CalibratedConePt =
        L.tgtObj.coneFrame (g_pb.base 0) := by
  have hSrcO := hL.1; have hTgtO := hL.2.1
  have hSrcR := hL.2.2.1; have hTgtR := hL.2.2.2.1
  have hL_t1 := hL.2.2.2.2.2.2.2.2.2.2
  have hL_t2 := hL_t1.2.2.2.2.2.2.2.2.2
  have hL_t3 := hL_t2.2.2.2.2.2.2.2.2.2
  have hcTob : L.cTo.affHom.base = id := hL_t3.2.2.2.2.2.2.1.trans hhb
  rcases hL_t3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, hcToRoot, _, _, _, _⟩
  let O_pb := h4ReindexPointV1 L.srcObj F
  let g_pb : CalibratedAffineHom (Fin L.m) (Fin L.n) :=
    { L.cTo.affHom with base := fun u => L.cTo.affHom.base (F u) }
  have hgb_eq : g_pb.base = F := by funext u; simp [g_pb, hcTob]
  have hgb0 : g_pb.base 0 = F 0 := congrFun hgb_eq 0
  have hAtF0 := hWL (F 0) hF0
  have hArrPb : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_pb)
      (opToCalibratedAffine L.tgtObj) ρ E φ ψ g_pb K := by
    have hA0 := hcToRoot.1
    have hEvSky : ∀ᶠ x in 𝓝 (0 : MPt),
        h4c2c_affineSkyMapAt (opToCalibratedAffine O_pb) (opToCalibratedAffine L.tgtObj) g_pb x := by
      filter_upwards [hFan.continuousAt.eventually (hWLo.mem_nhds hF0)] with x hx
      simpa [O_pb, g_pb, h4ReindexPointV1, opToCalibratedAffine, h4c2c_affineSkyMapAt, hcTob] using
        (hWL (F x) hx).2.2.2.2.2.2.2.2.2.1
    refine ⟨by rw [hgb_eq]; exact hFan, by rw [hgb0]; exact hBall, by rw [hgb0]; exact hPhiPsi,
      by rw [hgb_eq]; exact hFderiv, hAtF0.2.2.2.2.2.2.1,
      by rw [hgb0]; exact hAtF0.2.2.2.2.2.2.2.2.1,
      hA0.2.2.2.2.2.2.1, hA0.2.2.2.2.2.2.2.1, hA0.2.2.2.2.2.2.2.2.1, hA0.2.2.2.2.2.2.2.2.2.1,
      hA0.2.2.2.2.2.2.2.2.2.2.1, hA0.2.2.2.2.2.2.2.2.2.2.2.1, hA0.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvSky⟩
  rcases hh3m2.1 O₁ L.srcObj L.srcRef (F 0) old₁_x hO₁ hSrcO hSrcR hSky1 hAtF0.1 hAtF0.2.1 with
    ⟨k_pb, C_x, hAncX, hStdX, hFlX⟩
  let C_pb := h3c1b_transport_root F C_x
  obtain ⟨hTrX, hStdPb, hFlPb⟩ := h3c1b_transport_props F C_x hStdX hFlX
  rcases hh3m2.1 O₂ L.tgtObj L.tgtRef (F 0) old₂_x hO₂ hTgtO hTgtR hSky2 hAtF0.2.2.1 hAtF0.2.2.2.1 with
    ⟨k_tgt, C_tgt0, hAncT0, hStdT0, hFlT0⟩
  let C_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tgt) (fun _ => L.tgtObj)
      (fun _ => g_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L.tgtObj.modDom (g_pb.base 0) b) :=
    hgb0.symm ▸ C_tgt0
  have hStdT : h4RootSliceStandardAtV1 C_tgt := h3c1b_cast_std hgb0 C_tgt0 hStdT0
  have hFlT : C_tgt.flat (g_pb.base 0) ((false, false), false) f1CalibratedConePt =
      L.tgtObj.coneFrame (g_pb.base 0) := h3c1b_cast_flat hgb0 C_tgt0 hFlT0
  have hSkyTgt : h4HasLocalSkyModuleDataV1 L.tgtObj (g_pb.base 0) := hgb0.symm ▸ hAtF0.2.2.1
  have hCovS : h4c2c_chartsCoverSky O_pb 0 id g_pb.Vsrc := hAtF0.2.2.2.2.2.1
  have hCovT : h4c2c_chartsCoverSky L.tgtObj (g_pb.base 0) id g_pb.Vtgt := hgb0.symm ▸ hAtF0.2.2.2.2.2.2.2.1
  have hM : h4HasSliceGluedModuleMapsV1 O_pb L.tgtObj g_pb L.cTo.kOp L.cTo.TOp C_pb C_tgt :=
    hGluing O_pb L.tgtObj g_pb K L.cTo.kOp hOpb hTgtO hArrPb hcToRoot.2.2.2.2.1 hArrPb.1.continuousAt
      hArrPb.2.2.2.2.2.2.2.2.2.2.2.2.2 hSkyPb hSkyTgt hCovS hCovT L.cTo.TOp hcToRoot.2.2.2.2.2.1
      C_pb C_tgt hStdPb hStdT (fun _ _ _ hq => hq.1.1) (fun _ _ _ hq => hq.1.1) hFlPb hFlT
  refine ⟨k_pb, k_tgt, C_x, C_pb, C_tgt, hM, hArrPb, hAncX, hStdX, hFlX, hTrX, hStdPb, hFlPb,
    ⟨hgb0, h3c1b_cast_anc_symm hgb0 C_tgt0 hAncT0⟩, hStdT, hFlT⟩

/-! ### Section 4: Clause (3) — Source-Refined Recentered Leg Gluing + S2 Composition -/

private lemma h3c1b_build_from_r2
    {Λ : ℂ} {m k : ℕ}
    {O_s : IndependentOperatorTuple (Fin m)} {Q' : IndependentOperatorTuple (Fin k)}
    {r2 : Fin k → Fin m}
    (hOs : IsIndependentOperatorObjectV2 Λ O_s) (hQ' : IsIndependentOperatorObjectV2 Λ Q')
    (hR2 : IsOpFiniteRefinementV2 O_s Q' r2)
    (hFull : ∀ u1 u2 y, y ∈ O_s.OY (r2 u1) (r2 u2) → y ∈ Q'.UY u1 →
      O_s.phiY (r2 u1) (r2 u2) y ∈ Q'.UY u2 → y ∈ Q'.OY u1 u2) :
    ∃ h_from_r2 : CalibratedAffineHom (Fin k) (Fin m),
      h_from_r2.base = id ∧ h_from_r2.Vsrc = Q'.UY ∧ h_from_r2.f = (fun p => (r2 p.1, p.2)) ∧
      (∀ u j y, h_from_r2.unit u j y = O_s.cY (r2 u) j y) ∧
      (∀ u j y, h_from_r2.shift u j y = O_s.u1Shift (r2 u) j y) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q') (opToCalibratedAffine O_s) h_from_r2 := by
  have hAs := h3c1b_at hOs; have hAq := h3c1b_at hQ'
  have hConS := (h3c1b_cal hOs).1.2.1; have hAffS := (h3c1b_cal hOs).2.2.2.1
  have hNear0 := (h3c1b_near0 hR2).self_of_nhds
  let Vtgt_f : Fin m → Set (Fin 5 → ℂ) := fun j =>
    ⋃ u : Fin k, {w | w ∈ O_s.OY j (r2 u) ∧ O_s.phiY j (r2 u) w ∈ Q'.UY u}
  have hVtgt_o : ∀ j, IsOpen (Vtgt_f j) := fun j =>
    isOpen_iUnion fun u => (hAs.2.2.2.1 j (r2 u)).continuousOn.isOpen_inter_preimage (hAs.2.1 j (r2 u)).1 (hAq.1 u)
  have hVtgt_s : ∀ j, Vtgt_f j ⊆ O_s.UY j := fun j w hw => by
    rcases Set.mem_iUnion.mp hw with ⟨u, hu⟩; exact (hAs.2.1 j (r2 u)).2 hu.1
  let u0 : Fin k := Classical.choice (by rcases (hNear0.1 false false (0, 0)).1 with ⟨u, _⟩; exact ⟨u⟩)
  let fInv_f : Fin m × (Fin 5 → ℂ) → Fin k × (Fin 5 → ℂ) := fun p =>
    if h : ∃ u : Fin k, p.2 ∈ O_s.OY p.1 (r2 u) ∧ O_s.phiY p.1 (r2 u) p.2 ∈ Q'.UY u then
      let u := Classical.choose h; (u, O_s.phiY p.1 (r2 u) p.2)
    else (u0, 0)
  have hfInv_spec : ∀ j w, w ∈ Vtgt_f j →
      (fInv_f (j, w)).2 ∈ Q'.UY (fInv_f (j, w)).1 ∧
      AtlasSame O_s.OY O_s.phiY (j, w) (r2 (fInv_f (j, w)).1, (fInv_f (j, w)).2) := by
    intro j w hw
    have hex : ∃ u : Fin k, w ∈ O_s.OY j (r2 u) ∧ O_s.phiY j (r2 u) w ∈ Q'.UY u := Set.mem_iUnion.mp hw
    have hsp := Classical.choose_spec hex
    simpa [fInv_f, dite_eq_left hex] using ⟨hsp.2, hsp.1, rfl⟩
  have hSameLift : ∀ u1 u2 y1 y2, y1 ∈ Q'.UY u1 → y2 ∈ Q'.UY u2 →
      AtlasSame O_s.OY O_s.phiY (r2 u1, y1) (r2 u2, y2) → AtlasSame Q'.OY Q'.phiY (u1, y1) (u2, y2) := by
    intro u1 u2 y1 y2 hy1 hy2 hS
    have hO : y1 ∈ Q'.OY u1 u2 := hFull u1 u2 y1 hS.1 hy1 (hS.2.symm ▸ hy2)
    exact ⟨hO, (hR2.2.2.2.2.2.2.1 u1 u2 y1 hO).1.trans hS.2⟩
  have hSamePush : ∀ u1 u2 y1 y2, AtlasSame Q'.OY Q'.phiY (u1, y1) (u2, y2) →
      AtlasSame O_s.OY O_s.phiY (r2 u1, y1) (r2 u2, y2) := by
    intro u1 u2 y1 y2 hS
    have hO : y1 ∈ O_s.OY (r2 u1) (r2 u2) := (hR2.2.1 u1 u2).1 hS.1
    exact ⟨hO, (hR2.2.2.2.2.2.2.1 u1 u2 y1 hS.1).1.symm.trans hS.2⟩
  let h_from : CalibratedAffineHom (Fin k) (Fin m) :=
    { base := id, Vsrc := Q'.UY, Vtgt := Vtgt_f, f := fun p => (r2 p.1, p.2), fInv := fInv_f,
      unit := fun u j y => O_s.cY (r2 u) j y, shift := fun u j y => O_s.u1Shift (r2 u) j y }
  refine ⟨h_from, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, analyticAt_id, rfl, hasFDerivAt_id 0,
    ⟨fun u => ⟨hAq.1 u, Subset.rfl⟩, fun p ⟨a, b, z, hp⟩ => by
      subst hp; rcases (hNear0.1 a b z).1 with ⟨u, hu, _⟩
      exact ⟨(u, atlasCoord Q'.phiY (Q'.Q 0 a b z) u), ⟨hu, rfl⟩, (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hu)⟩⟩,
    ⟨fun j => ⟨hVtgt_o j, hVtgt_s j⟩, fun p ⟨a, b, z, hp⟩ => by
      subst hp; rcases (hNear0.1 a b z).1 with ⟨u, hu, hSu⟩
      have hU : atlasCoord Q'.phiY (Q'.Q 0 a b z) u ∈ Q'.UY u := (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hu)
      exact ⟨(r2 u, atlasCoord Q'.phiY (Q'.Q 0 a b z) u), h3c1b_same_symm hAs hSu,
        Set.mem_iUnion.mpr ⟨u, (hAs.2.2.1 (r2 u)).1.symm ▸ (hR2.1 u).2.1 hU,
          by rw [(hAs.2.2.1 (r2 u)).2 _ ((hR2.1 u).2.1 hU)]; exact hU⟩⟩⟩,
    ⟨fun p q _ _ hS => hSamePush p.1 q.1 p.2 q.2 hS, fun p hp => by
      refine ⟨r2 p.1, Filter.Eventually.mono ((hAq.1 p.1).mem_nhds hp) fun y hy => show y ∈ O_s.OY (r2 p.1) (r2 p.1) from (hAs.2.2.1 (r2 p.1)).1.symm ▸ (hR2.1 p.1).2.1 hy, ?_⟩
      exact differentiableAt_id.congr_of_eventuallyEq (Filter.Eventually.mono ((hAq.1 p.1).mem_nhds hp) fun y hy =>
        (hAs.2.2.1 (r2 p.1)).2 y ((hR2.1 p.1).2.1 hy))⟩,
    ⟨fun p q hp hq hS => by
      have hp' := hfInv_spec p.1 p.2 hp; have hq' := hfInv_spec q.1 q.2 hq
      exact hSameLift _ _ _ _ hp'.1 hq'.1 (h3c1b_same_trans hAs (h3c1b_same_symm hAs hp'.2) (h3c1b_same_trans hAs hS hq'.2)),
     fun p hp => by
      have hsp := hfInv_spec p.1 p.2 hp
      set u := (fInv_f p).1
      have hEvO : ∀ᶠ w in 𝓝 p.2, w ∈ O_s.OY p.1 (r2 u) := (hAs.2.1 p.1 (r2 u)).1.mem_nhds hsp.2.1
      have hDiffPhi : DifferentiableAt ℂ (O_s.phiY p.1 (r2 u)) p.2 :=
        (hAs.2.2.2.1 p.1 (r2 u)).differentiableAt ((hAs.2.1 p.1 (r2 u)).1.mem_nhds hsp.2.1)
      have hEvU : ∀ᶠ w in 𝓝 p.2, O_s.phiY p.1 (r2 u) w ∈ Q'.UY u :=
        hDiffPhi.continuousAt.preimage_mem_nhds ((hAq.1 u).mem_nhds (hsp.2.2.symm ▸ hsp.1))
      have hEv : ∀ᶠ w in 𝓝 p.2, AtlasInChart Q'.OY (fInv_f (p.1, w)) u ∧
          atlasCoord Q'.phiY (fInv_f (p.1, w)) u = O_s.phiY p.1 (r2 u) w := by
        filter_upwards [(hVtgt_o p.1).mem_nhds hp, hEvO, hEvU] with w hw hOw hUw
        have hspw := hfInv_spec p.1 w hw
        have hSq := hSameLift _ u _ _ hspw.1 hUw (h3c1b_same_trans hAs (h3c1b_same_symm hAs hspw.2) ⟨hOw, rfl⟩)
        exact ⟨hSq.1, hSq.2⟩
      exact ⟨u, hEv.mono fun _ h => h.1, hDiffPhi.congr_of_eventuallyEq (hEv.mono fun _ h => h.2)⟩⟩,
    fun p q ⟨p0, hp0S, hp0V, hp0F⟩ => by
      have hU : p0.2 ∈ Q'.UY p0.1 := hp0V
      have hV : p0.2 ∈ Vtgt_f (r2 p0.1) := Set.mem_iUnion.mpr ⟨p0.1, (hAs.2.2.1 (r2 p0.1)).1.symm ▸ (hR2.1 p0.1).2.1 hU,
        by rw [(hAs.2.2.1 (r2 p0.1)).2 _ ((hR2.1 p0.1).2.1 hU)]; exact hU⟩
      have hsp := hfInv_spec (r2 p0.1) p0.2 hV
      exact ⟨(r2 p0.1, p0.2), h3c1b_same_symm hAs hp0F, hV,
        h3c1b_same_trans hAq (hSameLift _ p0.1 _ p0.2 hsp.1 hU (h3c1b_same_symm hAs hsp.2)) (h3c1b_same_symm hAq hp0S)⟩,
    fun p q ⟨q0, hq0S, hq0V, hq0F⟩ => by
      have hsp := hfInv_spec q0.1 q0.2 hq0V
      exact ⟨fInv_f q0, h3c1b_same_symm hAq hq0F, hsp.1,
        h3c1b_same_trans hAs (h3c1b_same_symm hAs hsp.2) (h3c1b_same_symm hAs hq0S)⟩,
    fun u j => ⟨(hConS.1.1 (r2 u) j).mono fun _ hy => hy.2, (hAffS.1 (r2 u) j).mono fun _ hy => hy.2⟩,
    fun u y j hy hIn => by
      have hNz : O_s.cY (r2 u) j y ≠ 0 :=
        right_ne_zero_of_mul_eq_one ((hConS.1.2.2 (r2 u) j (r2 u) y hIn (hAs.2.2.2.2.1 (r2 u) j hIn)).trans
          (hConS.1.2.1 (r2 u) y ((hAs.2.1 (r2 u) j).2 hIn)))
      refine ⟨hNz, fun w => ?_⟩
      dsimp only [h_from, opToCalibratedAffine]
      have hEq : (fun y' => atlasCoord O_s.phiY (r2 u, y') j) = O_s.phiY (r2 u) j := rfl
      rw [hEq, hR2.2.2.2.2.2.2.2.1 u y hy]; exact hConS.2.2.2.2 (r2 u) j y hIn w,
    fun u1 u2 j1 j2 y1 y2 _ _ hS hIn1 hIn2 => by
      have hS' := hSamePush u1 u2 y1 y2 hS
      have hO12 : O_s.phiY (r2 u1) j1 y1 ∈ O_s.OY j1 j2 :=
        (h3c1b_same_trans hAs (h3c1b_same_symm hAs (⟨hIn1, rfl⟩ : AtlasSame O_s.OY O_s.phiY (r2 u1, y1) (j1, atlasCoord O_s.phiY (r2 u1, y1) j1)))
          (h3c1b_same_trans hAs hS' (⟨hIn2, rfl⟩ : AtlasSame O_s.OY O_s.phiY (r2 u2, y2) (j2, atlasCoord O_s.phiY (r2 u2, y2) j2)))).1
      have hIn2' : O_s.phiY (r2 u1) (r2 u2) y1 ∈ O_s.OY (r2 u2) j2 := by rw [hS'.2]; exact hIn2
      have hCoc1 := hConS.1.2.2 (r2 u1) (r2 u2) j2 y1 hS'.1 hIn2'
      have hCoc2 := hConS.1.2.2 (r2 u1) j1 j2 y1 hIn1 hO12
      have hAff1 := hAffS.2.2 (r2 u1) (r2 u2) j2 y1 hS'.1 hIn2'
      have hAff2 := hAffS.2.2 (r2 u1) j1 j2 y1 hIn1 hO12
      have hcEq := (hR2.2.2.2.2.2.2.1 u1 u2 y1 hS.1).2.1
      have haEq := (hR2.2.2.2.2.2.2.1 u1 u2 y1 hS.1).2.2
      dsimp only [h_from, opToCalibratedAffine, atlasCoord]
      rw [hcEq, haEq]
      have hS2eq : O_s.phiY (r2 u1) (r2 u2) y1 = y2 := hS'.2
      dsimp only [opToCalibratedAffine] at hAff1 hAff2
      exact ⟨by rw [← hS2eq]; exact hCoc1.trans hCoc2.symm,
        by rw [← hS2eq]; linear_combination hAff2 - hAff1⟩,
    by
      filter_upwards [hR2.2.2.2.2.1, (h3c1b_cal hOs).2.2.2.2.1] with x hNx hSkyL
      refine ⟨fun a z => (a, z), fun b z => (b, z), fun a b z => ?_⟩
      rcases (hNx a b z).1 with ⟨u, hu, hSu⟩
      have hU : atlasCoord Q'.phiY (Q'.Q x a b z) u ∈ Q'.UY u := (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hu)
      refine ⟨⟨(u, atlasCoord Q'.phiY (Q'.Q x a b z) u), ⟨hu, rfl⟩, hU, hSu⟩,
        fun u' j hu' _ hIn hQIn => ?_⟩
      have hSu' := ((hNx a b z).2 u' hu').1
      have hTauEq := ((hNx a b z).2 u' hu').2
      have hInS : AtlasInChart O_s.OY (O_s.Q x a b z) (r2 u') := (h3c1b_same_symm hAs hSu').1
      have hEqU : atlasCoord O_s.phiY (O_s.Q x a b z) (r2 u') = atlasCoord Q'.phiY (Q'.Q x a b z) u' :=
        (h3c1b_same_symm hAs hSu').2
      dsimp only [h_from, opToCalibratedAffine]
      rw [hTauEq, ← hEqU]
      exact hSkyL.2.2.2.1 a b z (r2 u') j hInS hQIn⟩

private lemma h3c1b_build_tau2_r
    {Λ : ℂ} {m n k : ℕ}
    {O_s : IndependentOperatorTuple (Fin m)} {O_t : IndependentOperatorTuple (Fin n)}
    {Q' : IndependentOperatorTuple (Fin k)} {r2 : Fin k → Fin m}
    {h_leg : CalibratedAffineHom (Fin m) (Fin n)} {h_from_r2 : CalibratedAffineHom (Fin k) (Fin m)}
    {x₂ : MPt}
    (hOs : IsIndependentOperatorObjectV2 Λ O_s) (hOt : IsIndependentOperatorObjectV2 Λ O_t)
    (hQ' : IsIndependentOperatorObjectV2 Λ Q')
    (hR2 : IsOpFiniteRefinementV2 O_s Q' r2)
    (hFull : ∀ u1 u2 y, y ∈ O_s.OY (r2 u1) (r2 u2) → y ∈ Q'.UY u1 →
      O_s.phiY (r2 u1) (r2 u2) y ∈ Q'.UY u2 → y ∈ Q'.OY u1 u2)
    (hUySub : ∀ u, Q'.UY u ⊆ h_leg.Vsrc (r2 u))
    (hNearX : h4IsOpRefinementNear O_s Q' r2 x₂)
    (hLeg : IsCalibratedAffineComparison (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg)
    (_hLegb : h_leg.base = id)
    (hFromb : h_from_r2.base = id) (hFromVs : h_from_r2.Vsrc = Q'.UY)
    (hFromf : h_from_r2.f = (fun p => (r2 p.1, p.2)))
    (hFromU : ∀ u j y, h_from_r2.unit u j y = O_s.cY (r2 u) j y)
    (hFromSh : ∀ u j y, h_from_r2.shift u j y = O_s.u1Shift (r2 u) j y)
    (hInvSky0 : ∀ a b z, ∃ a' b' z', AtlasMapsTo O_t.OY O_t.phiY O_s.OY O_s.phiY h_leg.Vtgt h_leg.fInv
      (O_t.Q 0 a b z) (O_s.Q 0 a' b' z'))
    (hInvSkyX : ∀ a b z, ∃ a' b' z', AtlasMapsTo O_t.OY O_t.phiY O_s.OY O_s.phiY h_leg.Vtgt h_leg.fInv
      (O_t.Q x₂ a b z) (O_s.Q x₂ a' b' z')) :
    ∃ h_tau2_r : CalibratedAffineHom (Fin k) (Fin n),
      IsCalibratedAffineComparison (opToCalibratedAffine Q') (opToCalibratedAffine O_t) h_tau2_r ∧
      h_tau2_r.base = h_leg.base ∧
      h_tau2_r.Vsrc = Q'.UY ∧
      (∀ b, h_tau2_r.Vtgt b ⊆ h_leg.Vtgt b) ∧
      (∀ u y, h_tau2_r.f (u, y) = h_leg.f (r2 u, y)) ∧
      (∀ u b, h_tau2_r.unit u b = h_leg.unit (r2 u) b) ∧
      (∀ b w, w ∈ h_tau2_r.Vtgt b →
        AtlasSame O_s.OY O_s.phiY (h_leg.fInv (b, w)) (r2 (h_tau2_r.fInv (b, w)).1, (h_tau2_r.fInv (b, w)).2)) ∧
      (∀ a b z j, AtlasInChart O_t.OY (O_t.Q x₂ a b z) j →
        atlasCoord O_t.phiY (O_t.Q x₂ a b z) j ∈ h_leg.Vtgt j →
        atlasCoord O_t.phiY (O_t.Q x₂ a b z) j ∈ h_tau2_r.Vtgt j) ∧
      (∀ x, h4c2c_affineSkyMapAt (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg x →
        h4IsOpRefinementNear O_s Q' r2 x →
        h4c2c_affineSkyMapAt (opToCalibratedAffine Q') (opToCalibratedAffine O_t) h_tau2_r x) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine Q') (opToCalibratedAffine O_t)
        h_tau2_r (h4CompAffHom (opToCalibratedAffine O_s) h_from_r2 h_leg) := by
  have hAs := h3c1b_at hOs; have hAt := h3c1b_at hOt; have hAq := h3c1b_at hQ'
  have hNear0 := (h3c1b_near0 hR2).self_of_nhds
  let Vt : Fin n → Set (Fin 5 → ℂ) := fun b =>
    {w | w ∈ h_leg.Vtgt b ∧ ∃ u : Fin k, AtlasInChart O_s.OY (h_leg.fInv (b, w)) (r2 u) ∧
      atlasCoord O_s.phiY (h_leg.fInv (b, w)) (r2 u) ∈ Q'.UY u}
  have hVtO : ∀ b, IsOpen (Vt b) := fun b => isOpen_iff_mem_nhds.mpr fun w ⟨hwT, u, hInU, hInVs⟩ => by
    have hHol := h3c1b_atlasMap_hol_at hAs (fun j => (hLeg.2.2.2.2.1.1 j).1) hLeg.2.2.2.2.2.2.1 hwT hInU
    filter_upwards [hHol.1, hHol.2.continuousAt.preimage_mem_nhds ((hAq.1 u).mem_nhds hInVs)] with w' h1 h2
    exact ⟨h1.1, u, h1.2, h2⟩
  let u0 : Fin k := Classical.choice (by rcases (hNear0.1 false false (0, 0)).1 with ⟨u, _⟩; exact ⟨u⟩)
  let fInv_r : Fin n × (Fin 5 → ℂ) → Fin k × (Fin 5 → ℂ) := fun p =>
    if h : ∃ u : Fin k, AtlasInChart O_s.OY (h_leg.fInv p) (r2 u) ∧ atlasCoord O_s.phiY (h_leg.fInv p) (r2 u) ∈ Q'.UY u then
      let u := Classical.choose h; (u, atlasCoord O_s.phiY (h_leg.fInv p) (r2 u))
    else (u0, 0)
  have hfInv_spec : ∀ b w, w ∈ Vt b →
      (fInv_r (b, w)).2 ∈ Q'.UY (fInv_r (b, w)).1 ∧
      AtlasSame O_s.OY O_s.phiY (h_leg.fInv (b, w)) (r2 (fInv_r (b, w)).1, (fInv_r (b, w)).2) := by
    intro b w hw; have hex := hw.2; have hsp := Classical.choose_spec hex
    simpa [fInv_r, dite_eq_left hex] using ⟨hsp.2, hsp.1, rfl⟩
  have hSameLift : ∀ u1 u2 y1 y2, y1 ∈ Q'.UY u1 → y2 ∈ Q'.UY u2 →
      AtlasSame O_s.OY O_s.phiY (r2 u1, y1) (r2 u2, y2) → AtlasSame Q'.OY Q'.phiY (u1, y1) (u2, y2) := by
    intro u1 u2 y1 y2 hy1 hy2 hS
    have hO : y1 ∈ Q'.OY u1 u2 := hFull u1 u2 y1 hS.1 hy1 (hS.2.symm ▸ hy2)
    exact ⟨hO, (hR2.2.2.2.2.2.2.1 u1 u2 y1 hO).1.trans hS.2⟩
  have hSamePush : ∀ u1 u2 y1 y2, AtlasSame Q'.OY Q'.phiY (u1, y1) (u2, y2) →
      AtlasSame O_s.OY O_s.phiY (r2 u1, y1) (r2 u2, y2) := by
    intro u1 u2 y1 y2 hS
    have hO : y1 ∈ O_s.OY (r2 u1) (r2 u2) := (hR2.2.1 u1 u2).1 hS.1
    exact ⟨hO, (hR2.2.2.2.2.2.2.1 u1 u2 y1 hS.1).1.symm.trans hS.2⟩
  have hVt_at : ∀ x, h4IsOpRefinementNear O_s Q' r2 x →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O_t.OY O_t.phiY O_s.OY O_s.phiY h_leg.Vtgt h_leg.fInv
        (O_t.Q x a b z) (O_s.Q x a' b' z')) →
      ∀ a b z j, AtlasInChart O_t.OY (O_t.Q x a b z) j →
        atlasCoord O_t.phiY (O_t.Q x a b z) j ∈ h_leg.Vtgt j →
        atlasCoord O_t.phiY (O_t.Q x a b z) j ∈ Vt j := by
    intro x hNx hInv a b z j hj hwT
    rcases hInv a b z with ⟨a', b', z', p0, hp0S, hp0V, hp0F⟩
    rcases ((hNx.self_of_nhds).1 a' b' z').1 with ⟨u, hu, hSu⟩
    have hU : atlasCoord Q'.phiY (Q'.Q x a' b' z') u ∈ Q'.UY u := (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hu)
    have hSf := hLeg.2.2.2.2.2.2.1.1 (j, atlasCoord O_t.phiY (O_t.Q x a b z) j) p0 hwT hp0V
      (h3c1b_same_trans hAt (h3c1b_same_symm hAt (⟨hj, rfl⟩ : AtlasSame O_t.OY O_t.phiY (O_t.Q x a b z) (j, atlasCoord O_t.phiY (O_t.Q x a b z) j))) hp0S)
    have hSfin := h3c1b_same_trans hAs (h3c1b_same_trans hAs hSf hp0F) (h3c1b_same_symm hAs hSu)
    exact ⟨hwT, u, hSfin.1, by rw [show atlasCoord O_s.phiY (h_leg.fInv (j, atlasCoord O_t.phiY (O_t.Q x a b z) j)) (r2 u) = atlasCoord Q'.phiY (Q'.Q x a' b' z') u from hSfin.2]; exact hU⟩
  let h_r : CalibratedAffineHom (Fin k) (Fin n) :=
    { base := h_leg.base, Vsrc := Q'.UY, Vtgt := Vt,
      f := fun p => h_leg.f (r2 p.1, p.2), fInv := fInv_r,
      unit := fun u b => h_leg.unit (r2 u) b, shift := fun u b => h_leg.shift (r2 u) b }
  have hSkyMap_pt : ∀ x, h4c2c_affineSkyMapAt (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg x →
      (∀ ab1 ab2 z,
        (∃ u, AtlasInChart Q'.OY (Q'.Q x ab1 ab2 z) u ∧
          AtlasSame O_s.OY O_s.phiY (r2 u, atlasCoord Q'.phiY (Q'.Q x ab1 ab2 z) u) (O_s.Q x ab1 ab2 z)) ∧
        (∀ u, AtlasInChart Q'.OY (Q'.Q x ab1 ab2 z) u →
          AtlasSame O_s.OY O_s.phiY (r2 u, atlasCoord Q'.phiY (Q'.Q x ab1 ab2 z) u) (O_s.Q x ab1 ab2 z) ∧
          Q'.tau x ab1 ab2 z u = O_s.tau x ab1 ab2 z (r2 u))) →
      h4c2c_affineSkyMapAt (opToCalibratedAffine Q') (opToCalibratedAffine O_t) h_r x := by
    intro x ⟨r1, r2m, hM⟩ hNx
    refine ⟨r1, r2m, fun a b z => ?_⟩
    rcases hM a b z with ⟨⟨p0, hp0S, hp0V, hp0F⟩, hTau⟩
    rcases (hNx a b z).1 with ⟨u, hu, hSu⟩
    have hU : atlasCoord Q'.phiY (Q'.Q x a b z) u ∈ Q'.UY u := (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hu)
    refine ⟨⟨(u, atlasCoord Q'.phiY (Q'.Q x a b z) u), ⟨hu, rfl⟩, hU,
      h3c1b_same_trans hAt (hLeg.2.2.2.2.2.1.1 (r2 u, _) p0 (hUySub u hU) hp0V (h3c1b_same_trans hAs hSu hp0S)) hp0F⟩,
      fun u' j hu' hy' hInJ hQInJ => ?_⟩
    have hSu' := ((hNx a b z).2 u' hu').1
    have hTauEq := ((hNx a b z).2 u' hu').2
    have hInS : AtlasInChart O_s.OY (O_s.Q x a b z) (r2 u') := (h3c1b_same_symm hAs hSu').1
    have hEqC : atlasCoord O_s.phiY (O_s.Q x a b z) (r2 u') = atlasCoord Q'.phiY (Q'.Q x a b z) u' :=
      (h3c1b_same_symm hAs hSu').2
    have hTauQ := hTau (r2 u') j hInS (hEqC.symm ▸ hUySub u' hy')
      (by dsimp only [h_r, opToCalibratedAffine] at hInJ ⊢; rw [hEqC]; exact hInJ) hQInJ
    dsimp only [h_r, opToCalibratedAffine]
    rw [hTauEq, ← hEqC]; exact hTauQ
  have hCmp : IsCalibratedAffineComparison (opToCalibratedAffine Q') (opToCalibratedAffine O_t) h_r := by
    refine ⟨hLeg.1, hLeg.2.1, hLeg.2.2.1,
      ⟨fun u => ⟨hAq.1 u, Subset.rfl⟩, fun p ⟨a, b, z, hp⟩ => by
        subst hp; rcases (hNear0.1 a b z).1 with ⟨u, hu, _⟩
        exact ⟨(u, atlasCoord Q'.phiY (Q'.Q 0 a b z) u), ⟨hu, rfl⟩, (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hu)⟩⟩,
      ⟨fun j => ⟨hVtO j, fun _ hw => (hLeg.2.2.2.2.1.1 j).2 hw.1⟩, fun p ⟨a, b, z, hp⟩ => by
        subst hp; rcases hLeg.2.2.2.2.1.2 (O_t.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨⟨j, w⟩, hSw, hwV⟩
        have hEqW : w = atlasCoord O_t.phiY (O_t.Q 0 a b z) j := hSw.2.symm
        exact ⟨(j, w), hSw, hEqW ▸ hVt_at 0 (h3c1b_near0 hR2) hInvSky0 a b z j hSw.1 (hEqW ▸ hwV)⟩⟩,
      ⟨fun p q hp hq hS => hLeg.2.2.2.2.2.1.1 (r2 p.1, p.2) (r2 q.1, q.2) (hUySub p.1 hp) (hUySub q.1 hq) (hSamePush _ _ _ _ hS),
       fun p hp => hLeg.2.2.2.2.2.1.2 (r2 p.1, p.2) (hUySub p.1 hp)⟩,
      ⟨fun p q hp hq hS => by
        have hp' := hfInv_spec p.1 p.2 hp; have hq' := hfInv_spec q.1 q.2 hq
        exact hSameLift _ _ _ _ hp'.1 hq'.1
          (h3c1b_same_trans hAs (h3c1b_same_symm hAs hp'.2)
            (h3c1b_same_trans hAs (hLeg.2.2.2.2.2.2.1.1 p q hp.1 hq.1 hS) hq'.2)),
       fun p hp => by
        have hsp := hfInv_spec p.1 p.2 hp; set u := (fInv_r p).1
        have hHol := h3c1b_atlasMap_hol_at hAs (fun j => (hLeg.2.2.2.2.1.1 j).1) hLeg.2.2.2.2.2.2.1 hp.1 hsp.2.1
        have hEvU : ∀ᶠ w in 𝓝 p.2, atlasCoord O_s.phiY (h_leg.fInv (p.1, w)) (r2 u) ∈ Q'.UY u :=
          hHol.2.continuousAt.preimage_mem_nhds ((hAq.1 u).mem_nhds (hsp.2.2.symm ▸ hsp.1))
        have hEv : ∀ᶠ w in 𝓝 p.2, AtlasInChart Q'.OY (fInv_r (p.1, w)) u ∧
            atlasCoord Q'.phiY (fInv_r (p.1, w)) u = atlasCoord O_s.phiY (h_leg.fInv (p.1, w)) (r2 u) := by
          filter_upwards [(hVtO p.1).mem_nhds hp, hHol.1, hEvU] with w hw hH hUw
          have hspw := hfInv_spec p.1 w hw
          have hSq := hSameLift _ u _ _ hspw.1 hUw (h3c1b_same_trans hAs (h3c1b_same_symm hAs hspw.2) ⟨hH.2, rfl⟩)
          exact ⟨hSq.1, hSq.2⟩
        exact ⟨u, hEv.mono fun _ h => h.1, hHol.2.congr_of_eventuallyEq (hEv.mono fun _ h => h.2)⟩⟩,
      fun p q ⟨p0, hp0S, hp0V, hp0F⟩ => by
        have hMp : AtlasMapsTo O_s.OY O_s.phiY O_t.OY O_t.phiY h_leg.Vsrc h_leg.f (r2 p0.1, p0.2) q :=
          ⟨(r2 p0.1, p0.2), h3c1b_same_refl hAs ((hR2.1 p0.1).2.1 hp0V), hUySub p0.1 hp0V, hp0F⟩
        rcases hLeg.2.2.2.2.2.2.2.1 _ _ hMp with ⟨q0, hq0S, hq0V, hq0F⟩
        have hq0Vt : q0.2 ∈ Vt q0.1 := ⟨hq0V, p0.1, hq0F.1,
          by rw [show atlasCoord O_s.phiY (h_leg.fInv (q0.1, q0.2)) (r2 p0.1) = p0.2 from hq0F.2]; exact hp0V⟩
        have hsp := hfInv_spec q0.1 q0.2 hq0Vt
        exact ⟨q0, hq0S, hq0Vt,
          h3c1b_same_trans hAq (hSameLift _ p0.1 _ p0.2 hsp.1 hp0V (h3c1b_same_trans hAs (h3c1b_same_symm hAs hsp.2) hq0F))
            (h3c1b_same_symm hAq hp0S)⟩,
      fun p q ⟨q0, hq0S, hq0V, hq0F⟩ => by
        have hsp := hfInv_spec q0.1 q0.2 hq0V
        have hMp : AtlasMapsTo O_t.OY O_t.phiY O_s.OY O_s.phiY h_leg.Vtgt h_leg.fInv q (r2 (fInv_r q0).1, (fInv_r q0).2) :=
          ⟨q0, hq0S, hq0V.1, hsp.2⟩
        rcases hLeg.2.2.2.2.2.2.2.2.1 _ _ hMp with ⟨p0, hp0S, hp0V, hp0F⟩
        exact ⟨fInv_r q0, h3c1b_same_symm hAq hq0F, hsp.1,
          h3c1b_same_trans hAt (hLeg.2.2.2.2.2.1.1 (r2 (fInv_r q0).1, (fInv_r q0).2) p0 (hUySub _ hsp.1) hp0V hp0S) hp0F⟩,
      fun u b =>
        let hH := hLeg.2.2.2.2.2.2.2.2.2.1 (r2 u) b
        ⟨hH.1.mono fun y hy => ⟨hUySub u hy.1, hy.2⟩, hH.2.mono fun y hy => ⟨hUySub u hy.1, hy.2⟩⟩,
      fun u y b hy hIn => by
        have hC := hLeg.2.2.2.2.2.2.2.2.2.2.1 (r2 u) y b (hUySub u hy) hIn
        exact ⟨hC.1, fun w => by dsimp only [opToCalibratedAffine]; rw [hR2.2.2.2.2.2.2.2.1 u y hy]; exact hC.2 w⟩,
      fun u1 u2 b1 b2 y1 y2 hy1 hy2 hS hIn1 hIn2 => by
        have hCoc := hLeg.2.2.2.2.2.2.2.2.2.2.2.1 (r2 u1) (r2 u2) b1 b2 y1 y2
          (hUySub u1 hy1) (hUySub u2 hy2) (hSamePush _ _ _ _ hS) hIn1 hIn2
        dsimp only [h_r, opToCalibratedAffine]
        rw [(hR2.2.2.2.2.2.2.1 u1 u2 y1 hS.1).2.1, (hR2.2.2.2.2.2.2.1 u1 u2 y1 hS.1).2.2]; exact hCoc,
      by
        filter_upwards [hLeg.2.2.2.2.2.2.2.2.2.2.2.2, hR2.2.2.2.2.1] with x hx1 hx2
        exact hSkyMap_pt x hx1 hx2⟩
  have hGermEq : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q') (opToCalibratedAffine O_t)
      h_r (h4CompAffHom (opToCalibratedAffine O_s) h_from_r2 h_leg) := by
    let h2 := h4CompAffHom (opToCalibratedAffine O_s) h_from_r2 h_leg
    have hU2 : ∀ u y, y ∈ Q'.UY u → y ∈ h2.Vsrc u := fun u y hy =>
      ⟨hFromVs.symm ▸ hy, r2 u,
       by rw [hFromf]; show y ∈ O_s.OY (r2 u) (r2 u); rw [(hAs.2.2.1 (r2 u)).1]; exact (hR2.1 u).2.1 hy,
       by rw [hFromf]; dsimp only [atlasCoord, opToCalibratedAffine]; rw [(hAs.2.2.1 (r2 u)).2 y ((hR2.1 u).2.1 hy)]; exact hUySub u hy⟩
    have hSameF : ∀ u y, y ∈ Q'.UY u → AtlasSame O_t.OY O_t.phiY (h_r.f (u, y)) (h2.f (u, y)) := by
      intro u y hy
      have hEx : ∃ j, AtlasInChart O_s.OY (h_from_r2.f (u, y)) j ∧ atlasCoord O_s.phiY (h_from_r2.f (u, y)) j ∈ h_leg.Vsrc j :=
        (hU2 u y hy).2
      have hEqF : h2.f (u, y) = h_leg.f (hEx.choose, atlasCoord O_s.phiY (h_from_r2.f (u, y)) hEx.choose) := by
        dsimp only [h2, h4CompAffHom, opToCalibratedAffine]; rw [dite_eq_left hEx]
      rw [hEqF]
      exact hLeg.2.2.2.2.2.1.1 (r2 u, y) (hEx.choose, atlasCoord O_s.phiY (h_from_r2.f (u, y)) hEx.choose)
        (hUySub u hy) hEx.choose_spec.2 (h3c1b_same_of_f hFromf hEx.choose_spec.1)
    refine ⟨Filter.Eventually.of_forall fun u => by simp [h4CompAffHom, h_r, hFromb],
      Q'.UY, hCmp.2.2.2.1,
      fun p hp => ⟨hp, let ⟨p0, hpS, hpU⟩ := hp; ⟨p0, hpS, hU2 p0.1 p0.2 hpU⟩⟩,
      fun p q _ => ⟨fun ⟨p0, hpS, hpU, hpF⟩ => ⟨p0, hpS, hU2 p0.1 p0.2 hpU, h3c1b_same_trans hAt (h3c1b_same_symm hAt (hSameF p0.1 p0.2 hpU)) hpF⟩,
        fun ⟨p0, hpS, hpV2, hpF2⟩ =>
          have hpU : p0.2 ∈ Q'.UY p0.1 := hFromVs ▸ hpV2.1
          ⟨p0, hpS, hpU, h3c1b_same_trans hAt (hSameF p0.1 p0.2 hpU) hpF2⟩⟩,
      fun i i2 j y y2 hy1 hy2 _ hS hIn1 hIn2 => ?_⟩
    have hEx : ∃ j0, AtlasInChart O_s.OY (h_from_r2.f (i2, y2)) j0 ∧ atlasCoord O_s.phiY (h_from_r2.f (i2, y2)) j0 ∈ h_leg.Vsrc j0 := hy2.2
    set j0 := hEx.choose; set w0 := atlasCoord O_s.phiY (h_from_r2.f (i2, y2)) j0
    have hEqF : h2.f (i2, y2) = h_leg.f (j0, w0) := by dsimp only [h2, h4CompAffHom, opToCalibratedAffine]; rw [dite_eq_left hEx]
    have hEqU : h2.unit i2 j y2 = h_leg.unit j0 j w0 * O_s.cY (r2 i2) j0 y2 := by
      dsimp only [h2, h4CompAffHom, opToCalibratedAffine]; rw [dite_eq_left hEx, hFromU]
    have hEqSh : h2.shift i2 j y2 = (h_leg.unit j0 j w0)⁻¹ * O_s.u1Shift (r2 i2) j0 y2 + h_leg.shift j0 j w0 := by
      dsimp only [h2, h4CompAffHom, opToCalibratedAffine]; rw [dite_eq_left hEx, hFromSh]
    have hS1 : AtlasSame O_s.OY O_s.phiY (r2 i, y) (r2 i2, y2) := hSamePush i i2 y y2 hS
    have hS2 : AtlasSame O_s.OY O_s.phiY (r2 i2, y2) (j0, w0) := h3c1b_same_of_f hFromf hEx.choose_spec.1
    have hS12 := h3c1b_same_trans hAs hS1 hS2
    have hCoc := hLeg.2.2.2.2.2.2.2.2.2.2.2.1 (r2 i) j0 j j y w0 (hUySub i hy1) hEx.choose_spec.2 hS12 hIn1 (hEqF ▸ hIn2)
    have hInJ : atlasCoord O_t.phiY (h_leg.f (r2 i, y)) j ∈ O_t.UY j := (hAt.2.1 j _).2 (hAt.2.2.2.2.1 _ j hIn1)
    have hCt1 : O_t.cY j j (atlasCoord O_t.phiY (h_leg.f (r2 i, y)) j) = 1 := (h3c1b_cal hOt).1.2.1.1.2.1 j _ hInJ
    have hAt0 : O_t.u1Shift j j (atlasCoord O_t.phiY (h_leg.f (r2 i, y)) j) = 0 :=
      (h3c1b_cal hOt).2.2.2.1.2.1 j _ hInJ
    have hS2' : O_s.phiY (r2 i) (r2 i2) y ∈ O_s.OY (r2 i2) j0 := by rw [hS1.2]; exact hS2.1
    have hCocS := (h3c1b_cal hOs).1.2.1.1.2.2 (r2 i) (r2 i2) j0 y hS1.1 hS2'
    have hAffS := (h3c1b_cal hOs).2.2.2.1.2.2 (r2 i) (r2 i2) j0 y hS1.1 hS2'
    dsimp only [opToCalibratedAffine] at hCocS hAffS
    rw [hS1.2] at hCocS hAffS
    have hcEq := (hR2.2.2.2.2.2.2.1 i i2 y hS.1).2.1
    have haEq := (hR2.2.2.2.2.2.2.1 i i2 y hS.1).2.2
    have hCoc' := hCoc
    dsimp only [opToCalibratedAffine] at hCoc'
    have hC1 : h_leg.unit j0 j w0 * O_s.cY (r2 i) j0 y = h_leg.unit (r2 i) j y := by simpa [hCt1] using hCoc'.1
    have hC2 : (h_leg.unit j0 j w0)⁻¹ * O_s.u1Shift (r2 i) j0 y + h_leg.shift j0 j w0 = h_leg.shift (r2 i) j y := by
      simpa [hCt1, hAt0] using hCoc'.2
    rw [show (h4CompAffHom (opToCalibratedAffine O_s) h_from_r2 h_leg).unit i2 j y2 = _ from hEqU,
      show (h4CompAffHom (opToCalibratedAffine O_s) h_from_r2 h_leg).shift i2 j y2 = _ from hEqSh]
    dsimp only [opToCalibratedAffine, h_r]
    rw [hcEq, haEq]
    refine ⟨by rw [mul_assoc, hCocS, hC1], ?_⟩
    rw [mul_inv, mul_assoc, ← hC2]
    have hA' : O_s.u1Shift (r2 i) j0 y =
        O_s.u1Shift (r2 i2) j0 y2 + (O_s.cY (r2 i2) j0 y2)⁻¹ * O_s.u1Shift (r2 i) (r2 i2) y := hAffS
    linear_combination -(h_leg.unit j0 j w0)⁻¹ * hA'
  exact ⟨h_r, hCmp, rfl, rfl, fun _ _ hw => hw.1, fun _ _ => rfl, fun _ _ => rfl,
    fun b w hw => (hfInv_spec b w hw).2, hVt_at x₂ hNearX hInvSkyX,
    fun x hx1 hx2 => hSkyMap_pt x hx1 hx2.self_of_nhds.1, hGermEq⟩

theorem S_j_6e_h3c1b1_moving_root_and_recenter_leg_v1_v1
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1) :
    T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1 :=
  ⟨fun O O' ref x old hO hO' hRef hSkyO hSkyO' hNear =>
     h3c1b_clause1 hh3m2 O O' ref x old hO hO' hRef hSkyO hSkyO' hNear,
   fun L W_L hF_L F ρ E φ ψ K old₁_x old₂_x hO₁ hO₂ hhb hL hWLo h0WL hWL hSky1 hSky2 hFan hF0 hOpb hSkyPb hBall hPhiPsi hFderiv =>
     h3c1b_clause2 hGluing hh3m2 L W_L hF_L F ρ E φ ψ K old₁_x old₂_x hO₁ hO₂ hhb hL hWLo h0WL hWL hSky1 hSky2 hFan hF0 hOpb hSkyPb hBall hPhiPsi hFderiv,
   ⟨fun hOs hQ' hR2 hFull => h3c1b_build_from_r2 hOs hQ' hR2 hFull,
    fun hOs hOt hQ' hR2 hFull hUySub hNearX hLeg hLegb hFb hFV hFf hFU hFSh hInv0 hInvX =>
      h3c1b_build_tau2_r hOs hOt hQ' hR2 hFull hUySub hNearX hLeg hLegb hFb hFV hFf hFU hFSh hInv0 hInvX⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
