module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c5_nested_tgt_root_swap_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c5_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c5_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3c5_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3c5_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3c5_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3c5_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3c5_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by fin_cases k <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)

private lemma h3c5_p1 (σ τ : P1P1Chart) (q : ℂ × ℂ) (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨by by_cases he : σ.1 = τ.1; · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
   by by_cases he : σ.2 = τ.2; · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩

private lemma h3c5_cinv (σ τ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord τ σ (p1p1Coord σ τ q) = q :=
  Prod.ext (by by_cases he : σ.1 = τ.1 <;> simp [p1p1Coord, p1FactorCoord, he, Ne.symm, inv_inv])
    (by by_cases he : σ.2 = τ.2 <;> simp [p1p1Coord, p1FactorCoord, he, Ne.symm, inv_inv])

private lemma h3c5_cne (σ τ : P1P1Chart) (q : ℂ × ℂ) (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    (τ.1 ≠ σ.1 → (p1p1Coord σ τ q).1 ≠ 0) ∧ (τ.2 ≠ σ.2 → (p1p1Coord σ τ q).2 ≠ 0) :=
  ⟨fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h1 (Ne.symm h))],
   fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h2 (Ne.symm h))]⟩

private lemma h3c5_phc (y : Fin 5 → ℂ) (t : ℂ) (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h3c5_phs (y : Fin 5 → ℂ) (s t : ℂ) :
    f1ContactToPhase y (s * t) = ((f1ContactToPhase y t).1, s • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (by ext k; fin_cases k <;> simp [f1ContactToPhase, mul_assoc])

private lemma h3c5_ov_flip {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) {x : MPt} (hSky : h4HasLocalSkyModuleDataV1 O x) (i j : ι) (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ opModDomOv O x i j) :
    (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j i := by
  have hA := (h3c5_cal hO).1.1; have hCon := (h3c5_cal hO).1.2.1
  rcases hSky with ⟨WO, hWOn, _, _, hWOat⟩
  obtain ⟨hSkyO, _, hModO⟩ := hWOat x (mem_of_mem_nhds hWOn)
  let σ := O.modPatch i; let τ := O.modPatch j
  have htne : pt.2 ≠ 0 := ((hModO.1 i).2 pt hpt.1).1
  have hS := hSkyO.1 σ.1 σ.2 pt.1 τ.1 τ.2 (p1p1Coord σ τ pt.1) (h3c5_p1 σ τ pt.1 hpt.2.1 hpt.2.2.1)
  have hSi := h3c5_same_trans hA (h3c5_same_symm hA hS)
    (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))
  have hSj := h3c5_same_trans hA (h3c5_same_symm hA hS)
    (⟨hpt.2.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (j, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) j))
  have hy : atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i ∈ O.OY i j := by
    simpa [h3c5_phc _ pt.2 htne] using (hO.2.2.2.2.2.1 i j).1 hpt.2.2.2.2.2.1
  have hphi := (hA.2.2.2.2.2.2.1 _ i j _ hpt.2.2.2.1 hy).2.trans hSj.2.symm
  have hmap := (hO.2.2.2.2.2.1 i j).2 hpt.2.2.2.2.2.1
  have hsymp : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2) =
      f1ContactToPhase (O.phiY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))
        ((O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i))⁻¹ * pt.2) := by
    rw [f1ContactSymplect, h3c5_phc _ pt.2 htne]; rfl
  rw [hsymp] at hmap
  have hcne : O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) ≠ 0 :=
    right_ne_zero_of_mul_eq_one ((hCon.1.2.2 i j i _ hy (hA.2.2.2.2.1 i j hy)).trans (hCon.1.2.1 i _ ((hA.2.1 i j).2 hy)))
  have hOji := (hO.1.2.1 j i).2.1 _ hmap _ hcne
  have hphi' : O.phiY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) =
      atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord σ τ pt.1)) j := hphi
  rw [← h3c5_phs, mul_inv_cancel_left₀ hcne, hphi'] at hOji
  exact ⟨hpt.2.2.2.2.2.2, (h3c5_cne σ τ pt.1 hpt.2.1 hpt.2.2.1).1, (h3c5_cne σ τ pt.1 hpt.2.1 hpt.2.2.1).2,
    hSj.1, hSi.1, hOji, by show (p1p1Coord τ σ (p1p1Coord σ τ pt.1), pt.2) ∈ O.modDom x i; rw [h3c5_cinv]; exact hpt.1⟩

private lemma h3c5_ov_open {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) {x : MPt} (hSky : h4HasLocalSkyModuleDataV1 O x) (i j : ι) : IsOpen (opModDomOv O x i j) := by
  have hA := (h3c5_cal hO).1.1
  rcases hSky with ⟨WO, hWOn, _, hQholO, hWOat⟩
  have h0WO : x ∈ WO := mem_of_mem_nhds hWOn
  have hModO := (hWOat x h0WO).2.2
  rw [isOpen_iff_mem_nhds]; intro pt hpt
  let σ := O.modPatch i; let τ := O.modPatch j
  rcases hQholO σ.1 σ.2 (x, pt.1) ⟨h0WO, trivial⟩ with ⟨k, hkEv, hkD⟩
  have hki := h3c5_same_trans hA
    (h3c5_same_symm hA (⟨hkEv.self_of_nhds, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (k, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) k)))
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
  have hij := (h3c5_same_trans hA
    (h3c5_same_symm hA (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i)))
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

private lemma h3c5_scale_ov {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) {x : MPt} (hSky : h4HasLocalSkyModuleDataV1 O x) (i j : ι) (p : (ℂ × ℂ) × ℂ)
    (hp : p ∈ opModDomOv O x i j) (c : ℂ) (hc : c ≠ 0) :
    (p.1, c * p.2) ∈ opModDomOv O x i j := by
  have hModO := (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).2.2
  exact ⟨((hModO.1 i).2 p hp.1).2 c hc, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    by rw [h3c5_phs]; exact (hO.1.2.1 i j).2.1 _ hp.2.2.2.2.2.1 c hc,
    ((hModO.1 j).2 _ hp.2.2.2.2.2.2).2 c hc⟩

private lemma h3c5_dom_sub {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hRef : IsOpFiniteRefinementV2 O O' ref)
    {x : MPt} (hNear : h4IsOpRefinementNear O O' ref x) (i j : κ) (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ opModDomOv O' x i j) :
    pt ∈ opModDomOv O x (ref i) (ref j) := by
  have hA := (h3c5_cal hO).1.1
  have hNear0 := hNear.self_of_nhds
  have hmi := (hRef.1 i).1; have hmj := (hRef.1 j).1
  have hSi := (hNear0.1 (O'.modPatch i).1 (O'.modPatch i).2 pt.1).2 i hpt.2.2.2.1 |>.1
  have hSj := (hNear0.1 (O'.modPatch i).1 (O'.modPatch i).2 pt.1).2 j hpt.2.2.2.2.1 |>.1
  refine ⟨hNear0.2.2.1 i hpt.1, by rw [← hmi, ← hmj]; exact hpt.2.1, by rw [← hmi, ← hmj]; exact hpt.2.2.1,
    by rw [← hmi]; exact (h3c5_same_symm hA hSi).1, by rw [← hmi]; exact (h3c5_same_symm hA hSj).1, ?_,
    by rw [← hmi, ← hmj]; exact hNear0.2.2.1 j hpt.2.2.2.2.2.2⟩
  have hEqCoord : atlasCoord O.phiY (O.Q x (O'.modPatch i).1 (O'.modPatch i).2 pt.1) (ref i) =
      atlasCoord O'.phiY (O'.Q x (O'.modPatch i).1 (O'.modPatch i).2 pt.1) i := (h3c5_same_symm hA hSi).2
  rw [← hmi, hEqCoord]; exact (hRef.2.1 i j).2 hpt.2.2.2.2.2.1

private lemma h3c5_restrict_lifts
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {V V' : Set H3ModQ}
    (hL : OpModDomLiftsInto O x i U (h1SymbolCone V)) (hVo : IsOpen V') (hSub : V' ⊆ V) :
    OpModDomLiftsInto O x i U (h1SymbolCone V') :=
  ⟨hL.1, hL.2.1, hL.2.2.1, h3c5_cone_open hVo,
    fun _ hp => ⟨hp.2, fun _ ha => ⟨hp.1, mul_ne_zero ha hp.2⟩⟩,
    fun _ hp => hL.2.2.2.2.2.1 ⟨hSub hp.1, hp.2⟩,
    fun p hp => hL.2.2.2.2.2.2 p ⟨hSub hp.1, hp.2⟩⟩

private lemma h3c5_restrict_analytic {V V' : Set H3ModQ} {v : OpModSec}
    (hVo : IsOpen V') (hSub : V' ⊆ V) (hv : opModIsAnalytic 0 (h1SymbolCone V) v) :
    opModIsAnalytic 0 (h1SymbolCone V') v := by
  have hSubH3 : opModToH3Set (h1SymbolCone V') ⊆ opModToH3Set (h1SymbolCone V) :=
    fun _ hp => ⟨hSub hp.1, hp.2⟩
  have hOpenH3 : IsOpen (opModToH3Set (h1SymbolCone V')) := (h3c5_cone_open hVo).preimage
    (Continuous.prodMk
      (Continuous.prodMk ((continuous_apply 0).comp continuous_fst) ((continuous_apply 1).comp continuous_fst))
      continuous_snd)
  exact ⟨fun d hd pt hpt => hv.1 d hd pt ⟨hSub hpt.1, hpt.2⟩, hOpenH3,
    fun p hp a ha => ⟨hp.1, mul_ne_zero ha hp.2⟩, fun p hp => hp.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH3, fun p hp a ha => (hv.2.2.2.2.1 r).2 p (hSubH3 hp) a ha⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH3)⟩

private lemma h3c5_dom_at_target
    {ι κ : Type} {A : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 A B h k) (q : H3ModQ) (hq : q ∈ P.target) :
    ((q 0, q 1), (1 : ℂ)) ∈ B.modDom (h.base 0) P.j := by
  have hVec : (![q 0, q 1] : H3ModQ) = q := by
    ext i
    fin_cases i <;> rfl
  have hAng : (![q 0, q 1] : H3ModQ) ∈ P.target := hVec.symm ▸ hq
  have hPhase : ((q 0, q 1), (1 : ℂ)) ∈ h1SymbolCone P.target := ⟨hAng, one_ne_zero⟩
  have hSub : h1SymbolCone P.target ⊆ h4ModTgtAtV1 A B h 0 P.i P.j := P.spec.2.2.2.2.1
  exact (hSub hPhase).1.1

private lemma h3c5_rewindow_at_target
    {ι κ β : Type} [Fintype β] {A : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 A B h k)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => B) (fun _ => h.base 0)
      (fun _ j u => ((u 0, u 1), (1 : ℂ)) ∈ B.modDom (h.base 0) j))
    (q : H3ModQ) (hq : q ∈ P.target) (Vt : Set H3ModQ) (hVo : IsOpen Vt) (hVq : q ∈ Vt) :
    ∃ (t : β), Ct.index t = P.j ∧ h.base 0 ∈ Ct.X t ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball q r ⊆ Vt ∩ Ct.V t := by
  have hDom := h3c5_dom_at_target P q hq
  rcases Ct.cover (h.base 0) P.j q hDom with ⟨t, hi, hx, hqRoot⟩
  rcases Metric.isOpen_iff.mp (hVo.inter (Ct.open_angle t)) q ⟨hVq, hqRoot⟩ with ⟨r, hr, hsub⟩
  exact ⟨t, hi, hx, r, hr, hsub⟩

private lemma h3c5_physical_pair
    {ι κ : Type} {A : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 A B h k) {Us Ut : Set F1PhasePt} {Vs Vt : Set H3ModQ}
    (hs : Vs ⊆ P.source) (ht : Vt ⊆ P.target) (hMap : Set.MapsTo P.angle Vt Vs)
    (Ls : OpModDomLiftsInto A 0 P.i Us (h1SymbolCone Vs))
    (Lt : OpModDomLiftsInto B (h.base 0) P.j Ut (h1SymbolCone Vt)) :
    OpCompModPair A B h P.i P.j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
  have hSpec := P.spec
  refine ⟨Ls.2.2.2.1, Ls.2.2.2.2.1, fun _ hu => hSpec.2.2.2.1 ⟨hs hu.1, hu.2⟩,
    Lt.2.2.2.1, Lt.2.2.2.2.1, fun _ hu => hSpec.2.2.2.2.1 ⟨ht hu.1, hu.2⟩, fun u hu => ?_⟩
  have hAng := hSpec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (ht hu.1)
  have hEq : ![P.angle ![u.1.1, u.1.2] 0, P.angle ![u.1.1, u.1.2] 1] =
      P.angle ![u.1.1, u.1.2] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨(P.angle ![u.1.1, u.1.2] 0, P.angle ![u.1.1, u.1.2] 1),
    ⟨by simpa [hEq] using hMap hu.1, hu.2⟩, by simpa using hAng.2.2⟩

private lemma h3c5_restrict_germ
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {V V' : Set H3ModQ} {p : (ℂ × ℂ) × ℂ}
    (hSub : V' ⊆ V) (L : OpModDomLiftsInto O x i U (h1SymbolCone V))
    (L' : OpModDomLiftsInto O x i U (h1SymbolCone V'))
    (hp : p ∈ h1SymbolCone V) (hp' : p ∈ h1SymbolCone V')
    (v : OpModSec) (hv : opModIsAnalytic 0 (h1SymbolCone V) v)
    (hv' : opModIsAnalytic 0 (h1SymbolCone V') v) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
          ⟨U, _, L, hp, ⟨v, hv⟩⟩ : H1RootGermV1 O x i p) =
      Quot.mk _ ⟨U, _, L', hp', ⟨v, hv'⟩⟩ :=
  Quot.sound ⟨U, h1SymbolCone V', L', hp', Subset.rfl, Subset.rfl,
    fun _ hu => ⟨hSub hu.1, hu.2⟩, Subset.rfl, ⟨v, hv'⟩, ⟨v, hv'⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

private lemma h3c5_single_angular
    {ι β : Type} [Fintype β] {O : IndependentOperatorTuple ι} {x : MPt}
    {r : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O) (fun _ => x) r)
    (t : β) (htX : x ∈ C.X t) {j : ι} (htIdx : C.index t = j)
    {p : (ℂ × ℂ) × ℂ} {hp : p ∈ h1SymbolCone (C.V t)}
    (v : H1RootGermRepV1 O x j p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C htX htIdx) x (Set.mem_singleton _)
      p hp (Quot.mk _ v) =
    h1GermAngularReadV1 (C.line t) x htX p hp (Quot.mk _ (htIdx ▸ v)) := by
  cases htIdx
  rfl

/-- Re-window in the old target atlas. Use only its slit law and analytic
restriction of the original module map; no new arrow is chosen. -/
private lemma h3c5_window_transfer
    {α₁ β₁ : Type} [Fintype α₁] [Fintype β₁]
    {m n k2 : ℕ}
    {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (hFlatEq : Ct2.flat (c.affHom.base 0) = Ct1.flat (c.affHom.base 0))
    (hReadEq : ∀ (t1 : β₁) (t2 : Fin k2)
      (ht1X : c.affHom.base 0 ∈ Ct1.X t1) (ht2X : c.affHom.base 0 ∈ Ct2.X t2)
      (hIdx : Ct2.index t2 = Ct1.index t1)
      (Vt' : Set H3ModQ) (Ut : Set F1PhasePt) (pt : (ℂ × ℂ) × ℂ)
      (hLt' : OpModDomLiftsInto O₂' (c.affHom.base 0) (Ct2.index t2) Ut (h1SymbolCone Vt'))
      (hpt' : pt ∈ h1SymbolCone Vt') (hp1 : pt ∈ h1SymbolCone (Ct1.V t1))
      (hp2 : pt ∈ h1SymbolCone (Ct2.V t2)) (w : OpModSec)
      (hw' : opModIsAnalytic 0 (h1SymbolCone Vt') w),
      h1GermAngularReadV1 (Ct2.line t2) (c.affHom.base 0) ht2X pt hp2
          (Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨w, hw'⟩⟩) =
        h1GermAngularReadV1 (Ct1.line t1) (c.affHom.base 0) ht1X pt hp1
          (Quot.mk _ (hIdx ▸
            (⟨Ut, _, hLt', hpt', ⟨w, hw'⟩⟩ :
              H1RootGermRepV1 O₂' (c.affHom.base 0) (Ct2.index t2) pt))))
    (hSlitAll : ∀ R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct1,
      h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod)
    (hFAnalytic : ∀ i j (Ws Wt : Set ((ℂ × ℂ) × ℂ)),
      OpCompModPair O₁' O₂' c.affHom i j Ws Wt →
      ∀ (v : OpModSec), opModIsAnalytic 0 Ws v → opModIsAnalytic 0 Wt (c.FMod i j v))
    (R2 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct2) :
    h4GluedSliceWindowSlitMarkComparisonV1 R2 c.FMod := by
  let x : MPt := c.affHom.base 0
  have hSpec := R2.P.spec
  have hOpenInv : ContinuousOn R2.P.angleInv R2.P.source := hSpec.2.2.2.2.2.2.1.continuousOn
  refine ⟨fun q hq => ?_, fun q hq Vs Vt hVsO hVs hVtO hVt hMap _ Us Ut Ls Lt Is It
    zs zt hzs hzt hps hpt hs ht v => ?_⟩
  · rcases h3c5_rewindow_at_target R2.P Ct1 q (R2.in_parent hq) R2.window Metric.isOpen_ball hq with
      ⟨t1, ht1Idx, ht1X, r', hr', hsub⟩
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct1 :=
      { P := R2.P, s := R2.s, t := t1, source_index := R2.source_index, target_index := ht1Idx,
        source_base := R2.source_base, target_base := ht1X, center := q, radius := r', positive_radius := hr',
        in_parent := fun u hu => R2.in_parent (hsub hu).1, in_target := fun u hu => (hsub hu).2,
        in_source := fun u hu => R2.in_source (hsub hu).1 }
    rcases (hSlitAll R1).1 q (Metric.mem_ball_self hr') with
      ⟨Vs, Vt, Us, Ut, hVsO, hVtO, hqS, hqT, hVs, hVt, hMap, hInv, hLs, hLt⟩
    exact ⟨Vs, Vt, Us, Ut, hVsO, hVtO, hqS, hqT, hVs, fun u hu => (hsub (hVt hu)).1,
      hMap, hInv, hLs, hLt⟩
  · let ps := h1RootOpMarkV1 Is zs
    let pt := h1RootOpMarkV1 It zt
    have hqVt : q ∈ Vt := by
      have hqEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [pt, hpt]
      rw [← hqEq]
      exact ht.1
    rcases h3c5_rewindow_at_target R2.P Ct1 q (R2.in_parent hq) Vt hVtO hqVt with ⟨t1, ht1Idx, ht1X, r', hr', hsub⟩
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct1 :=
      { P := R2.P, s := R2.s, t := t1, source_index := R2.source_index, target_index := ht1Idx,
        source_base := R2.source_base, target_base := ht1X, center := q, radius := r', positive_radius := hr',
        in_parent := fun u hu => R2.in_parent (hVt (hsub hu).1), in_target := fun u hu => (hsub hu).2,
        in_source := fun u hu => R2.in_source (hVt (hsub hu).1) }
    let Vt' := Metric.ball q r'
    let Vs' := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt'
    have hVt'Sub : Vt' ⊆ Vt := fun _ hu => (hsub hu).1
    have hVs'O : IsOpen Vs' := hOpenInv.isOpen_inter_preimage hSpec.2.1 Metric.isOpen_ball
    have hVs'Sub : Vs' ⊆ Vs := fun u hu => by
      rw [← (hSpec.2.2.2.2.2.2.2.2.1 u hu.1).2]
      exact hMap (hVt'Sub hu.2)
    have hLs' := h3c5_restrict_lifts Ls hVs'O hVs'Sub
    have hLt' := h3c5_restrict_lifts Lt Metric.isOpen_ball hVt'Sub
    have hv' := h3c5_restrict_analytic hVs'O hVs'Sub v.property
    have hps' : ps ∈ h1SymbolCone Vs' := ⟨⟨(hVs hs.1).1, by
      have hEq : ![ps.1.1, ps.1.2] = R2.P.angle q := by funext k; fin_cases k <;> simp [ps, hps]
      change R2.P.angleInv ![ps.1.1, ps.1.2] ∈ Metric.ball q r'
      rw [hEq, (hSpec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).2.1]
      exact Metric.mem_ball_self hr'⟩, hs.2⟩
    have hpt' : pt ∈ h1SymbolCone Vt' := ⟨by
      have hEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [pt, hpt]
      change ![pt.1.1, pt.1.2] ∈ Metric.ball q r'
      rw [hEq]
      exact Metric.mem_ball_self hr', ht.2⟩
    rcases (hSlitAll R1).2 q (Metric.mem_ball_self hr') Vs' Vt' hVs'O
      (fun u hu => hVs (hVs'Sub hu)) Metric.isOpen_ball Subset.rfl
      (fun u hu => ⟨(hSpec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).1,
        by show R2.P.angleInv (R2.P.angle u) ∈ Vt'
           rw [(hSpec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).2.1]
           exact hu⟩)
      (fun _ hu => hu.2) Us Ut hLs' hLt' Is It zs zt hzs hzt hps hpt hps' hpt' ⟨v.val, hv'⟩ with
      ⟨hf', hEq1, hEq2⟩
    have hPair := h3c5_physical_pair R2.P (fun u hu => (hVs hu).1)
      (fun u hu => R2.in_parent (hVt hu)) hMap Ls Lt
    let w := c.FMod R2.P.i R2.P.j v.val
    have hf : opModIsAnalytic 0 (h1SymbolCone Vt) w :=
      hFAnalytic R2.P.i R2.P.j _ _ hPair v.val v.property
    refine ⟨hf, ?_⟩
    have hRestrS := h3c5_restrict_germ hVs'Sub Ls hLs' hs hps' v.val v.property hv'
    have hRestrT := h3c5_restrict_germ hVt'Sub Lt hLt' ht hpt' w hf hf'
    have hTgtEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct2 R2.target_base R2.target_index)
          x (Set.mem_singleton _) (Ct2.flat x) It zt ⟨R2.in_target (hVt ht.1), ht.2⟩
          (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨w, hf⟩⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct1 R1.target_base R1.target_index)
          x (Set.mem_singleton _) (Ct1.flat x) It zt ⟨R1.in_target hpt'.1, hpt'.2⟩
          (Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨w, hf'⟩⟩) := by
      rw [hRestrT]; unfold h1GermSlitReadV1; rw [hFlatEq]; congr 1
      have hCastRead : ∀ {j : Fin n} (hEq2 : Ct2.index R2.t = j) (hEq1 : Ct1.index t1 = j)
          (L : OpModDomLiftsInto O₂' x j Ut (h1SymbolCone Vt')),
          h1GermAngularReadV1 (Ct2.line R2.t) x R2.target_base pt ⟨R2.in_target (hVt ht.1), ht.2⟩
            (Quot.mk _ (hEq2 ▸ (⟨Ut, _, L, hpt', ⟨w, hf'⟩⟩ : H1RootGermRepV1 O₂' x j pt))) =
          h1GermAngularReadV1 (Ct1.line t1) x ht1X pt ⟨R1.in_target hpt'.1, hpt'.2⟩
            (Quot.mk _ (hEq1 ▸ (⟨Ut, _, L, hpt', ⟨w, hf'⟩⟩ : H1RootGermRepV1 O₂' x j pt))) := by
        rintro _ rfl hEq1 L
        exact hReadEq t1 R2.t ht1X R2.target_base hEq1.symm Vt' Ut pt L hpt'
          ⟨R1.in_target hpt'.1, hpt'.2⟩ ⟨R2.in_target (hVt ht.1), ht.2⟩ w hf'
      exact (h3c5_single_angular Ct2 R2.t R2.target_base R2.target_index _).trans
        ((hCastRead R2.target_index ht1Idx hLt').trans
          (h3c5_single_angular Ct1 R1.t R1.target_base R1.target_index _).symm)
    rw [hTgtEq, hRestrS, hFlatEq]
    exact ⟨hEq1, hEq2⟩

/-- Keep the actual arrow and the entire source root fixed. Only its target
angular root reads and their covering windows are changed. -/
private lemma h3c5_swap_tgt_root_core
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    {Λ : ℂ} {α₁ β₁ : Type} [Fintype α₁] [Fintype β₁]
    {m n k2 : ℕ}
    {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (hO₁' : IsIndependentOperatorObjectV2 Λ O₁') (hO₂' : IsIndependentOperatorObjectV2 Λ O₂')
    (hSky2' : h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0))
    (hStdS : h4RootSliceStandardAtV1 Cs) (hStd2 : h4RootSliceStandardAtV1 Ct2)
    (hFlS : Cs.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0)
    (hFl2 : Ct2.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt =
      O₂'.coneFrame (c.affHom.base 0))
    (hFlatEq : Ct2.flat (c.affHom.base 0) = Ct1.flat (c.affHom.base 0))
    (hReadEq : ∀ (t1 : β₁) (t2 : Fin k2)
      (ht1X : c.affHom.base 0 ∈ Ct1.X t1) (ht2X : c.affHom.base 0 ∈ Ct2.X t2)
      (hIdx : Ct2.index t2 = Ct1.index t1)
      (Vt' : Set H3ModQ) (Ut : Set F1PhasePt) (pt : (ℂ × ℂ) × ℂ)
      (hLt' : OpModDomLiftsInto O₂' (c.affHom.base 0) (Ct2.index t2) Ut (h1SymbolCone Vt'))
      (hpt' : pt ∈ h1SymbolCone Vt') (hp1 : pt ∈ h1SymbolCone (Ct1.V t1))
      (hp2 : pt ∈ h1SymbolCone (Ct2.V t2)) (w : OpModSec)
      (hw' : opModIsAnalytic 0 (h1SymbolCone Vt') w),
      h1GermAngularReadV1 (Ct2.line t2) (c.affHom.base 0) ht2X pt hp2
          (Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨w, hw'⟩⟩) =
        h1GermAngularReadV1 (Ct1.line t1) (c.affHom.base 0) ht1X pt hp1
          (Quot.mk _ (hIdx ▸
            (⟨Ut, _, hLt', hpt', ⟨w, hw'⟩⟩ :
              H1RootGermRepV1 O₂' (c.affHom.base 0) (Ct2.index t2) pt))))
    (hc : IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs Ct1) :
    IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs Ct2 := by
  let x : MPt := c.affHom.base 0
  have hSky1' := h3c5_sky0 hO₁'
  have hMod1 := (hSky1'.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky1'.choose_spec.1)).2.2
  have hMod2 := (hSky2'.choose_spec.2.2.2 x (mem_of_mem_nhds hSky2'.choose_spec.1)).2.2
  have hCovS : h4c2c_chartsCoverSky O₁' 0 id c.affHom.Vsrc := fun a b z => by
    rcases hMod1.2.2.2.1 a b z with ⟨i, h1, h2, hIn⟩
    exact ⟨i, h1, h2, hIn, hc.2.2.1 (O₁'.modPatch i).1 (O₁'.modPatch i).2
      (p1p1Coord (a,b) (O₁'.modPatch i) z) i hIn⟩
  have hCovT : h4c2c_chartsCoverSky O₂' x id c.affHom.Vtgt := fun a b z => by
    rcases hMod2.2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
    exact ⟨j, h1, h2, hIn, (hc.2.2.2.1 (O₂'.modPatch j).1 (O₂'.modPatch j).2
      (p1p1Coord (a,b) (O₂'.modPatch j) z) j hIn).1⟩
  rcases hGluing O₁' O₂' c.affHom c.spin c.kOp hO₁' hO₂' hc.1 hc.2.2.2.2.1 hc.1.1.continuousAt
      hc.1.2.2.2.2.2.2.2.2.2.2.2.2.2 hSky1' hSky2' hCovS hCovT c.TOp hc.2.2.2.2.2.1
      Cs Ct2 hStdS hStd2 (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.1.1) hFlS hFl2 with
    ⟨cover, _, _, hCovG, _, _⟩
  have hSlitAll := hh3b1.2.2.2.2 Cs Ct1 hO₁' hO₂' hSky2' hc
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    cover, hCovG, fun R2 _ => ?_⟩
  exact h3c5_window_transfer Cs Ct1 Ct2 hFlatEq hReadEq hSlitAll
    (fun i j Ws Wt hPair v hv => ((hc.2.2.2.2.2.2.2.1 i j).1 Ws Wt hPair).2.2.2 0 v hv) R2

/-- Freeze the intermediate old atlas at its original dummy parameter zero.
The operator itself and its physical point x do not change. This makes the
original germ read available at the dummy parameter expected by the closed
angular-ratio card, without positing x in the original chart parent. -/
private def h3c5_const_slice_zero {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun (_ : MPt) => O) (fun _ => x) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun (_ : MPt) => O) (fun _ => x)
      (fun _ i q => r 0 i q) where
  index := N.index
  X a := { _s : MPt | (0 : MPt) ∈ N.X a }
  V := N.V
  open_base _ := isOpen_const
  open_angle := N.open_angle
  standard a _ := N.standard a 0
  line a :=
    let L := N.line a
    { frame :=
        { line := fun p => L.frame.line (0, p.2)
          line_analytic := L.frame.line_analytic.comp
            (analyticOnNhd_const.prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare := fun p => L.frame.relativeSquare (0, p.2)
          relativeSquare_analytic := L.frame.relativeSquare_analytic.comp
            (analyticOnNhd_const.prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare_ne := fun _ hp => L.frame.relativeSquare_ne _ hp
          baseFrame := fun _ => L.frame.baseFrame 0
          baseFrame_analytic := analyticOnNhd_const
          baseFrame_ne := fun _ hs => L.frame.baseFrame_ne 0 hs }
      model := fun _ hs => L.model 0 hs
      model_reads := fun _ hs => L.model_reads 0 hs }
  lift a _ hs := N.lift a 0 hs
  cover _ i q hq := N.cover 0 i q hq
  flat _ := N.flat 0
  flat_iso _ := fun ⟨a, ha⟩ => N.flat_iso 0 ⟨a, ha⟩
  square a b _ hs := N.square a b 0 hs
  angular a b _ hsa hsb := N.angular a b 0 hsa hsb

/-- Exact H3c5. The root read moves over the original endpoints; the
physical comparison, including its spin, is unchanged. -/
theorem S_j_6e_h3c5_nested_tgt_root_swap_v1_v1
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1) :
    T_j_6e_h3c5_nested_tgt_root_swap_v1 := by
  intro Λ κ μ β₀ γm α₁ β₁ _ _ _ _ _ m n k2 O₂ O_mid O₁' O₂' b_mid r2 ρ E φ ψ c rm
    oldT N_mid old_mid Cs Ct1 Ct2 hO₂ hOmid hO₁' hO₂' hRmid _ hSky₂ hSkyMid hSky2'
    hNearMid hKeep hAtlas hAncMid hAnc1 hAnc2 hStdS hStd2 hFlS hFl2 hc
  let x : MPt := c.affHom.base 0
  have hMain : ∀ {rm' : MPt → μ → H3ModQ → Prop}
      (N_m : H1SlitProjectiveCalibrationAtlasV1 (α := γm) (fun _ => O_mid) (fun _ => x) rm')
      (hK : old_mid.keep = rm') (hAt : HEq old_mid.atlas N_m),
      j6eRefRootSliceAnchoredTo b_mid oldT N_m →
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs Ct2 := by
    intro rm' N_m hK hAt
    subst hK; cases hAt; intro hAncM
    rcases hAncM.2 with ⟨Cm, oldM, hAm, hIdxM, hFlM, hSameM⟩
    rcases hAnc1.2 with ⟨C1, old1, hA1, hIdx1, hFl1, hSame1⟩
    rcases hAnc2.2 with ⟨C2, old2, hA2, hIdx2, hFl2', hSame2⟩
    have hFlatEq : Ct2.flat x = Ct1.flat x := by
      rw [hFl2' x, hA2.2.2.2.1 0, ← hAm.2.2.2.1 0, ← hFlM 0, ← hA1.2.2.2.1 0, ← hFl1 x]
    refine h3c5_swap_tgt_root_core hGluing hh3b1 Cs Ct1 Ct2 hO₁' hO₂' hSky2' hStdS hStd2 hFlS hFl2 hFlatEq ?_ hc
    intro s1 s2 hs1X hs2X hIdx Vs' Us ps hLs' hps' hp1 hp2 v hv'
    rcases hO1s : old1 s1 with ⟨n1, a1⟩
    have hIeq : r2 n1 = r2 (Ct1.index s1) := by
      have h1 := hA1.1 n1 a1; have h2 := hIdx1 s1; rw [hO1s] at h2; exact h1.symm.trans h2
    have hModMid := (hSkyMid.choose_spec.2.2.2 x (mem_of_mem_nhds hSkyMid.choose_spec.1)).2.2
    rcases hSame1.2.2.2.2 s1 x hs1X ps hp1 with ⟨hsC1, hpC1, e1, he1R, he1F, _⟩
    have hCastIdx : ∀ {a b : Fin n} (h : a = b) (r : H1RootGermRepV1 O₂' x a ps),
        (h ▸ r).W = r.W ∧ (h ▸ r).rep.val = r.rep.val := by rintro _ _ rfl _; exact ⟨rfl, rfl⟩
    let w2raw : H1RootGermRepV1 O₂' x (Ct2.index s2) ps := ⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩
    let w1 : H1RootGermRepV1 O₂' x (Ct1.index s1) ps := hIdx ▸ w2raw
    rcases he1F w1 with ⟨L_C1, hLC1⟩
    have hw1_val : w1.rep.val = v := (hCastIdx hIdx w2raw).2
    have hw1_W : w1.W = h1SymbolCone Vs' := (hCastIdx hIdx w2raw).1
    have hC1_at : h1GermAngularReadV1 (Ct1.line s1) x hs1X ps hp1 (Quot.mk _ w1) =
        h1GermAngularReadV1 (C1.line (n1, a1)) 0 (hO1s ▸ hsC1) ps (hO1s ▸ hpC1)
          (Quot.mk _ ⟨w1.U, w1.W, hO1s ▸ L_C1, w1.at_point, w1.rep⟩) := by
      have hG : ∀ {p1 p2 : Fin n × γm} (hp : p1 = p2)
          (hx : (0 : MPt) ∈ C1.X p1) (hpV : ps ∈ h1SymbolCone (C1.V p1))
          (L : OpModDomLiftsInto O_mid x (C1.index p1) w1.U w1.W),
          h1GermAngularReadV1 (C1.line p1) 0 hx ps hpV (Quot.mk _ ⟨w1.U, w1.W, L, w1.at_point, w1.rep⟩) =
          h1GermAngularReadV1 (C1.line p2) 0 (hp ▸ hx) ps (hp ▸ hpV)
            (Quot.mk _ ⟨w1.U, w1.W, hp ▸ L, w1.at_point, w1.rep⟩) := by
        rintro _ _ rfl _ _ _; rfl
      rw [he1R, hLC1]; exact hG hO1s hsC1 hpC1 L_C1
    have h0Xa1 : (0 : MPt) ∈ old_mid.atlas.X a1 := ((hA1.2.2.1 n1 a1 0).mp (hO1s ▸ hsC1)).1
    let i_m := r2 n1; let j_m := old_mid.atlas.index a1
    let σ := O_mid.modPatch i_m; let τ := O_mid.modPatch j_m
    let W_src := h1SymbolCone (Vs' ∩ C1.V (n1, a1))
    have hWsrcEq : W_src = h1SymbolCone Vs' ∩ h1SymbolCone (C1.V (n1, a1)) := by
      ext p; simp [W_src, h1SymbolCone, and_assoc, and_left_comm, and_comm]
    have hWsrcO : IsOpen W_src := by rw [hWsrcEq]; exact hLs'.2.2.2.1.inter (h3c5_cone_open (C1.open_angle (n1, a1)))
    have hWsrcC : ∀ p ∈ W_src, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_src :=
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hps_src : ps ∈ W_src := ⟨⟨hps'.1, (hO1s ▸ hpC1).1⟩, hps'.2⟩
    have hWsrc_ov : W_src ⊆ opModDomOv O_mid x i_m j_m := fun p hp => by
      have hC := hA1.2.1 n1 a1 ▸ hp.1.2
      have h1 : ((p.1.1, p.1.2), (1 : ℂ)) ∈ opModDomOv O_mid x i_m j_m := by simpa using hC.1
      simpa using h3c5_scale_ov hOmid hSkyMid i_m j_m _ h1 p.2 hp.2
    let W_tgt : Set ((ℂ × ℂ) × ℂ) := {p ∈ opModDomOv O_mid x j_m i_m | (p1p1Coord τ σ p.1, p.2) ∈ W_src}
    have hWtgtO : IsOpen W_tgt := by
      rw [isOpen_iff_mem_nhds]; intro p hp
      have hCp : ContinuousAt (fun p' : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ p'.1, p'.2)) p := by
        have h1 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.1 σ.1 q.1) p.1 := by
          by_cases he : τ.1 = σ.1; · simpa [p1FactorCoord, he] using continuousAt_fst
          · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.1 he)).comp continuousAt_fst
        have h2 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.2 σ.2 q.2) p.1 := by
          by_cases he : τ.2 = σ.2; · simpa [p1FactorCoord, he] using continuousAt_snd
          · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.2.1 he)).comp continuousAt_snd
        exact ((h1.prodMk h2).comp continuousAt_fst).prodMk continuousAt_snd
      filter_upwards [(h3c5_ov_open hOmid hSkyMid j_m i_m).mem_nhds hp.1, hCp.eventually (hWsrcO.mem_nhds hp.2)] with p' h1 h2
      exact ⟨h1, h2⟩
    have hWtgtC : ∀ p ∈ W_tgt, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_tgt := fun p hp =>
      ⟨((hModMid.1 j_m).2 p hp.1.1).1, fun c hc => ⟨h3c5_scale_ov hOmid hSkyMid j_m i_m p hp.1 c hc, (hWsrcC _ hp.2).2 c hc⟩⟩
    let q_pt : (ℂ × ℂ) × ℂ := (p1p1Coord σ τ ps.1, ps.2)
    have hq_tgt : q_pt ∈ W_tgt := ⟨h3c5_ov_flip hOmid hSkyMid i_m j_m ps (hWsrc_ov hps_src), by dsimp only [q_pt, σ, τ]; simpa [h3c5_cinv] using hps_src⟩
    have hq_mid : q_pt ∈ h1SymbolCone (old_mid.atlas.V a1) := by
      have hC := hA1.2.1 n1 a1 ▸ (hO1s ▸ hpC1).1
      exact ⟨by simpa [q_pt, h1ProjectiveAngleV1] using hC.2, hps'.2⟩
    have hPair : OpModOvPair O_mid x i_m j_m W_tgt W_src :=
      ⟨hWtgtO, hWtgtC, fun p hp => hp.1, hWsrcO, hWsrcC, hWsrc_ov,
       fun p hp => ⟨h3c5_ov_flip hOmid hSkyMid i_m j_m p (hWsrc_ov hp), by dsimp only [σ, τ]; simpa [h3c5_cinv] using hp⟩⟩
    have hPairFlip : OpModOvPair O_mid x j_m i_m W_src W_tgt :=
      ⟨hWsrcO, hWsrcC, hWsrc_ov, hWtgtO, hWtgtC, fun p hp => hp.1, fun p hp => hp.2⟩
    have hv_src : opModIsAnalytic 0 W_src v := by
      have hSub : opModToH3Set W_src ⊆ opModToH3Set (h1SymbolCone Vs') := fun qt hqt => ⟨hqt.1.1, hqt.2⟩
      have hOpenH3 : IsOpen (opModToH3Set W_src) := hWsrcO.preimage
        (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst) ((continuous_apply 1).comp continuous_fst)) continuous_snd)
      exact ⟨fun d hd pt' hpt' => hv'.1 d hd pt' ⟨hpt'.1.1, hpt'.2⟩, hOpenH3,
        fun qt hqt s hs => ⟨hqt.1, mul_ne_zero hs hqt.2⟩, fun qt hqt => hqt.2,
        fun r => ⟨(hv'.2.2.2.2.1 r).1.mono hSub, fun qt hqt s hs => (hv'.2.2.2.2.1 r).2 qt (hSub hqt) s hs⟩,
        fun K hK hKsub => hv'.2.2.2.2.2 K hK (hKsub.trans hSub)⟩
    rcases hModMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i_m j_m with ⟨inv, hInvAll⟩
    rcases hInvAll W_tgt W_src hPair hPairFlip with ⟨_, _, _, hInvAn, _, hInvEq⟩
    let v_mid : OpModSec := inv v
    have hv_mid : opModIsAnalytic 0 W_tgt v_mid := hInvAn 0 v hv_src
    have hv_back : opModIsAnalytic 0 W_src (O_mid.tauMod x i_m j_m v_mid) :=
      (hModMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i_m j_m W_tgt W_src hPair).2.2.2 0 v_mid hv_mid
    have hEqMid : opModEqOn W_src (O_mid.tauMod x i_m j_m v_mid) v := hInvEq 0 v hv_src
    have hLmid : OpModDomLiftsInto O_mid x j_m (O_mid.UOp j_m) W_tgt :=
      ⟨(hOmid.1.1 j_m).1, (hOmid.1.1 j_m).2, Subset.rfl, hWtgtO, hWtgtC,
       fun p hp => hp.1.1, fun p hp => ⟨((hModMid.2.1 j_m p.1 p.2).mp hp.1.1).2, hModMid.2.2.1 j_m p hp.1.1⟩⟩
    let w_mid : H1RootGermRepV1 O_mid x j_m q_pt := ⟨O_mid.UOp j_m, W_tgt, hLmid, hq_tgt, ⟨v_mid, hv_mid⟩⟩
    have hCi_m : C1.index (n1, a1) = i_m := hA1.1 n1 a1
    have hLsrc : OpModDomLiftsInto O_mid x (C1.index (n1, a1)) (O_mid.UOp (C1.index (n1, a1))) W_src :=
      ⟨(hOmid.1.1 _).1, (hOmid.1.1 _).2, Subset.rfl, hWsrcO, hWsrcC,
       fun p hp => hCi_m.symm ▸ (hWsrc_ov hp).1,
       fun p hp => ⟨((hModMid.2.1 _ p.1 p.2).mp (hCi_m.symm ▸ (hWsrc_ov hp).1)).2,
         hModMid.2.2.1 _ p (hCi_m.symm ▸ (hWsrc_ov hp).1)⟩⟩
    let w_back : H1RootGermRepV1 O_mid x (C1.index (n1, a1)) ps :=
      ⟨O_mid.UOp (C1.index (n1, a1)), W_src, hLsrc, hps_src, ⟨O_mid.tauMod x i_m j_m v_mid, hv_back⟩⟩
    have hQuotEq : (Quot.mk (H1RootGermRelV1 (O := O_mid) (x := x) (i := C1.index (n1, a1)) (p := ps))
        ⟨w1.U, w1.W, hO1s ▸ L_C1, w1.at_point, w1.rep⟩) =
        Quot.mk _ w_back := by
      have hLs0 : OpModDomLiftsInto O_mid x (C1.index (n1, a1)) w1.U W_src :=
        ⟨(hO1s ▸ L_C1).1, (hO1s ▸ L_C1).2.1, (hO1s ▸ L_C1).2.2.1, hWsrcO, hWsrcC,
         fun p hp => (hO1s ▸ L_C1).2.2.2.2.2.1 (hw1_W ▸ ⟨hp.1.1, hp.2⟩),
         fun p hp => (hO1s ▸ L_C1).2.2.2.2.2.2 p (hw1_W ▸ ⟨hp.1.1, hp.2⟩)⟩
      exact Quot.sound ⟨w1.U, W_src, hLs0, hps_src, Subset.rfl, (hO1s ▸ L_C1).2.2.1,
        fun p hp => hw1_W ▸ ⟨hp.1.1, hp.2⟩, Subset.rfl, ⟨v, hv_src⟩, ⟨v, hv_src⟩,
        fun d pt' hpt' => by rw [hw1_val], fun d pt' hpt' => hEqMid d pt' hpt', rfl⟩
    have hStep1 : h1GermAngularReadV1 (Ct1.line s1) x hs1X ps hp1 (Quot.mk _ w1) =
        O_mid.rootTrans i_m j_m x σ.1 σ.2 ps.1 *
          h1GermAngularReadV1 (old_mid.atlas.line a1) 0 h0Xa1 q_pt hq_mid (Quot.mk _ w_mid) := by
      rw [hC1_at, hQuotEq]
      exact hA1.2.2.2.2.2.2 n1 a1 0 (hO1s ▸ hsC1) ps q_pt (hO1s ▸ hpC1) hq_mid h0Xa1 rfl w_mid w_back rfl
    have hIdxEq : r2 (Ct2.index s2) = i_m := (congrArg r2 hIdx).trans hIeq.symm
    have hTauNear : opModEqOn W_src (O_mid.tauMod x i_m j_m v_mid) (O₂.tauMod x (b_mid i_m) (b_mid j_m) v_mid) :=
      hNearMid.self_of_nhds.2.2.2.2.1 i_m j_m W_tgt W_src 0 v_mid hPair hv_mid
    let Nc := h3c5_const_slice_zero old_mid.atlas
    have hSameMc : h4SameOriginalRootSliceV1 Cm Nc oldM :=
      ⟨hSameM.1, fun a _ => hSameM.2.1 a 0, fun a _ q => hSameM.2.2.1 a 0 q,
        fun a _ => hSameM.2.2.2.1 a 0, fun a _ hs => hSameM.2.2.2.2 a 0 hs⟩
    have hXc : x ∈ Nc.X a1 := h0Xa1
    have hStep2 := hCoverAnc.2.2.2.2.2.2.2 hO₂ hSky₂ oldT
      (N1 := Nc) hAm hSameMc hIdxM hA2 hSame2 hIdx2
      hXc hs2X hq_mid hp2
      ⟨by
        change p1p1Coord (O₂.modPatch (b_mid (r2 (Ct2.index s2))))
          (O₂.modPatch (b_mid j_m)) ps.1 = p1p1Coord σ τ ps.1
        rw [hIdxEq, ← (hRmid.1 i_m).1, ← (hRmid.1 j_m).1],
        rfl⟩
      w_mid ⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩
      ⟨W_src, hWsrcO, hWsrcC, hps_src, fun p hp => ⟨hp.1.1, hp.2⟩,
        fun p hp => by dsimp [Function.comp]; rw [hIdxEq]; exact h3c5_dom_sub hO₂ hRmid hNearMid i_m j_m p (hWsrc_ov hp),
        fun p hp => by
          change (p1p1Coord (O₂.modPatch (b_mid (r2 (Ct2.index s2))))
            (O₂.modPatch (b_mid j_m)) p.1, p.2) ∈ W_tgt
          rw [hIdxEq, ← (hRmid.1 i_m).1, ← (hRmid.1 j_m).1]
          exact hPair.2.2.2.2.2.2 p hp,
        fun d pt' hpt' => by dsimp [Function.comp]; rw [hIdxEq]; exact (hEqMid d pt' hpt').symm.trans (hTauNear d pt' hpt')⟩
    change h1GermAngularReadV1 (Ct2.line s2) x hs2X ps hp2 (Quot.mk _ w2raw) =
      h1GermAngularReadV1 (Ct1.line s1) x hs1X ps hp1 (Quot.mk _ w1)
    change h1GermAngularReadV1 (Ct2.line s2) x hs2X ps hp2 (Quot.mk _ w2raw) =
      O₂.rootTrans (b_mid (r2 (Ct2.index s2))) (b_mid j_m) x
        (O₂.modPatch (b_mid (r2 (Ct2.index s2)))).1
        (O₂.modPatch (b_mid (r2 (Ct2.index s2)))).2 ps.1 *
      h1GermAngularReadV1 (old_mid.atlas.line a1) 0 h0Xa1 q_pt hq_mid (Quot.mk _ w_mid) at hStep2
    rw [hStep1, hStep2]
    congr 1
    dsimp only [Function.comp, σ, τ]
    rw [hIdxEq, ← (hRmid.1 i_m).1, hRmid.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact hMain N_mid hKeep hAtlas hAncMid

end ProjectiveTwistorEinsteinGerms.Cards

end
