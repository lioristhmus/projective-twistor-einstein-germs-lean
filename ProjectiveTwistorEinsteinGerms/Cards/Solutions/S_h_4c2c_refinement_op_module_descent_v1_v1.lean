module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_op_module_descent_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-! ### 1. Projection, Atlas, Phase-Space, Conic, and Rooted-Germ Helpers -/

private lemma h4hb_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h4hb_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h4hb_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h4hb_cal hO).1.1

private lemma h4hb_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY := (h4hb_cal hO).1.2.1.1

private lemma h4hb_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hM, _⟩ := h4hb_mod hO; hM 0 (mem_of_mem_nhds hWn)

private lemma h4hb_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h4hb_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h4hb_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4hb_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4hb_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4hb_mapsTo_congr {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p p' : ι × P9Pt} {q q' : κ × P9Pt}
    (hp : AtlasSame O1 phi1 p p') (hq : AtlasSame O2 phi2 q q')
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hp) hpp0, hp0V, h4hb_same_trans hAt2 hfp0q hq⟩

private lemma h4hb_mapsTo_eval {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; h4hb_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h4hb_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4hb_open_atlasIn {ι κ : Type}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
      ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
      (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
        (h4hb_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with
        ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2,
      (h4hb_same_trans hAt' (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))
        (h4hb_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEv'.self_of_nhds))
          (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z :=
        ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k') (g := phi' k' k)
          hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv', hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)]
        with w hw' hwO
      exact (h4hb_same_trans hAt' (h4hb_in_same_coord hw') (h4hb_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (h4hb_same_trans hAt' (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))
        (h4hb_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy =>
      let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy
      (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩


private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4hb_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4hb_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private lemma h4hb_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h4hb_cone_open {V : Set H3ModQ} (hVo : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hVo.preimage h4hb_pairC).inter (isOpen_ne.preimage continuous_snd)

private lemma h4hb_modAn_mono {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {V : Set H3ModQ} {v : OpModSec}
    (hVo : IsOpen (h1SymbolCone V)) (hSub : h1SymbolCone V ⊆ W) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d (h1SymbolCone V) v := by
  have hSubH : opModToH3Set (h1SymbolCone V) ⊆ opModToH3Set W := fun qt hqt => hSub hqt
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun r hr pt hpt => hv.1 r hr pt (hSub hpt),
    hVo.preimage hCont,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH)⟩

private lemma h4hb_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1,
   fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp [p1p1Coord, p1FactorCoord, he, hw])
       fun ⟨hn, _, hw⟩ => by simp [p1p1Coord, p1FactorCoord, hn, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp [p1p1Coord, p1FactorCoord, he, hw])
       fun ⟨hn, _, hw⟩ => by simp [p1p1Coord, p1FactorCoord, hn, hw])⟩

private lemma h4hb_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩

private lemma h4hb_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h4hb_p2c_contOn : ContinuousOn f1PhaseToContact f1ConicSector := by
  refine continuousOn_pi.mpr fun i => ?_
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h4hb_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2); exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4hb_symp_p2c {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt}
    (hc : c (f1PhaseToContact q) ≠ 0) (hq : q.2 0 ≠ 0) :
    f1PhaseToContact (f1ContactSymplect Φ c q) = Φ (f1PhaseToContact q) := by
  simpa [f1ContactSymplect] using h4hb_recovers (Φ (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hc) hq)

private lemma h4hb_symp_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) {q : F1PhasePt} {c0 : ℂ} (hc0 : c0 ≠ 0) :
    f1ContactSymplect Φ c (q.1, c0 • q.2) =
      ((f1ContactSymplect Φ c q).1, c0 • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4hb_p2c_smul hc0, Pi.smul_apply, smul_eq_mul]
  rw [← h4hb_c2p_smul]; congr 1; ring

private lemma h4hb_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hP2C : ContinuousOn f1PhaseToContact (O.OOp i j) :=
    h4hb_p2c_contOn.mono fun q hq => (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hPhi : ContinuousOn (fun q => O.phiY i j (f1PhaseToContact q)) (O.OOp i j) :=
    (hAt.2.2.2.1 i j).continuousOn.comp hP2C (h4hb_oop hO i j).1
  have hc : ContinuousOn (fun q => (O.cY i j (f1PhaseToContact q))⁻¹) (O.OOp i j) :=
    ((hLb.1 i j).continuousOn.comp hP2C (h4hb_oop hO i j).1).inv₀
      fun q hq => h4hb_c_ne hAt hLb ((h4hb_oop hO i j).1 hq)
  have hp0 : ContinuousOn (fun q : F1PhasePt => q.2 0) (O.OOp i j) :=
    ((continuous_apply 0).comp continuous_snd).continuousOn
  exact h4hb_c2p_cont.comp_continuousOn (hPhi.prodMk (hc.mul hp0))

private lemma h4hb_iter_congr {V : Set F1PhasePt} (hVo : IsOpen V) (v : F1PhasePt)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g V) :
    Set.EqOn ((fun h q => fderiv ℂ h q v)^[n] f) ((fun h q => fderiv ℂ h q v)^[n] g) V := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    refine ih (fun u hu => ?_) hq
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
      (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hVo.mem_nhds hu) hfg))

private lemma h4hb_zProd_congr {V : Set F1PhasePt} (hVo : IsOpen V) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn V P1 P2) (hQ : f1ZEqOn V Q1 Q2) :
    f1ZEqOn V (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [f1MultiSum]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hP' : Set.EqOn (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) V := fun z hz => hP (m - r) z hz
    have hQ' : Set.EqOn (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) V := fun z hz => hQ (n - s) z hz
    have hIP : f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop m P1) r) q =
        f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop m P2) r) q :=
      h4hb_iter_congr hVo _ _ (h4hb_iter_congr hVo _ _ (h4hb_iter_congr hVo _ _ hP')) hq
    have hIY : f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop n Q1) s) q =
        f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop n Q2) s) q :=
      h4hb_iter_congr hVo _ _ (h4hb_iter_congr hVo _ _ (h4hb_iter_congr hVo _ _ hQ')) hq
    rw [hIP, hIY]
  · rfl

private lemma h4hb_zProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma h4hb_zAdj0_principal (P : F1ZSym) (q : F1PhasePt) :
    f1Principal 0 (f1ZAdjoint 0 P) q = P 0 q.1 (-q.2) := by
  simp [f1Principal, f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]

private lemma h4hb_zCoordY_analytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (r : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY r) := by
  refine ⟨fun d hd q _ => by simp [f1ZCoordY, f1OfDrop, not_le.mpr hd], hUo, hUc, fun k => ?_, fun K hKc _ => ?_⟩
  · cases k with
    | zero =>
      refine ⟨fun q _ => (((ContinuousLinearMap.proj (R := ℂ) r).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q).congr
        (Eventually.of_forall fun z => by simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]),
        fun q _ c _ => by simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]⟩
    | succ k =>
      have h0 : ∀ z : F1PhasePt, f1Piece (f1ToDrop 0 (f1ZCoordY r)) (k + 1) z = 0 := fun z => by
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      refine ⟨fun q _ => analyticAt_const.congr (Eventually.of_forall fun z => (h0 z).symm),
        fun q _ c _ => by rw [h0, h0, mul_zero]⟩
  · rcases hKc.exists_bound_of_continuousOn (((continuous_apply r).comp continuous_fst).continuousOn) with ⟨M, hM⟩
    refine ⟨max M 0, 1, le_max_right _ _, by norm_num, fun k q hq => ?_⟩
    cases k with
    | zero =>
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, le_refl, ite_true,
        sub_self, Int.toNat_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact (hM q hq).trans (le_max_left _ _)
    | succ k =>
      have hz : f1ToDrop 0 (f1ZCoordY r) (k + 1) q.1 q.2 = 0 := by
        simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hz, norm_zero]; positivity

private lemma h4hb_zCoordP_analytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (r : Fin 3) :
    f1ZIsAnalytic 1 U (f1ZCoordP r) := by
  refine ⟨fun d hd q _ => by simp [f1ZCoordP, f1OfDrop, not_le.mpr hd], hUo, hUc, fun k => ?_, fun K hKc _ => ?_⟩
  · cases k with
    | zero =>
      refine ⟨fun q _ => (((ContinuousLinearMap.proj (R := ℂ) r).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q).congr
        (Eventually.of_forall fun z => by simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]),
        fun q _ c _ => by simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]⟩
    | succ k =>
      have h0 : ∀ z : F1PhasePt, f1Piece (f1ToDrop 1 (f1ZCoordP r)) (k + 1) z = 0 := fun z => by
        have hle : (1 : ℤ) - ↑(k + 1) ≤ 1 := by omega
        have hne : (1 - ((1 : ℤ) - ↑(k + 1))).toNat ≠ 0 := by omega
        simp only [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
      refine ⟨fun q _ => analyticAt_const.congr (Eventually.of_forall fun z => (h0 z).symm),
        fun q _ c _ => by rw [h0, h0, mul_zero]⟩
  · rcases hKc.exists_bound_of_continuousOn (((continuous_apply r).comp continuous_snd).continuousOn) with ⟨M, hM⟩
    refine ⟨max M 0, 1, le_max_right _ _, by norm_num, fun k q hq => ?_⟩
    cases k with
    | zero =>
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero, le_refl, ite_true,
        sub_self, Int.toNat_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact (hM q hq).trans (le_max_left _ _)
    | succ k =>
      have hle : (1 : ℤ) - ↑(k + 1) ≤ 1 := by omega
      have hne : (1 - ((1 : ℤ) - ↑(k + 1))).toNat ≠ 0 := by omega
      have hz : f1ToDrop 1 (f1ZCoordP r) (k + 1) q.1 q.2 = 0 := by
        simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
      rw [hz, norm_zero]; positivity

private lemma h4hb_c2p_p2c {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  rcases q with ⟨y, p⟩
  ext i <;> fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq0]

private lemma h4hb_symp_inv {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {q : F1PhasePt} (hq : q ∈ O.OOp i j) :
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = q := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hyO : f1PhaseToContact q ∈ O.OY i j := (h4hb_oop hO i j).1 hq
  have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hc1 : O.cY i j (f1PhaseToContact q) ≠ 0 := h4hb_c_ne hAt hLb hyO
  have hp2c : f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = O.phiY i j (f1PhaseToContact q) :=
    h4hb_symp_p2c hc1 hq0
  have hCyc := hLb.2.2 i j i (f1PhaseToContact q) hyO (hAt.2.2.2.2.1 i j hyO)
  rw [hLb.2.1 i _ ((hAt.2.1 i j).2 hyO)] at hCyc
  have hc2 : O.cY j i (O.phiY i j (f1PhaseToContact q)) * O.cY i j (f1PhaseToContact q) = 1 := hCyc
  have hInv : (O.cY j i (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by
    rw [← mul_assoc, ← mul_inv, hc2, inv_one, one_mul]
  have hp0 : (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2 0 = (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
  show f1ContactToPhase (O.phiY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))
      ((O.cY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))⁻¹ *
        (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2 0) = q
  rw [hp2c, hp0, hAt.2.2.2.2.2.1 i j _ hyO, hInv]
  exact h4hb_c2p_p2c hq0


private lemma h4hb_phaseComm_coarse {Lam : ℂ} {ι κ α₁ β₁ : Type} [Fintype α₁] [Fintype β₁]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (i1 i2 : ι) (j1 j2 : κ) (q : F1PhasePt) (hq : q ∈ opCompDov O1 O2 c.affHom i1 i2 j1 j2) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 c.affHom i1 j1 q) =
      opCompPhaseMap O1 c.affHom i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  set DovC := opCompDov O1 O2 c.affHom i1 i2 j1 j2
  have h2c := hc.2.2.2.2.2.1 i1 i2 j1 j2
  have hDovoC : IsOpen DovC := h2c.1.2.1
  have hDovcC : f1IsConic DovC := h2c.1.2.2.1
  have hPr : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (O1.UOp i2) P →
      f1Principal m P (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 c.affHom i1 j1 q)) =
      f1Principal m P (opCompPhaseMap O1 c.affHom i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) := by
    intro m P hP
    have hEq := h2c.2.2.2.2 (O1.UOp i2) DovC (hO1.1.1 i2).1 (hO1.1.1 i2).2 Subset.rfl hDovoC hDovcC Subset.rfl
      (fun z hz => hz.2.2.2.2.2.2) m P hP m q hq
    have hL1 := hO1.2.1 i1 i2 (O1.UOp i2) (O1.OOp i1 i2) (hO1.1.1 i2).1 (hO1.1.1 i2).2 Subset.rfl
      (hO1.1.2.1 i1 i2).1 (hO1.1.2.1 i1 i2).2.1 Subset.rfl
      (fun z hz => (hO1.1.2.1 i2 i1).2.2 ((h4hb_oop hO1 i1 i2).2 hz))
    have hL2 := hc.2.2.2.2.1 i1 j1 (O1.OOp i1 i2) DovC (hO1.1.2.1 i1 i2).1 (hO1.1.2.1 i1 i2).2.1
      ((hO1.1.2.1 i1 i2)).2.2 hDovoC hDovcC
      (fun z hz => ⟨(hO2.1.2.1 j1 j2).2.2 hz.1, hz.2.1, hz.2.2.2.1, (hO1.1.2.1 i1 i2).2.2 hz.2.2.2.2.2.1⟩)
      (fun z hz => hz.2.2.2.2.2.1)
    have hLHS : f1Principal m (c.kOp i1 j1 (O1.phiOp i1 i2 P)) q =
        f1Principal m P (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 c.affHom i1 j1 q)) := by
      rw [(hL2.2.2.2.2.1 m (O1.phiOp i1 i2 P) (hL1.2.2.2.2.1 m P hP).1).2 q hq]
      dsimp only
      rw [(hL1.2.2.2.2.1 m P hP).2 _ hq.2.2.2.2.2.1]
    let W2 : Set F1PhasePt := {z ∈ O2.OOp j2 j1 | f1ContactSymplect (O2.phiY j2 j1) (O2.cY j2 j1) z ∈ DovC}
    have hW2o : IsOpen W2 := (h4hb_symp_contOn hO2 j2 j1).isOpen_inter_preimage (hO2.1.2.1 j2 j1).1 hDovoC
    have hW2c : f1IsConic W2 := fun z ⟨hzO, hzD⟩ c0 hc0 =>
      ⟨(hO2.1.2.1 j2 j1).2.1 z hzO c0 hc0, by rw [h4hb_symp_smul _ _ hc0]; exact hDovcC _ hzD c0 hc0⟩
    have hW2sub : W2 ⊆ opCompDtgt O1 O2 c.affHom i2 j2 := fun z ⟨hzO, hzD⟩ => by
      have hinv := h4hb_symp_inv hO2 hzO
      have hsy := h4hb_symp_p2c (Φ := O2.phiY j1 j2) (h4hb_c_ne (h4hb_at hO2) (h4hb_lb hO2) ((h4hb_oop hO2 j1 j2).1 hzD.1))
        ((h4hb_uop hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hzD.1))
      exact ⟨(hO2.1.2.1 j2 j1).2.2 hzO, by rw [← hinv, hsy]; exact hzD.2.2.1,
        by rw [← hinv, hsy]; exact hzD.2.2.2.2.1, by rw [← hinv]; exact hzD.2.2.2.2.2.2⟩
    have hR1 := hc.2.2.2.2.1 i2 j2 (O1.UOp i2) W2 (hO1.1.1 i2).1 (hO1.1.1 i2).2 Subset.rfl hW2o hW2c hW2sub
      (fun z hz => (hW2sub hz).2.2.2)
    have hR2 := hO2.2.1 j1 j2 W2 DovC hW2o hW2c (fun z hz => (hO2.1.2.1 j2 j1).2.2 hz.1) hDovoC hDovcC
      (fun z hz => hz.1) (fun z hz => ⟨(h4hb_oop hO2 j1 j2).2 hz.1, by rw [h4hb_symp_inv hO2 hz.1]; exact hz⟩)
    have hRHS : f1Principal m (f1ZProd m 0 (f1ZProd 0 m (c.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c.kOp i2 j2 P)))
          (f1ZAdjoint 0 (c.TOp i1 i2 j1 j2))) q =
        f1Principal m P (opCompPhaseMap O1 c.affHom i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) := by
      have h1 : f1Principal (m + 0) (f1ZProd m 0 (f1ZProd 0 m (c.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c.kOp i2 j2 P)))
            (f1ZAdjoint 0 (c.TOp i1 i2 j1 j2))) q =
          f1Principal m (f1ZProd 0 m (c.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c.kOp i2 j2 P))) q *
            f1Principal 0 (f1ZAdjoint 0 (c.TOp i1 i2 j1 j2)) q := h4hb_zProd_principal m 0 _ _ q
      have h2 : f1Principal (0 + m) (f1ZProd 0 m (c.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c.kOp i2 j2 P))) q =
          f1Principal 0 (c.TOp i1 i2 j1 j2) q * f1Principal m (O2.phiOp j1 j2 (c.kOp i2 j2 P)) q :=
        h4hb_zProd_principal 0 m _ _ q
      simp only [add_zero, zero_add] at h1 h2
      have hT1 : f1Principal 0 (c.TOp i1 i2 j1 j2) q = 1 := h2c.2.1.2 q hq
      have hT2 : f1Principal 0 (f1ZAdjoint 0 (c.TOp i1 i2 j1 j2)) q = 1 := by
        rw [h4hb_zAdj0_principal]; exact h2c.2.1.2 (q.1, -q.2) (by simpa using hDovcC q hq (-1) (by norm_num))
      rw [h1, h2, hT1, hT2, one_mul, mul_one,
        (hR2.2.2.2.2.1 m (c.kOp i2 j2 P) (hR1.2.2.2.2.1 m P hP).1).2 q hq]
      dsimp only
      rw [(hR1.2.2.2.2.1 m P hP).2 _ ⟨(h4hb_oop hO2 j1 j2).2 hq.1, by rw [h4hb_symp_inv hO2 hq.1]; exact hq⟩]
    rw [← hLHS, ← hRHS]; exact hEq
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using
      hPr 0 (f1ZCoordY r) (h4hb_zCoordY_analytic (hO1.1.1 i2).1 (hO1.1.1 i2).2 r)
  · simpa [f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] using
      hPr 1 (f1ZCoordP r) (h4hb_zCoordP_analytic (hO1.1.1 i2).1 (hO1.1.1 i2).2 r)

private lemma h4hb_restrict_C2 {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
    [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (hG'proj : ∀ b w, w ∈ h'.Vtgt b → AtlasSame O1.OY O1.phiY (c.affHom.fInv (ref2 b, w)) (ref1 (h'.fInv (b, w)).1, (h'.fInv (b, w)).2))
    (hU'eq : ∀ a b, h'.unit a b = c.affHom.unit (ref1 a) (ref2 b))
    (hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' c.spin)
    (hDtgtSub : ∀ a b q, q ∈ opCompDtgt O1' O2' h' a b →
      q ∈ opCompDtgt O1 O2 c.affHom (ref1 a) (ref2 b) ∧
      opCompPhaseMap O1' h' a b q = opCompPhaseMap O1 c.affHom (ref1 a) (ref2 b) q)
    (hDovSub : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O2' h' a1 a2 b1 b2 →
      q ∈ opCompDov O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) ∧
      f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q =
        f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q)
    (hC1' : ∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O2' h' a b) (fun P => c.kOp (ref1 a) (ref2 b) P) (opCompPhaseMap O1' h' a b)) :
    let c' : OpPhysicalComparison α β :=
      { affHom := h', spin := c.spin,
        kOp := fun a b => c.kOp (ref1 a) (ref2 b),
        TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
        FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
    ∀ a1 a2 b1 b2, let Dov := opCompDov O1' O2' h' a1 a2 b1 b2
      f1ZIsAnalytic 0 Dov (c'.TOp a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (c'.TOp a1 a2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2)) (c'.TOp a1 a2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2))) f1ZOne ∧
      ∀ (Vs Vt : Set F1PhasePt), IsOpen Vs → f1IsConic Vs → Vs ⊆ O1'.UOp a2 →
        IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1' h' a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P →
          f1ZEqOn Vt (c'.kOp a1 b1 (O1'.phiOp a1 a2 P))
            (f1ZProd m 0 (f1ZProd 0 m (c'.TOp a1 a2 b1 b2) (O2'.phiOp b1 b2 (c'.kOp a2 b2 P)))
              (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2))) := by
  intro c'
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2; have hAt1' := h4hb_at hO1'; have hAt2' := h4hb_at hO2'
  have hRefSame1 : ∀ p q : α × P9Pt, AtlasSame O1'.OY O1'.phiY p q →
      AtlasSame O1.OY O1.phiY (ref1 p.1, p.2) (ref1 q.1, q.2) :=
    fun p q hs => ⟨(hRef1.2.1 p.1 q.1).1 hs.1, by rw [← (hRef1.2.2.2.2.2.2.1 p.1 q.1 p.2 hs.1).1]; exact hs.2⟩
  intro a1 a2 b1 b2 Dov
  have h2 := hc.2.2.2.2.2.1 (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)
  have hSub : Dov ⊆ opCompDov O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) :=
    fun q hq => (hDovSub a1 a2 b1 b2 q hq).1
  have hDovo : IsOpen Dov := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have hqC := hSub hq
    have hqO : q ∈ O2'.OOp b1 b2 := hq.1
    have hqSec : q ∈ f1ConicSector := (h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 hqO)
    have hC1 : ContinuousAt f1PhaseToContact q :=
      h4hb_p2c_contOn.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hqSec)
    have hyO2' : f1PhaseToContact q ∈ O2'.OY b1 b2 := (h4hb_oop hO2' b1 b2).1 hqO
    have hCphi2 : ContinuousAt (fun z => O2'.phiY b1 b2 (f1PhaseToContact z)) q :=
      ((hAt2'.2.2.2.1 b1 b2).continuousOn.continuousAt ((hAt2'.2.1 b1 b2).1.mem_nhds hyO2')).comp hC1
    have hAg1 := h4hb_open_atlasIn hAt1' (fun j => (hArr'.2.2.2.2.2.1.1 j).1) hArr'.2.2.2.2.2.2.2.1 b1 a1
    have hAg2 := h4hb_open_atlasIn hAt1' (fun j => (hArr'.2.2.2.2.2.1.1 j).1) hArr'.2.2.2.2.2.2.2.1 b2 a2
    have hCg1 : ContinuousAt (fun z => atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1) q :=
      (hAg1.2.continuousAt (hAg1.1.mem_nhds ⟨hq.2.1, hq.2.2.2.1⟩)).comp hC1
    have hCg2 : ContinuousAt (fun z => atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2) q :=
      ContinuousAt.comp (g := fun y => atlasCoord O1'.phiY (h'.fInv (b2, y)) a2)
        (f := fun z => O2'.phiY b1 b2 (f1PhaseToContact z))
        (hAg2.2.continuousAt (hAg2.1.mem_nhds ⟨hq.2.2.1, hq.2.2.2.2.1⟩)) hCphi2
    have hu1_ne : h'.unit a1 b1 (atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1) ≠ 0 := by
      have h1 : (opCompPhaseMap O1' h' a1 b1 q).2 0 ≠ 0 :=
        (h4hb_uop hO1' a1).1 ((hO1'.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1)
      exact left_ne_zero_of_mul (by simpa [opCompPhaseMap, f1ContactToPhase] using h1)
    have hBase1 : f1ContactToPhase (atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1) (q.2 0) ∈ O1'.OOp a1 a2 := by
      have h1 := (hO1'.1.2.1 a1 a2).2.1 _ hq.2.2.2.2.2.1 (h'.unit a1 b1 _)⁻¹ (inv_ne_zero hu1_ne)
      simpa [opCompPhaseMap, ← h4hb_c2p_smul, inv_mul_cancel_left₀ hu1_ne] using h1
    have hq2_p2c : f1PhaseToContact (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q) =
        O2'.phiY b1 b2 (f1PhaseToContact q) :=
      h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') hyO2') hqSec
    have hu2_ne : h'.unit a2 b2 (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2) *
        (O2'.cY b1 b2 (f1PhaseToContact q))⁻¹ ≠ 0 := by
      have h1 : (opCompPhaseMap O1' h' a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q)).2 0 ≠ 0 :=
        (h4hb_uop hO1' a2).1 hq.2.2.2.2.2.2
      have h2 : (opCompPhaseMap O1' h' a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q)).2 0 =
          (h'.unit a2 b2 (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2) *
            (O2'.cY b1 b2 (f1PhaseToContact q))⁻¹) * q.2 0 := by
        rw [opCompPhaseMap, hq2_p2c]
        have hp : (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q).2 0 =
            (O2'.cY b1 b2 (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
        change h'.unit a2 b2 _ * (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q).2 0 = _
        rw [hp, mul_assoc]
      exact left_ne_zero_of_mul (h2 ▸ h1)
    have hBase2 : f1ContactToPhase (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2) (q.2 0) ∈ O1'.UOp a2 := by
      have h1 := (hO1'.1.1 a2).2 _ hq.2.2.2.2.2.2 _ (inv_ne_zero hu2_ne)
      have h2 : opCompPhaseMap O1' h' a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q) =
          f1ContactToPhase (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2)
            ((h'.unit a2 b2 (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2) *
              (O2'.cY b1 b2 (f1PhaseToContact q))⁻¹) * q.2 0) := by
        rw [opCompPhaseMap, hq2_p2c]
        have hp : (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q).2 0 =
            (O2'.cY b1 b2 (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
        rw [hp, mul_assoc]
      rw [h2, ← h4hb_c2p_smul, inv_mul_cancel_left₀ hu2_ne] at h1; exact h1
    have hC_p0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q := (continuous_apply 0).continuousAt.comp continuous_snd.continuousAt
    filter_upwards [h2.1.2.1.mem_nhds hqC, (hO2'.1.2.1 b1 b2).1.mem_nhds hqO,
      hC1.preimage_mem_nhds (hAg1.1.mem_nhds ⟨hq.2.1, hq.2.2.2.1⟩),
      hCphi2.preimage_mem_nhds (hAg2.1.mem_nhds ⟨hq.2.2.1, hq.2.2.2.2.1⟩),
      (h4hb_c2p_cont.continuousAt.comp (hCg1.prodMk hC_p0)).preimage_mem_nhds ((hO1'.1.2.1 a1 a2).1.mem_nhds hBase1),
      (h4hb_c2p_cont.continuousAt.comp (hCg2.prodMk hC_p0)).preimage_mem_nhds ((hO1'.1.1 a2).1.mem_nhds hBase2)]
      with z hzC hzO hz1 hz2 hzOp1 hzOp2
    have hS1z := h4hb_same_trans hAt1 (hG'proj b1 _ hz1.1) (hRefSame1 _ _ (h4hb_in_same_coord hz1.2))
    have hS2z := h4hb_same_trans hAt1 (hG'proj b2 _ hz2.1) (hRefSame1 _ _ (h4hb_in_same_coord hz2.2))
    have hzu1 : h'.unit a1 b1 (atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1) ≠ 0 := by
      have h1 : c.affHom.unit (ref1 a1) (ref2 b1)
          (atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact z)) (ref1 a1)) * z.2 0 ≠ 0 :=
        (h4hb_uop hO1 (ref1 a1)).1 ((hO1.1.2.1 (ref1 a1) (ref1 a2)).2.2 hzC.2.2.2.2.2.1)
      have hCoord : atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact z)) (ref1 a1) =
          atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1 := hS1z.2
      rw [hCoord, ← hU'eq a1 b1] at h1
      exact left_ne_zero_of_mul h1
    have hyO2z : f1PhaseToContact z ∈ O2'.OY b1 b2 := (h4hb_oop hO2' b1 b2).1 hzO
    have hzSec : z.2 0 ≠ 0 := (h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 hzO)
    have hz2_p2c : f1PhaseToContact (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) z) =
        O2'.phiY b1 b2 (f1PhaseToContact z) :=
      h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') hyO2z) hzSec
    have hzu2 : h'.unit a2 b2 (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2) *
        (O2'.cY b1 b2 (f1PhaseToContact z))⁻¹ ≠ 0 := by
      have h1 : (opCompPhaseMap O1 c.affHom (ref1 a2) (ref2 b2)
          (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) z)).2 0 ≠ 0 :=
        (h4hb_uop hO1 (ref1 a2)).1 hzC.2.2.2.2.2.2
      have hzEq2 := hRef2.2.2.2.2.2.2.1 b1 b2 (f1PhaseToContact z) hyO2z
      have hz2_p2c' : f1PhaseToContact (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) z) =
          O2'.phiY b1 b2 (f1PhaseToContact z) := by
        rw [hzEq2.1]
        exact h4hb_symp_p2c (by rw [← hzEq2.2.1]; exact h4hb_c_ne hAt2' (h4hb_lb hO2') hyO2z) hzSec
      have h2 : (opCompPhaseMap O1 c.affHom (ref1 a2) (ref2 b2)
          (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) z)).2 0 =
          (h'.unit a2 b2 (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2) *
            (O2'.cY b1 b2 (f1PhaseToContact z))⁻¹) * z.2 0 := by
        rw [opCompPhaseMap, hz2_p2c', hU'eq]
        have hp : (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) z).2 0 =
            (O2.cY (ref2 b1) (ref2 b2) (f1PhaseToContact z))⁻¹ * z.2 0 := rfl
        change c.affHom.unit (ref1 a2) (ref2 b2) (atlasCoord O1.phiY (c.affHom.fInv (ref2 b2, O2'.phiY b1 b2 (f1PhaseToContact z))) (ref1 a2)) *
          (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) z).2 0 = _
        have hCoord : atlasCoord O1.phiY (c.affHom.fInv (ref2 b2, O2'.phiY b1 b2 (f1PhaseToContact z))) (ref1 a2) =
            atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2 := hS2z.2
        rw [hCoord, hp, ← hzEq2.2.1, mul_assoc]
      exact left_ne_zero_of_mul (h2 ▸ h1)
    refine ⟨hzO, hz1.1, hz2.1, hz1.2, hz2.2, ?_, ?_⟩
    · simpa [opCompPhaseMap, h4hb_c2p_smul] using (hO1'.1.2.1 a1 a2).2.1 _ hzOp1 _ hzu1
    · have h3 : opCompPhaseMap O1' h' a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) z) =
          ((f1ContactToPhase (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2) (z.2 0)).1,
            (h'.unit a2 b2 (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2) *
              (O2'.cY b1 b2 (f1PhaseToContact z))⁻¹) •
            (f1ContactToPhase (atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact z))) a2) (z.2 0)).2) := by
        rw [← h4hb_c2p_smul, opCompPhaseMap, hz2_p2c]
        have hp : (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) z).2 0 =
            (O2'.cY b1 b2 (f1PhaseToContact z))⁻¹ * z.2 0 := rfl
        rw [hp, mul_assoc]
      rw [h3]; exact (hO1'.1.1 a2).2 _ hzOp2 _ hzu2
  have hDovc : f1IsConic Dov := fun q hq c0 hc0 => by
    have hqO' := (hO2'.1.2.1 b1 b2).2.1 q hq.1 c0 hc0
    have hPhS : ∀ a b z, opCompPhaseMap O1' h' a b (z.1, c0 • z.2) =
        ((opCompPhaseMap O1' h' a b z).1, c0 • (opCompPhaseMap O1' h' a b z).2) := fun a b z => by
      simp only [opCompPhaseMap, h4hb_p2c_smul hc0, Pi.smul_apply, smul_eq_mul]
      rw [← h4hb_c2p_smul]; congr 1; ring
    refine ⟨hqO', by simpa [h4hb_p2c_smul hc0] using hq.2.1, by simpa [h4hb_p2c_smul hc0] using hq.2.2.1,
      by simpa [h4hb_p2c_smul hc0] using hq.2.2.2.1, by simpa [h4hb_p2c_smul hc0] using hq.2.2.2.2.1,
      by rw [hPhS]; exact (hO1'.1.2.1 a1 a2).2.1 _ hq.2.2.2.2.2.1 c0 hc0,
      by rw [h4hb_symp_smul _ _ hc0, hPhS]; exact (hO1'.1.1 a2).2 _ hq.2.2.2.2.2.2 c0 hc0⟩
  refine ⟨h4hb_zAn_mono hDovo hDovc hSub h2.1,
    ⟨fun d hd q hq => h2.2.1.1 d hd q (hSub hq), fun q hq => h2.2.1.2 q (hSub hq)⟩,
    fun k q hq => h2.2.2.1 k q (hSub hq), fun k q hq => h2.2.2.2.1 k q (hSub hq),
    fun Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hMap m P hP => ?_⟩
  have hEqC := h2.2.2.2.2 Vs Vt hVso hVsc (hVsSub.trans (hRef1.1 a2).2.2) hVto hVtc (hVtSub.trans hSub)
    (fun q hq => by
      have hDq := hDovSub a1 a2 b1 b2 q (hVtSub hq)
      have hq2 := (hDtgtSub a2 b2 _ ⟨(hO2'.1.2.1 b2 b1).2.2 ((h4hb_oop hO2' b1 b2).2 (hVtSub hq).1),
        by rw [h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') ((h4hb_oop hO2' b1 b2).1 (hVtSub hq).1))
             ((h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 (hVtSub hq).1))]; exact (hVtSub hq).2.2.1,
        by rw [h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') ((h4hb_oop hO2' b1 b2).1 (hVtSub hq).1))
             ((h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 (hVtSub hq).1))]; exact (hVtSub hq).2.2.2.2.1,
        (hVtSub hq).2.2.2.2.2.2⟩).2
      dsimp only; rw [← hDq.2, ← hq2]; exact hMap hq) m P hP
  let W_src1 : Set F1PhasePt :=
    {z ∈ O1'.OOp a1 a2 | f1ContactSymplect (O1'.phiY a1 a2) (O1'.cY a1 a2) z ∈ Vs}
  have hW1o : IsOpen W_src1 :=
    (h4hb_symp_contOn hO1' a1 a2).isOpen_inter_preimage (hO1'.1.2.1 a1 a2).1 hVso
  have hW1c : f1IsConic W_src1 := fun z ⟨hzO, hzV⟩ c0 hc0 =>
    ⟨(hO1'.1.2.1 a1 a2).2.1 z hzO c0 hc0, by rw [h4hb_symp_smul _ _ hc0]; exact hVsc _ hzV c0 hc0⟩
  have hEq1 : f1ZEqOn W_src1 (O1'.phiOp a1 a2 P) (O1.phiOp (ref1 a1) (ref1 a2) P) :=
    hRef1.2.2.2.2.2.2.2.2.2.1 a1 a2 Vs W_src1 m P hVso hVsc hVsSub hW1o hW1c
      (fun _ hz => hz.1) (fun _ hz => hz.2) hP
  have hMap1 : Set.MapsTo (opCompPhaseMap O1' h' a1 b1) Vt W_src1 := fun q hq => by
    have hDq := hVtSub hq
    have hDt := hDtgtSub a1 b1 q ⟨(hO2'.1.2.1 b1 b2).2.2 hDq.1, hDq.2.1, hDq.2.2.2.1, (hO1'.1.2.1 a1 a2).2.2 hDq.2.2.2.2.2.1⟩
    have hEqO1 := hRef1.2.2.2.2.2.2.1 a1 a2 _ ((h4hb_oop hO1' a1 a2).1 hDq.2.2.2.2.2.1)
    have hSymp1 : f1ContactSymplect (O1'.phiY a1 a2) (O1'.cY a1 a2) (opCompPhaseMap O1' h' a1 b1 q) =
        f1ContactSymplect (O1.phiY (ref1 a1) (ref1 a2)) (O1.cY (ref1 a1) (ref1 a2))
          (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q) := by
      rw [← hDt.2]; simp only [f1ContactSymplect, hEqO1.1, hEqO1.2.1]
    have hComm := h4hb_phaseComm_coarse hO1 hO2 hc (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) q (hSub hDq)
    have hDq2 := hDovSub a1 a2 b1 b2 q hDq
    have hDt2 := hDtgtSub a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q)
      ⟨(hO2'.1.2.1 b2 b1).2.2 ((h4hb_oop hO2' b1 b2).2 hDq.1),
        by rw [h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') ((h4hb_oop hO2' b1 b2).1 hDq.1))
             ((h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 hDq.1))]; exact hDq.2.2.1,
        by rw [h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') ((h4hb_oop hO2' b1 b2).1 hDq.1))
             ((h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 hDq.1))]; exact hDq.2.2.2.2.1,
        hDq.2.2.2.2.2.2⟩
    exact ⟨hDq.2.2.2.2.2.1, by rw [hSymp1, hComm, ← hDq2.2, ← hDt2.2]; exact hMap hq⟩
  have hAn1' : f1ZIsAnalytic m W_src1 (O1'.phiOp a1 a2 P) :=
    ((hO1'.2.1 a1 a2 Vs W_src1 hVso hVsc hVsSub hW1o hW1c (fun _ hz => hz.1) (fun _ hz => hz.2)).2.2.2.2.1 m P hP).1
  have hAn1 : f1ZIsAnalytic m W_src1 (O1.phiOp (ref1 a1) (ref1 a2) P) :=
    ((hO1.2.1 (ref1 a1) (ref1 a2) Vs W_src1 hVso hVsc (hVsSub.trans (hRef1.1 a2).2.2) hW1o hW1c
      (fun _ hz => (hRef1.2.1 a1 a2).2 hz.1) (fun z hz => by
        have hEqO1 := hRef1.2.2.2.2.2.2.1 a1 a2 _ ((h4hb_oop hO1' a1 a2).1 hz.1)
        simpa [f1ContactSymplect, hEqO1.1, hEqO1.2.1] using hz.2)).2.2.2.2.1 m P hP).1
  have hLHS_eq : f1ZEqOn Vt (c'.kOp a1 b1 (O1'.phiOp a1 a2 P)) (c.kOp (ref1 a1) (ref2 b1) (O1.phiOp (ref1 a1) (ref1 a2) P)) :=
    (hC1' a1 b1 W_src1 Vt hW1o hW1c (fun _ hz => (hO1'.1.2.1 a1 a2).2.2 hz.1) hVto hVtc
      (fun q hq => ⟨(hO2'.1.2.1 b1 b2).2.2 (hVtSub hq).1, (hVtSub hq).2.1, (hVtSub hq).2.2.2.1,
        (hO1'.1.2.1 a1 a2).2.2 (hVtSub hq).2.2.2.2.2.1⟩) hMap1).1 _ _ hEq1
  let W_mid2 : Set F1PhasePt :=
    {z ∈ O2'.OOp b2 b1 | f1ContactSymplect (O2'.phiY b2 b1) (O2'.cY b2 b1) z ∈ Vt}
  have hW2o : IsOpen W_mid2 := (h4hb_symp_contOn hO2' b2 b1).isOpen_inter_preimage (hO2'.1.2.1 b2 b1).1 hVto
  have hW2c : f1IsConic W_mid2 := fun z ⟨hzO, hzV⟩ c0 hc0 =>
    ⟨(hO2'.1.2.1 b2 b1).2.1 z hzO c0 hc0, by rw [h4hb_symp_smul _ _ hc0]; exact hVtc _ hzV c0 hc0⟩
  have hW2_dtgt : W_mid2 ⊆ opCompDtgt O1' O2' h' a2 b2 := fun z ⟨hzO, hzV⟩ => by
    have hDq := hVtSub hzV
    have hinv := h4hb_symp_inv hO2' hzO
    have hsy := h4hb_symp_p2c (Φ := O2'.phiY b1 b2) (h4hb_c_ne hAt2' (h4hb_lb hO2') ((h4hb_oop hO2' b1 b2).1 hDq.1))
      ((h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 hDq.1))
    exact ⟨(hO2'.1.2.1 b2 b1).2.2 hzO, by rw [← hinv, hsy]; exact hDq.2.2.1,
      by rw [← hinv, hsy]; exact hDq.2.2.2.2.1, by rw [← hinv]; exact hDq.2.2.2.2.2.2⟩
  have hAn2 : f1ZIsAnalytic m W_mid2 (c'.kOp a2 b2 P) :=
    ((hC1' a2 b2 Vs W_mid2 hVso hVsc hVsSub hW2o hW2c hW2_dtgt (fun z ⟨hzO, hzV⟩ => by
      rw [← h4hb_symp_inv hO2' hzO]; exact hMap hzV)).2.2.2.2.1 m P hP).1
  have hEq2 : f1ZEqOn Vt (O2'.phiOp b1 b2 (c'.kOp a2 b2 P)) (O2.phiOp (ref2 b1) (ref2 b2) (c'.kOp a2 b2 P)) :=
    hRef2.2.2.2.2.2.2.2.2.2.1 b1 b2 W_mid2 Vt m (c'.kOp a2 b2 P) hW2o hW2c
      (fun _ hz => (hO2'.1.2.1 b2 b1).2.2 hz.1) hVto hVtc (fun _ hq => (hVtSub hq).1)
      (fun q hq => ⟨(h4hb_oop hO2' b1 b2).2 (hVtSub hq).1, by rw [h4hb_symp_inv hO2' (hVtSub hq).1]; exact hq⟩) hAn2
  have hRHS_eq : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m (c'.TOp a1 a2 b1 b2) (O2'.phiOp b1 b2 (c'.kOp a2 b2 P)))
        (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2)))
      (f1ZProd m 0 (f1ZProd 0 m (c'.TOp a1 a2 b1 b2) (O2.phiOp (ref2 b1) (ref2 b2) (c'.kOp a2 b2 P)))
        (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2))) :=
    h4hb_zProd_congr hVto m 0
      (h4hb_zProd_congr hVto 0 m (fun _ _ _ => rfl) hEq2) (fun _ _ _ => rfl)
  intro d q hq; rw [hLHS_eq d q hq, hEqC d q hq, ← hRHS_eq d q hq]

private lemma h4hb_restrict_C3 {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
    [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hSubSrc : ∀ a, O1'.UY a ⊆ c.affHom.Vsrc (ref1 a))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (hV2sub : ∀ b, h'.Vtgt b ⊆ O2'.UY b ∩ c.affHom.Vtgt (ref2 b))
    (hG'proj : ∀ b w, w ∈ h'.Vtgt b → AtlasSame O1.OY O1.phiY (c.affHom.fInv (ref2 b, w)) (ref1 (h'.fInv (b, w)).1, (h'.fInv (b, w)).2))
    (hU'eq : ∀ a b, h'.unit a b = c.affHom.unit (ref1 a) (ref2 b))
    (hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' c.spin)
    (hD3Sub : ∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1' O2' h' a1 a2 a3 b1 b2 b3 →
      q ∈ opCompD3 O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref1 a3) (ref2 b1) (ref2 b2) (ref2 b3))
    (hC1' : ∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O2' h' a b) (fun P => c.kOp (ref1 a) (ref2 b) P) (opCompPhaseMap O1' h' a b)) :
    let c' : OpPhysicalComparison α β :=
      { affHom := h', spin := c.spin,
        kOp := fun a b => c.kOp (ref1 a) (ref2 b),
        TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
        FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
    ∀ a1 a2 a3 b1 b2 b3, let D3 := opCompD3 O1' O2' h' a1 a2 a3 b1 b2 b3
      f1ZEqOn D3
        (f1ZProd 0 0 (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (O2'.phiOp b1 b2 (c'.TOp a2 a3 b2 b3))) (O2'.COp b1 b2 b3))
        (f1ZProd 0 0 (c'.kOp a1 b1 (O1'.COp a1 a2 a3)) (c'.TOp a1 a3 b1 b3)) := by
  intro c'
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2; have hAt1' := h4hb_at hO1'; have hAt2' := h4hb_at hO2'
  have hRefSame1 : ∀ p q : α × P9Pt, AtlasSame O1'.OY O1'.phiY p q →
      AtlasSame O1.OY O1.phiY (ref1 p.1, p.2) (ref1 q.1, q.2) :=
    fun p q hs => ⟨(hRef1.2.1 p.1 q.1).1 hs.1, by rw [← (hRef1.2.2.2.2.2.2.1 p.1 q.1 p.2 hs.1).1]; exact hs.2⟩
  intro a1 a2 a3 b1 b2 b3 D3
  have hD3o : IsOpen D3 := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have hqO : q ∈ O2'.O3Op b1 b2 b3 := hq.1
    have hqSec : q ∈ f1ConicSector := (h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hqO))
    have hC1 : ContinuousAt f1PhaseToContact q :=
      h4hb_p2c_contOn.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hqSec)
    have hy12 : f1PhaseToContact q ∈ O2'.OY b1 b2 := (h4hb_oop hO2' b1 b2).1 ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hqO)
    have hy13 : f1PhaseToContact q ∈ O2'.OY b1 b3 := (h4hb_oop hO2' b1 b3).1 ((hO2'.1.2.2.1 b1 b2 b3).2.2.2 hqO)
    have hCphi2 : ContinuousAt (fun z => O2'.phiY b1 b2 (f1PhaseToContact z)) q :=
      ((hAt2'.2.2.2.1 b1 b2).continuousOn.continuousAt ((hAt2'.2.1 b1 b2).1.mem_nhds hy12)).comp hC1
    have hCphi3 : ContinuousAt (fun z => O2'.phiY b1 b3 (f1PhaseToContact z)) q :=
      ((hAt2'.2.2.2.1 b1 b3).continuousOn.continuousAt ((hAt2'.2.1 b1 b3).1.mem_nhds hy13)).comp hC1
    have hAg1 := h4hb_open_atlasIn hAt1' (fun j => (hArr'.2.2.2.2.2.1.1 j).1) hArr'.2.2.2.2.2.2.2.1 b1 a1
    have hAg2 := h4hb_open_atlasIn hAt1' (fun j => (hArr'.2.2.2.2.2.1.1 j).1) hArr'.2.2.2.2.2.2.2.1 b2 a2
    have hAg3 := h4hb_open_atlasIn hAt1' (fun j => (hArr'.2.2.2.2.2.1.1 j).1) hArr'.2.2.2.2.2.2.2.1 b3 a3
    have hCg1 : ContinuousAt (fun z => atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1) q :=
      (hAg1.2.continuousAt (hAg1.1.mem_nhds ⟨hq.2.1, hq.2.2.2.2.1⟩)).comp hC1
    have hu1_ne : h'.unit a1 b1 (atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1) ≠ 0 := by
      have h1 : (opCompPhaseMap O1' h' a1 b1 q).2 0 ≠ 0 :=
        (h4hb_uop hO1' a1).1 ((hO1'.1.2.1 a1 a2).2.2 ((hO1'.1.2.2.1 a1 a2 a3).2.2.1 hq.2.2.2.2.2.2.2))
      exact left_ne_zero_of_mul (by simpa [opCompPhaseMap, f1ContactToPhase] using h1)
    have hBase1 : f1ContactToPhase (atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1) (q.2 0) ∈ O1'.O3Op a1 a2 a3 := by
      have h1 := (hO1'.1.2.2.1 a1 a2 a3).2.1 _ hq.2.2.2.2.2.2.2 _ (inv_ne_zero hu1_ne)
      simpa [opCompPhaseMap, ← h4hb_c2p_smul, inv_mul_cancel_left₀ hu1_ne] using h1
    have hC_p0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q := (continuous_apply 0).continuousAt.comp continuous_snd.continuousAt
    filter_upwards [(hO2'.1.2.2.1 b1 b2 b3).1.mem_nhds hqO,
      hC1.preimage_mem_nhds (hAg1.1.mem_nhds ⟨hq.2.1, hq.2.2.2.2.1⟩),
      hCphi2.preimage_mem_nhds (hAg2.1.mem_nhds ⟨hq.2.2.1, hq.2.2.2.2.2.1⟩),
      hCphi3.preimage_mem_nhds (hAg3.1.mem_nhds ⟨hq.2.2.2.1, hq.2.2.2.2.2.2.1⟩),
      (h4hb_c2p_cont.continuousAt.comp (hCg1.prodMk hC_p0)).preimage_mem_nhds
        ((hO1'.1.2.2.1 a1 a2 a3).1.mem_nhds hBase1)] with z hzO hz1 hz2 hz3 hzOp1
    have hy1z_in : atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1 ∈ c.affHom.Vsrc (ref1 a1) :=
      hSubSrc a1 (h4hb_in_mem hAt1' hz1.2).2
    have hS1z := h4hb_same_trans hAt1 (hG'proj b1 _ hz1.1) (hRefSame1 _ _ (h4hb_in_same_coord hz1.2))
    have hMpz : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
        (ref1 a1, atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1) (ref2 b1, f1PhaseToContact z) :=
      hc.1.2.2.2.2.2.2.2.2.2.1 _ _
        ⟨(ref2 b1, f1PhaseToContact z), h4hb_same_refl hAt2 ((hRef2.1 b1).2.1 ((h4hb_uop hO2' b1).2
          ((hO2'.1.2.1 b1 b2).2.2 ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hzO)))), (hV2sub b1 hz1.1).2, hS1z⟩
    have hFb1 : AtlasInChart O2.OY (c.affHom.f (ref1 a1, atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1)) (ref2 b1) :=
      (h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 hy1z_in hMpz).1
    have hzu1 : h'.unit a1 b1 (atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact z)) a1) ≠ 0 := by
      rw [hU'eq a1 b1]; exact (hc.1.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 a1) _ (ref2 b1) hy1z_in hFb1).1
    exact ⟨hzO, hz1.1, hz2.1, hz3.1, hz1.2, hz2.2, hz3.2,
      by simpa [opCompPhaseMap, h4hb_c2p_smul] using (hO1'.1.2.2.1 a1 a2 a3).2.1 _ hzOp1 _ hzu1⟩
  have hD3c : f1IsConic D3 := fun q hq c0 hc0 => by
    have hPhS : opCompPhaseMap O1' h' a1 b1 (q.1, c0 • q.2) =
        ((opCompPhaseMap O1' h' a1 b1 q).1, c0 • (opCompPhaseMap O1' h' a1 b1 q).2) := by
      simp only [opCompPhaseMap, h4hb_p2c_smul hc0, Pi.smul_apply, smul_eq_mul]
      rw [← h4hb_c2p_smul]; congr 1; ring
    exact ⟨(hO2'.1.2.2.1 b1 b2 b3).2.1 q hq.1 c0 hc0,
      by simpa [h4hb_p2c_smul hc0] using hq.2.1, by simpa [h4hb_p2c_smul hc0] using hq.2.2.1,
      by simpa [h4hb_p2c_smul hc0] using hq.2.2.2.1, by simpa [h4hb_p2c_smul hc0] using hq.2.2.2.2.1,
      by simpa [h4hb_p2c_smul hc0] using hq.2.2.2.2.2.1, by simpa [h4hb_p2c_smul hc0] using hq.2.2.2.2.2.2.1,
      by rw [hPhS]; exact (hO1'.1.2.2.1 a1 a2 a3).2.1 _ hq.2.2.2.2.2.2.2 c0 hc0⟩
  have hEqC : f1ZEqOn D3
      (f1ZProd 0 0 (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (O2.phiOp (ref2 b1) (ref2 b2) (c'.TOp a2 a3 b2 b3)))
        (O2.COp (ref2 b1) (ref2 b2) (ref2 b3)))
      (f1ZProd 0 0 (c'.kOp a1 b1 (O1.COp (ref1 a1) (ref1 a2) (ref1 a3))) (c'.TOp a1 a3 b1 b3)) :=
    fun d q hq => hc.2.2.2.2.2.2.1 (ref1 a1) (ref1 a2) (ref1 a3) (ref2 b1) (ref2 b2) (ref2 b3) d q
      (hD3Sub a1 a2 a3 b1 b2 b3 q hq)
  have hCOp2 : f1ZEqOn D3 (O2'.COp b1 b2 b3) (O2.COp (ref2 b1) (ref2 b2) (ref2 b3)) :=
    fun d q hq => hRef2.2.2.2.2.2.2.2.2.2.2.1 b1 b2 b3 d q hq.1
  have hCOp1 : f1ZEqOn D3 (c'.kOp a1 b1 (O1'.COp a1 a2 a3)) (c'.kOp a1 b1 (O1.COp (ref1 a1) (ref1 a2) (ref1 a3))) :=
    (hC1' a1 b1 (O1'.O3Op a1 a2 a3) D3 (hO1'.1.2.2.1 a1 a2 a3).1 (hO1'.1.2.2.1 a1 a2 a3).2.1
      (fun _ hz => (hO1'.1.2.1 a1 a2).2.2 ((hO1'.1.2.2.1 a1 a2 a3).2.2.1 hz)) hD3o hD3c
      (fun _ hq => ⟨(hO2'.1.2.1 b1 b2).2.2 ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hq.1), hq.2.1, hq.2.2.2.2.1,
        (hO1'.1.2.1 a1 a2).2.2 ((hO1'.1.2.2.1 a1 a2 a3).2.2.1 hq.2.2.2.2.2.2.2)⟩)
      (fun _ hq => hq.2.2.2.2.2.2.2)).1 _ _
      (hRef1.2.2.2.2.2.2.2.2.2.2.1 a1 a2 a3)
  let W_mid3 : Set F1PhasePt :=
    {z ∈ O2'.OOp b2 b1 | f1ContactSymplect (O2'.phiY b2 b1) (O2'.cY b2 b1) z ∈ D3}
  have hW3o : IsOpen W_mid3 := (h4hb_symp_contOn hO2' b2 b1).isOpen_inter_preimage (hO2'.1.2.1 b2 b1).1 hD3o
  have hW3c : f1IsConic W_mid3 := fun z ⟨hzO, hzD⟩ c0 hc0 =>
    ⟨(hO2'.1.2.1 b2 b1).2.1 z hzO c0 hc0, by rw [h4hb_symp_smul _ _ hc0]; exact hD3c _ hzD c0 hc0⟩
  have hW3_dov : W_mid3 ⊆ opCompDov O1 O2 c.affHom (ref1 a2) (ref1 a3) (ref2 b2) (ref2 b3) := by
    intro z ⟨hzO, hzD⟩
    set q := f1ContactSymplect (O2'.phiY b2 b1) (O2'.cY b2 b1) z
    have hzq : z = f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q := (h4hb_symp_inv hO2' hzO).symm
    have hq3c := hD3Sub a1 a2 a3 b1 b2 b3 q hzD
    have hq12 : q ∈ O2'.OOp b1 b2 := (hO2'.1.2.2.1 b1 b2 b3).2.2.1 hzD.1
    have hy12' : f1PhaseToContact q ∈ O2'.OY b1 b2 := (h4hb_oop hO2' b1 b2).1 hq12
    have hEq2 := hRef2.2.2.2.2.2.2.1 b1 b2 (f1PhaseToContact q) hy12'
    have hzqC : z = f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q := by
      rw [hzq]; simp only [f1ContactSymplect, hEq2.1, hEq2.2.1]
    have hzO23 : z ∈ O2.OOp (ref2 b2) (ref2 b3) := by
      rw [hzqC]; exact hO2.2.2.2.2.2.2.1 (ref2 b1) (ref2 b2) (ref2 b3) hq3c.1
    have hzp2c : f1PhaseToContact z = O2.phiY (ref2 b1) (ref2 b2) (f1PhaseToContact q) := by
      rw [hzqC]; exact h4hb_symp_p2c (h4hb_c_ne hAt2 (h4hb_lb hO2) ((hRef2.2.1 b1 b2).1 hy12'))
        ((h4hb_uop hO2 (ref2 b1)).1 ((hO2.1.2.1 _ _).2.2 ((hO2.1.2.2.1 _ _ _).2.2.1 hq3c.1)))
    have hy23_phi : O2.phiY (ref2 b2) (ref2 b3) (f1PhaseToContact z) = O2.phiY (ref2 b1) (ref2 b3) (f1PhaseToContact q) := by
      rw [hzp2c]
      exact (hAt2.2.2.2.2.2.2.1 (ref2 b1) (ref2 b2) (ref2 b3) _ ((hRef2.2.1 b1 b2).1 hy12')
        (by rw [← hzp2c]; exact (h4hb_oop hO2 (ref2 b2) (ref2 b3)).1 hzO23)).2
    -- Use c.affHom unit cocycle on y1, y2, y3 ∈ c.affHom.Vsrc (via hSubSrc)!
    have hy1V : atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact q)) (ref1 a1) ∈ c.affHom.Vsrc (ref1 a1) := by
      have hS1 := h4hb_same_trans hAt1 (hG'proj b1 _ hzD.2.1) (hRefSame1 _ _ (h4hb_in_same_coord hzD.2.2.2.2.1))
      have hEq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact q)) (ref1 a1) =
          atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1 := hS1.2
      rw [hEq]; exact hSubSrc a1 (h4hb_in_mem hAt1' hzD.2.2.2.2.1).2
    have hy2V : atlasCoord O1.phiY (c.affHom.fInv (ref2 b2, O2.phiY (ref2 b1) (ref2 b2) (f1PhaseToContact q))) (ref1 a2) ∈
        c.affHom.Vsrc (ref1 a2) := by
      have hS2 := h4hb_same_trans hAt1 (hG'proj b2 _ hzD.2.2.1) (hRefSame1 _ _ (h4hb_in_same_coord hzD.2.2.2.2.2.1))
      have hEq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b2, O2'.phiY b1 b2 (f1PhaseToContact q))) (ref1 a2) =
          atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2 := hS2.2
      rw [← hEq2.1, hEq]; exact hSubSrc a2 (h4hb_in_mem hAt1' hzD.2.2.2.2.2.1).2
    have hy3V : atlasCoord O1.phiY (c.affHom.fInv (ref2 b3, O2.phiY (ref2 b1) (ref2 b3) (f1PhaseToContact q))) (ref1 a3) ∈
        c.affHom.Vsrc (ref1 a3) := by
      have hy13' : f1PhaseToContact q ∈ O2'.OY b1 b3 := (h4hb_oop hO2' b1 b3).1 ((hO2'.1.2.2.1 b1 b2 b3).2.2.2 hzD.1)
      have hEq3 := hRef2.2.2.2.2.2.2.1 b1 b3 (f1PhaseToContact q) hy13'
      have hS3 := h4hb_same_trans hAt1 (hG'proj b3 _ hzD.2.2.2.1) (hRefSame1 _ _ (h4hb_in_same_coord hzD.2.2.2.2.2.2.1))
      have hEq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b3, O2'.phiY b1 b3 (f1PhaseToContact q))) (ref1 a3) =
          atlasCoord O1'.phiY (h'.fInv (b3, O2'.phiY b1 b3 (f1PhaseToContact q))) a3 := hS3.2
      rw [← hEq3.1, hEq]; exact hSubSrc a3 (h4hb_in_mem hAt1' hzD.2.2.2.2.2.2.1).2
    have hPairEq : ∀ (k : β) (yk' : P9Pt) (ak : α),
        f1PhaseToContact q ∈ O2.OY (ref2 b1) (ref2 k) → yk' = O2.phiY (ref2 b1) (ref2 k) (f1PhaseToContact q) →
        yk' ∈ c.affHom.Vtgt (ref2 k) → AtlasInChart O1.OY (c.affHom.fInv (ref2 k, yk')) (ref1 ak) →
        atlasCoord O1.phiY (c.affHom.fInv (ref2 k, yk')) (ref1 ak) ∈ c.affHom.Vsrc (ref1 ak) →
        opCompPhaseMap O1 c.affHom (ref1 ak) (ref2 k)
          (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 k)) (O2.cY (ref2 b1) (ref2 k)) q) =
        f1ContactSymplect (O1.phiY (ref1 a1) (ref1 ak)) (O1.cY (ref1 a1) (ref1 ak))
          (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q) := by
      intro k yk' ak hykO hykEq hykVt hakIn hykV
      set y1 := atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact q)) (ref1 a1)
      set yk := atlasCoord O1.phiY (c.affHom.fInv (ref2 k, yk')) (ref1 ak)
      have hS1k_tgt : AtlasSame O2.OY O2.phiY (ref2 b1, f1PhaseToContact q) (ref2 k, yk') := ⟨hykO, hykEq.symm⟩
      have hS1k_src : AtlasSame O1.OY O1.phiY (ref1 a1, y1) (ref1 ak, yk) :=
        h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hq3c.2.2.2.2.1))
          (h4hb_same_trans hAt1 (hc.1.2.2.2.2.2.2.2.1.1 _ _ hq3c.2.1 hykVt hS1k_tgt) (h4hb_in_same_coord hakIn))
      have hF1 := h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 hy1V
        (hc.1.2.2.2.2.2.2.2.2.2.1 _ _ ⟨(ref2 b1, f1PhaseToContact q),
          h4hb_same_refl hAt2 ((hAt2.2.1 _ _).2 hykO), hq3c.2.1, h4hb_in_same_coord hq3c.2.2.2.2.1⟩)
      have hFk := h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 hykV
        (hc.1.2.2.2.2.2.2.2.2.2.1 _ _ ⟨(ref2 k, yk'),
          h4hb_same_refl hAt2 (by rw [hykEq]; exact (hAt2.2.1 _ _).2 (hAt2.2.2.2.2.1 _ _ hykO)), hykVt, h4hb_in_same_coord hakIn⟩)
      have hCoc := (hc.1.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 a1) (ref1 ak) (ref2 b1) (ref2 k) y1 yk
        hy1V hykV hS1k_src hF1.1 hFk.1).1
      have hF1eq : atlasCoord O2.phiY (c.affHom.f (ref1 a1, y1)) (ref2 b1) = f1PhaseToContact q := hF1.2
      dsimp only [opToCalibratedAffine] at hCoc; rw [hF1eq] at hCoc
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2 (ref2 b1)).1 ((hO2.1.2.1 _ _).2.2 ((hO2.1.2.2.1 _ _ _).2.2.1 hq3c.1))
      have hc2ne : O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q) ≠ 0 := h4hb_c_ne hAt2 (h4hb_lb hO2) hykO
      have hc1ne : O1.cY (ref1 a1) (ref1 ak) y1 ≠ 0 := h4hb_c_ne hAt1 (h4hb_lb hO1) hS1k_src.1
      have hu1ne : c.affHom.unit (ref1 a1) (ref2 b1) y1 ≠ 0 :=
        (hc.1.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 a1) y1 (ref2 b1) hy1V hF1.1).1
      have hp2c_k : f1PhaseToContact (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 k)) (O2.cY (ref2 b1) (ref2 k)) q) = yk' := by
        rw [hykEq]; exact h4hb_symp_p2c hc2ne hq0
      have hp2c_1 : f1PhaseToContact (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q) = y1 :=
        h4hb_recovers y1 (mul_ne_zero hu1ne hq0)
      have hCoc' : c.affHom.unit (ref1 ak) (ref2 k) yk * O1.cY (ref1 a1) (ref1 ak) y1 =
          O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q) * c.affHom.unit (ref1 a1) (ref2 b1) y1 := hCoc
      have hEqM : c.affHom.unit (ref1 ak) (ref2 k) yk * ((O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q))⁻¹ * q.2 0) =
          (O1.cY (ref1 a1) (ref1 ak) y1)⁻¹ * (c.affHom.unit (ref1 a1) (ref2 b1) y1 * q.2 0) := by
        have hBase : c.affHom.unit (ref1 ak) (ref2 k) yk * (O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q))⁻¹ =
            (O1.cY (ref1 a1) (ref1 ak) y1)⁻¹ * c.affHom.unit (ref1 a1) (ref2 b1) y1 := by
          field_simp [hc1ne, hc2ne]; linear_combination hCoc'
        calc c.affHom.unit (ref1 ak) (ref2 k) yk * ((O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q))⁻¹ * q.2 0)
            = (c.affHom.unit (ref1 ak) (ref2 k) yk * (O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q))⁻¹) * q.2 0 := by ring
          _ = ((O1.cY (ref1 a1) (ref1 ak) y1)⁻¹ * c.affHom.unit (ref1 a1) (ref2 b1) y1) * q.2 0 := by rw [hBase]
          _ = (O1.cY (ref1 a1) (ref1 ak) y1)⁻¹ * (c.affHom.unit (ref1 a1) (ref2 b1) y1 * q.2 0) := by ring
      have hp_k : (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 k)) (O2.cY (ref2 b1) (ref2 k)) q).2 0 =
          (O2.cY (ref2 b1) (ref2 k) (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
      have hp_1 : (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q).2 0 =
          c.affHom.unit (ref1 a1) (ref2 b1) y1 * q.2 0 := rfl
      have hCoordEq : O1.phiY (ref1 a1) (ref1 ak) y1 = yk := hS1k_src.2
      show f1ContactToPhase (atlasCoord O1.phiY (c.affHom.fInv (ref2 k, f1PhaseToContact
            (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 k)) (O2.cY (ref2 b1) (ref2 k)) q))) (ref1 ak))
          (c.affHom.unit (ref1 ak) (ref2 k) (atlasCoord O1.phiY (c.affHom.fInv (ref2 k, f1PhaseToContact
            (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 k)) (O2.cY (ref2 b1) (ref2 k)) q))) (ref1 ak)) *
            (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 k)) (O2.cY (ref2 b1) (ref2 k)) q).2 0) =
        f1ContactToPhase (O1.phiY (ref1 a1) (ref1 ak) (f1PhaseToContact (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q)))
          ((O1.cY (ref1 a1) (ref1 ak) (f1PhaseToContact (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q)))⁻¹ *
            (opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q).2 0)
      rw [hp2c_k, hp2c_1, hp_k, hp_1]
      change f1ContactToPhase yk (c.affHom.unit (ref1 ak) (ref2 k) yk * _) =
        f1ContactToPhase (O1.phiY (ref1 a1) (ref1 ak) y1) _
      rw [hCoordEq, hEqM]
    have hPh2 : opCompPhaseMap O1 c.affHom (ref1 a2) (ref2 b2) z ∈ O1.OOp (ref1 a2) (ref1 a3) := by
      rw [hzqC, hPairEq b2 _ a2 ((hRef2.2.1 b1 b2).1 hy12') rfl hq3c.2.2.1 hq3c.2.2.2.2.2.1 hy2V]
      exact hO1.2.2.2.2.2.2.1 (ref1 a1) (ref1 a2) (ref1 a3) hq3c.2.2.2.2.2.2.2
    have hSymp23 : f1ContactSymplect (O2.phiY (ref2 b2) (ref2 b3)) (O2.cY (ref2 b2) (ref2 b3)) z =
        f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b3)) (O2.cY (ref2 b1) (ref2 b3)) q := by
      have hCyc := (h4hb_lb hO2).2.2 (ref2 b1) (ref2 b2) (ref2 b3) (f1PhaseToContact q)
        ((hRef2.2.1 b1 b2).1 hy12') (by rw [← hzp2c]; exact (h4hb_oop hO2 (ref2 b2) (ref2 b3)).1 hzO23)
      have hM : (O2.cY (ref2 b2) (ref2 b3) (O2.phiY (ref2 b1) (ref2 b2) (f1PhaseToContact q)))⁻¹ *
          ((O2.cY (ref2 b1) (ref2 b2) (f1PhaseToContact q))⁻¹ * q.2 0) =
          (O2.cY (ref2 b1) (ref2 b3) (f1PhaseToContact q))⁻¹ * q.2 0 := by
        rw [← mul_assoc, ← mul_inv, hCyc]
      have hz2_0 : z.2 0 = (O2.cY (ref2 b1) (ref2 b2) (f1PhaseToContact q))⁻¹ * q.2 0 := by
        rw [hzqC]; rfl
      show f1ContactToPhase (O2.phiY (ref2 b2) (ref2 b3) (f1PhaseToContact z))
          ((O2.cY (ref2 b2) (ref2 b3) (f1PhaseToContact z))⁻¹ * z.2 0) =
        f1ContactToPhase (O2.phiY (ref2 b1) (ref2 b3) (f1PhaseToContact q))
          ((O2.cY (ref2 b1) (ref2 b3) (f1PhaseToContact q))⁻¹ * q.2 0)
      rw [hy23_phi, hzp2c, hz2_0, hM]
    have hPh3 : opCompPhaseMap O1 c.affHom (ref1 a3) (ref2 b3)
        (f1ContactSymplect (O2.phiY (ref2 b2) (ref2 b3)) (O2.cY (ref2 b2) (ref2 b3)) z) ∈ O1.UOp (ref1 a3) := by
      have hy13O : f1PhaseToContact q ∈ O2.OY (ref2 b1) (ref2 b3) :=
        (h4hb_oop hO2 (ref2 b1) (ref2 b3)).1 ((hO2.1.2.2.1 _ _ _).2.2.2 hq3c.1)
      rw [hSymp23, hPairEq b3 _ a3 hy13O rfl hq3c.2.2.2.1 hq3c.2.2.2.2.2.2.1 hy3V]
      exact (hO1.1.2.1 (ref1 a3) (ref1 a1)).2.2
        ((h4hb_oop hO1 (ref1 a1) (ref1 a3)).2 ((hO1.1.2.2.1 _ _ _).2.2.2 hq3c.2.2.2.2.2.2.2))
    exact ⟨hzO23, hzp2c ▸ hq3c.2.2.1, hy23_phi ▸ hq3c.2.2.2.1, hzp2c ▸ hq3c.2.2.2.2.2.1,
      hy23_phi ▸ hq3c.2.2.2.2.2.2.1, hPh2, hPh3⟩
  have hAnT23 : f1ZIsAnalytic 0 W_mid3 (c'.TOp a2 a3 b2 b3) :=
    h4hb_zAn_mono hW3o hW3c hW3_dov (hc.2.2.2.2.2.1 (ref1 a2) (ref1 a3) (ref2 b2) (ref2 b3)).1
  have hPhiT23 : f1ZEqOn D3 (O2'.phiOp b1 b2 (c'.TOp a2 a3 b2 b3)) (O2.phiOp (ref2 b1) (ref2 b2) (c'.TOp a2 a3 b2 b3)) :=
    hRef2.2.2.2.2.2.2.2.2.2.1 b1 b2 W_mid3 D3 0 (c'.TOp a2 a3 b2 b3) hW3o hW3c
      (fun _ hz => (hO2'.1.2.1 b2 b1).2.2 hz.1) hD3o hD3c (fun _ hq => (hO2'.1.2.2.1 b1 b2 b3).2.2.1 hq.1)
      (fun q hq => ⟨(h4hb_oop hO2' b1 b2).2 ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hq.1),
        by rw [h4hb_symp_inv hO2' ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hq.1)]; exact hq⟩) hAnT23
  have hL : f1ZEqOn D3
      (f1ZProd 0 0 (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (O2'.phiOp b1 b2 (c'.TOp a2 a3 b2 b3))) (O2'.COp b1 b2 b3))
      (f1ZProd 0 0 (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (O2.phiOp (ref2 b1) (ref2 b2) (c'.TOp a2 a3 b2 b3))) (O2.COp (ref2 b1) (ref2 b2) (ref2 b3))) :=
    h4hb_zProd_congr hD3o 0 0 (h4hb_zProd_congr hD3o 0 0 (fun _ _ _ => rfl) hPhiT23) hCOp2
  have hR : f1ZEqOn D3
      (f1ZProd 0 0 (c'.kOp a1 b1 (O1'.COp a1 a2 a3)) (c'.TOp a1 a3 b1 b3))
      (f1ZProd 0 0 (c'.kOp a1 b1 (O1.COp (ref1 a1) (ref1 a2) (ref1 a3))) (c'.TOp a1 a3 b1 b3)) :=
    h4hb_zProd_congr hD3o 0 0 hCOp1 (fun _ _ _ => rfl)
  intro d q hq; rw [hL d q hq, hEqC d q hq, ← hR d q hq]

private lemma h4hb_restrict_C5 {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
    [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {keep1 : MPt → α → H3ModQ → Prop} {keep2 : MPt → β → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    {Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) keep1}
    {Ct'' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => h'.base 0) keep2}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0)
    (hSky1' : h4HasLocalSkyModuleDataV1 O1' 0) (hSky2' : h4HasLocalSkyModuleDataV1 O2' (c.affHom.base 0))
    (hNear1 : h4IsOpRefinementNear O1 O1' ref1 0) (hNear2 : h4IsOpRefinementNear O2 O2' ref2 (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (hB' : h'.base = c.affHom.base)
    (hMapsProj : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f p q →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f (ref1 p.1, p.2) (ref2 q.1, q.2))
    (hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' c.spin)
    (hDovSub : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O2' h' a1 a2 b1 b2 →
      q ∈ opCompDov O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) ∧
      f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q =
        f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q)
    (hModPairSub : ∀ a b Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
      OpCompModPair O1 O2 c.affHom (ref1 a) (ref2 b) Ws Wt)
    (hLiftSub2 : ∀ b U W, OpModDomLiftsInto O2' (c.affHom.base 0) b U W →
      OpModDomLiftsInto O2 (c.affHom.base 0) (ref2 b) U W)
    (hGlM : h4HasSliceGluedModuleMapsV1 O1' O2' h' (fun a b => c.kOp (ref1 a) (ref2 b))
      (fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)) Cs' Ct'')
    (hC4' : ∀ a b,
      (∀ Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 →
          opModEqOn Wt (c.FMod (ref1 a) (ref2 b) m1) (c.FMod (ref1 a) (ref2 b) m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (c.FMod (ref1 a) (ref2 b) (opModAdd m1 m2))
            (opModAdd (c.FMod (ref1 a) (ref2 b) m1) (c.FMod (ref1 a) (ref2 b) m2))) ∧
        (∀ d (c0 : ℂ) v, opModIsAnalytic d Ws v →
          opModEqOn Wt (c.FMod (ref1 a) (ref2 b) (opModSmul c0 v))
            (opModSmul c0 (c.FMod (ref1 a) (ref2 b) v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c.FMod (ref1 a) (ref2 b) v)))) :
    let x2 := c.affHom.base 0
    let c' : OpPhysicalComparison α β :=
      { affHom := h', spin := c.spin,
        kOp := fun a b => c.kOp (ref1 a) (ref2 b),
        TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
        FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
    ∀ a1 a2 b1 b2 Ws Wov,
      IsOpen Ws ∧ (∀ pt ∈ Ws, pt.2 ≠ 0 ∧ ∀ c0 : ℂ, c0 ≠ 0 → (pt.1, c0 * pt.2) ∈ Ws) →
      Ws ⊆ opCompModDsrcV2 O1' O2' h' a2 b2 ∩ opModDomOv O1' 0 a2 a1 →
      IsOpen Wov ∧ (∀ pt ∈ Wov, pt.2 ≠ 0 ∧ ∀ c0 : ℂ, c0 ≠ 0 → (pt.1, c0 * pt.2) ∈ Wov) →
      Wov ⊆ opCompModDovV2 O1' O2' h' a1 a2 b1 b2 →
      (∀ pt' ∈ Wov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f
          (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1)
          (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt'.1) →
        (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) q1, pt'.2) ∈ Ws) →
      ∀ d v, opModIsAnalytic d Ws v →
        opModEqOn Wov (c'.FMod a1 b1 (O1'.tauMod 0 a1 a2 v))
          (O2'.modAct x2 b1 (c'.TOp a1 a2 b1 b2) (O2'.tauMod x2 b1 b2 (c'.FMod a2 b2 v))) := by
  intro x2 c'
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2; have hAt1' := h4hb_at hO1'; have hAt2' := h4hb_at hO2'
  have hMod1 := h4hb_mod0 hO1; have hMod2 := hc.2.1; have hMod1' := h4hb_mod0 hO1'
  have hMod2' : OpIsLocallyStandardModuleAtV2 O2' x2 :=
    (hSky2'.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2'.choose_spec.1)).2.2
  have hSky1At : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 :=
    (hSky1.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky1.choose_spec.1)).1
  intro a1 a2 b1 b2 Ws Wov ⟨hWso, hWsc⟩ hWsSub ⟨hWovo, hWovc⟩ hWovSub hWmap d v hv k pt0 hpt0
  have hP1a := (hRef1.1 a1).1; have hP2a := (hRef1.1 a2).1
  have hP1b := (hRef2.1 b1).1; have hP2b := (hRef2.1 b2).1
  have hpt0_dov := hWovSub hpt0
  have hpt0_dtgt1 : (pt0.1, (1 : ℂ)) ∈ h4ModTgtAtV1 O1' O2' h' 0 a1 b1 := by
    have h1 := hWovc pt0 hpt0
    have h2 := hWovSub (h1.2 pt0.2⁻¹ (inv_ne_zero h1.1))
    rw [inv_mul_cancel₀ h1.1] at h2; exact h2.2.1
  set pt2 := p1p1Coord (O2'.modPatch b1) (O2'.modPatch b2) pt0.1
  have hpt2_dtgt2 : (pt2, (1 : ℂ)) ∈ h4ModTgtAtV1 O1' O2' h' 0 a2 b2 := by
    have h1 := hWovc pt0 hpt0
    have h2 := hWovSub (h1.2 pt0.2⁻¹ (inv_ne_zero h1.1))
    rw [inv_mul_cancel₀ h1.1] at h2; exact h2.2.2
  rcases hGlM.choose_spec.choose_spec.choose_spec.2.1 a1 b1 pt0.1 hpt0_dtgt1 with ⟨P1, hP1i, hP1j, hP1c⟩
  rcases hGlM.choose_spec.choose_spec.choose_spec.2.1 a2 b2 pt2 hpt2_dtgt2 with ⟨P2, hP2i, hP2j, hP2c⟩
  -- Shrink conic open neighborhoods around pt0, pt2, q1 = P1.P.angle pt0, q2 = P2.P.angle pt2!
  set q0H : H3ModQ := ![pt0.1.1, pt0.1.2]
  set q2H : H3ModQ := ![pt2.1, pt2.2]
  have hq0Win : q0H ∈ P1.window := by rw [H4RootedPhysicalSliceWindowV1.window, hP1c]; exact Metric.mem_ball_self P1.positive_radius
  have hq2Win : q2H ∈ P2.window := by rw [H4RootedPhysicalSliceWindowV1.window, hP2c]; exact Metric.mem_ball_self P2.positive_radius
  have hSame2 : P1P1Same (O2'.modPatch P1.P.j).1 (O2'.modPatch P1.P.j).2 (q0H 0, q0H 1)
      (O2'.modPatch P2.P.j).1 (O2'.modPatch P2.P.j).2 (q2H 0, q2H 1) := by
    rw [hP1j, hP2j]; simpa [q0H, q2H, pt2] using h4hb_p1p1Same_coord hpt0_dov.1.2.1 hpt0_dov.1.2.2.1
  let Ns : Set H3ModQ := {w : H3ModQ | ((w 0, w 1), (1 : ℂ)) ∈ Ws}
  let Nt : Set H3ModQ := {w : H3ModQ | ((w 0, w 1), (1 : ℂ)) ∈ Wov}
  have hNso : IsOpen Ns := hWso.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hNto : IsOpen Nt := hWovo.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hq0Nt : q0H ∈ Nt := by
    have h1 := hWovc pt0 hpt0
    simpa [Nt, q0H, inv_mul_cancel₀ h1.1] using h1.2 pt0.2⁻¹ (inv_ne_zero h1.1)
  have hq2Ns : P2.P.angle q2H ∈ Ns := by
    have hMp2 := (P2.P.spec.2.2.2.2.2.2.2.1 q2H (P2.in_parent hq2Win)).2.2
    rw [hP2i, hP2j, hB'] at hMp2
    have hMp1 := (P1.P.spec.2.2.2.2.2.2.2.1 q0H (P1.in_parent hq0Win)).2.2
    rw [hP1i, hP1j, hB'] at hMp1
    have hSky1'At : IsSkyAt O1'.OY O1'.phiY O1'.alphaY O1'.cY O1'.Q 0 :=
      (hSky1'.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky1'.choose_spec.1)).1
    have hSky2'At : IsSkyAt O2'.OY O2'.phiY O2'.alphaY O2'.cY O2'.Q x2 :=
      (hSky2'.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2'.choose_spec.1)).1
    have hS2' := hSky2'At.1 _ _ pt0.1 _ _ pt2 (h4hb_p1p1Same_coord hpt0_dov.1.2.1 hpt0_dov.1.2.2.1)
    have hMp1' : AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f
        (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 (P1.P.angle q0H 0, P1.P.angle q0H 1))
        (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt0.1) := by simpa [q0H] using hMp1
    have hMp2' : AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f
        (O1'.Q 0 (O1'.modPatch a2).1 (O1'.modPatch a2).2 (P2.P.angle q2H 0, P2.P.angle q2H 1))
        (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt0.1) :=
      h4hb_mapsTo_congr hAt1' hAt2'
        (h4hb_same_refl hAt1' ((hAt1'.2.1 _ _).2 hMp2.choose_spec.1.1))
        (h4hb_same_symm hAt2' hS2') (by simpa [q2H] using hMp2)
    have hInv1 := hArr'.2.2.2.2.2.2.2.2.1 _ _ hMp1'
    have hInv2 := hArr'.2.2.2.2.2.2.2.2.1 _ _ hMp2'
    have hSame1' : AtlasSame O1'.OY O1'.phiY
        (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 (P1.P.angle q0H 0, P1.P.angle q0H 1))
        (O1'.Q 0 (O1'.modPatch a2).1 (O1'.modPatch a2).2 (P2.P.angle q2H 0, P2.P.angle q2H 1)) := by
      rcases hInv1 with ⟨p1, hp1s, hp1V, hp1f⟩
      have h2 := h4hb_mapsTo_eval hAt1' hArr'.2.2.2.2.2.2.2.1.1 hp1V
        (h4hb_mapsTo_congr hAt2' hAt1' hp1s
          (h4hb_same_refl hAt1' ((hAt1'.2.1 _ _).2 (h4hb_same_symm hAt1' hInv2.choose_spec.2.2).1)) hInv2)
      exact h4hb_same_trans hAt1' (h4hb_same_symm hAt1' hp1f) h2
    have hP1eq := h4hb_p1p1Same_eq_coord (hSky1'At.2.1.1 _ _ _ _ _ _ hSame1')
    have hw := hWmap pt0 hpt0 (P1.P.angle q0H 0, P1.P.angle q0H 1) hMp1'
    have h1 := hWsc _ hw
    have h2 := h1.2 pt0.2⁻¹ (inv_ne_zero h1.1)
    rw [inv_mul_cancel₀ h1.1, ← hP1eq.2.2] at h2; exact h2
  rcases hGlM.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2 P1 P2 q0H hq0Win q2H hq2Win
    hSame2 Ns Nt hNso hNto hq2Ns hq0Nt with
    ⟨Bs1, Bs2, Bt, Bt2, Us1, Us2, Ut, Ut2, hBs1o, hBs2o, hBto, hBt2o, hLs1, hLs2, hLt, hLt2,
     _, _, hq0Wt, _, hBs1P, hBs2P, hBtP, hBt2P, hBs2Ns, hBtNt, hOv1, hOv2, hM1, hMi1, hM2, hMi2, hAnT, _⟩
  rw [hP1i] at hLs1; rw [hP2i] at hLs2
  rw [hP1j, hB'] at hLt; rw [hP2j, hB'] at hLt2
  rw [hP1i, hP2i] at hOv1; rw [hP1j, hP2j, hB'] at hOv2
  rw [hP1i, hP2i, hP1j, hP2j] at hAnT
  let Ws1 := h1SymbolCone Bs1; let Ws2 := h1SymbolCone Bs2
  let Wt := h1SymbolCone Bt; let Wt2 := h1SymbolCone Bt2
  have hWs2Sub : Ws2 ⊆ Ws := fun pt hpt => by
    have h1 : ((pt.1.1, pt.1.2), (1 : ℂ)) ∈ Ws := hBs2Ns hpt.1
    have h2 := (hWsc _ h1).2 pt.2 hpt.2; simpa using h2
  have hWtSub : Wt ⊆ Wov := fun pt hpt => by
    have h1 : ((pt.1.1, pt.1.2), (1 : ℂ)) ∈ Wov := hBtNt hpt.1
    have h2 := (hWovc _ h1).2 pt.2 hpt.2; simpa using h2
  have hpt0Wt : pt0 ∈ Wt := ⟨hq0Wt.1, (hWovc pt0 hpt0).1⟩
  have hPair1 : OpCompModPair O1' O2' h' a1 b1 Ws1 Wt := by
    refine ⟨h4hb_cone_open hBs1o, fun pt hpt => ⟨hpt.2, fun c0 hc0 => ⟨hpt.1, mul_ne_zero hc0 hpt.2⟩⟩,
      fun pt hpt => by
        have h := P1.P.spec.2.2.2.1 ⟨hBs1P hpt.1, hpt.2⟩
        rw [hP1i, hP1j] at h; exact h,
      h4hb_cone_open hBto, fun pt hpt => ⟨hpt.2, fun c0 hc0 => ⟨hpt.1, mul_ne_zero hc0 hpt.2⟩⟩,
      fun pt hpt => (hWovSub (hWtSub hpt)).2.1,
      fun pt hpt => by
        have h := (P1.P.spec.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (P1.in_parent (hBtP hpt.1))).2.2
        rw [hP1i, hP1j] at h
        exact ⟨(P1.P.angle ![pt.1.1, pt.1.2] 0, P1.P.angle ![pt.1.1, pt.1.2] 1),
          ⟨by simpa [h4hb_fin2_eta] using hM1 hpt.1, hpt.2⟩, h⟩⟩
  have hPair2 : OpCompModPair O1' O2' h' a2 b2 Ws2 Wt2 := by
    refine ⟨h4hb_cone_open hBs2o, fun pt hpt => ⟨hpt.2, fun c0 hc0 => ⟨hpt.1, mul_ne_zero hc0 hpt.2⟩⟩,
      fun pt hpt => (hWsSub (hWs2Sub hpt)).1,
      h4hb_cone_open hBt2o, fun pt hpt => ⟨hpt.2, fun c0 hc0 => ⟨hpt.1, mul_ne_zero hc0 hpt.2⟩⟩,
      fun pt hpt => by
        have h := P2.P.spec.2.2.2.2.1 ⟨P2.in_parent (hBt2P hpt.1), hpt.2⟩
        rw [hP2i, hP2j] at h; exact h,
      fun pt hpt => by
        have h := (P2.P.spec.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (P2.in_parent (hBt2P hpt.1))).2.2
        rw [hP2i, hP2j] at h
        exact ⟨(P2.P.angle ![pt.1.1, pt.1.2] 0, P2.P.angle ![pt.1.1, pt.1.2] 1),
          ⟨by simpa [h4hb_fin2_eta] using hM2 hpt.1, hpt.2⟩, h⟩⟩
  have hv2 : opModIsAnalytic d Ws2 v := h4hb_modAn_mono (h4hb_cone_open hBs2o) hWs2Sub hv
  have hTau1_eq : opModEqOn Ws1 (O1'.tauMod 0 a1 a2 v) (O1.tauMod 0 (ref1 a1) (ref1 a2) v) :=
    hNear1.self_of_nhds.2.2.2.2.1 a1 a2 Ws2 Ws1 d v hOv1 hv2
  have hTau1_an' : opModIsAnalytic d Ws1 (O1'.tauMod 0 a1 a2 v) := (hMod1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 Ws2 Ws1 hOv1).2.2.2 d v hv2
  have hOv1_c : OpModOvPair O1 0 (ref1 a1) (ref1 a2) Ws2 Ws1 := by
    have hSubOv : ∀ u1 u2, opModDomOv O1' 0 u1 u2 ⊆ opModDomOv O1 0 (ref1 u1) (ref1 u2) := fun u1 u2 pt hpt => by
      have hS1 := (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch u1).1 (O1'.modPatch u1).2 pt.1).2 u1 hpt.2.2.2.1
      have hS2 := (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch u1).1 (O1'.modPatch u1).2 pt.1).2 u2 hpt.2.2.2.2.1
      have hu1 := (hRef1.1 u1).1; have hu2 := (hRef1.1 u2).1
      refine ⟨hNear1.self_of_nhds.2.2.1 u1 hpt.1, by rw [← hu1, ← hu2]; exact hpt.2.1, by rw [← hu1, ← hu2]; exact hpt.2.2.1,
        by rw [← hu1]; exact (h4hb_same_symm hAt1 hS1.1).1,
        by rw [← hu1]; exact (h4hb_same_symm hAt1 hS2.1).1,
        by rw [← hu1]; have hEq : atlasCoord O1.phiY (O1.Q 0 (O1'.modPatch u1).1 (O1'.modPatch u1).2 pt.1) (ref1 u1) =
            atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch u1).1 (O1'.modPatch u1).2 pt.1) u1 := (h4hb_same_symm hAt1 hS1.1).2
           rw [hEq]; exact (hRef1.2.1 u1 u2).2 hpt.2.2.2.2.2.1,
        by rw [← hu1, ← hu2]; exact hNear1.self_of_nhds.2.2.1 u2 hpt.2.2.2.2.2.2⟩
    exact ⟨hOv1.1, hOv1.2.1, hOv1.2.2.1.trans (hSubOv a2 a1), hOv1.2.2.2.1, hOv1.2.2.2.2.1,
      hOv1.2.2.2.2.2.1.trans (hSubOv a1 a2), by simpa [hP1a, hP2a] using hOv1.2.2.2.2.2.2⟩
  have hTau1_an : opModIsAnalytic d Ws1 (O1.tauMod 0 (ref1 a1) (ref1 a2) v) :=
    (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 a1) (ref1 a2) Ws2 Ws1 hOv1_c).2.2.2 d v hv2
  have hE1 := (hC4' a1 b1 Ws1 Wt hPair1).1 d _ _ hTau1_an' hTau1_an hTau1_eq k pt0 hpt0Wt
  -- Coarse Clause (5) on (Ws2, Wt):
  have hWs2_subC : Ws2 ⊆ opCompModDsrcV2 O1 O2 c.affHom (ref1 a2) (ref2 b2) ∩ opModDomOv O1 0 (ref1 a2) (ref1 a1) :=
    fun pt hpt => ⟨(hModPairSub a2 b2 Ws2 Wt2 hPair2).2.2.1 hpt, hOv1_c.2.2.1 hpt⟩
  have hWt_dovC : Wt ⊆ opCompModDovV2 O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) := fun pt hpt => by
    have hd' := hWovSub (hWtSub hpt)
    have hDt1C := (hModPairSub a1 b1 Ws1 Wt hPair1).2.2.2.2.2.1 hpt
    have hDt2C := (hModPairSub a2 b2 Ws2 Wt2 hPair2).2.2.2.2.2.1 (hOv2.2.2.2.2.2.2 pt hpt)
    have hIn1' : AtlasInChart O2'.OY (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt.1) b1 := by
      dsimp only [x2]; rw [← hB']; exact hd'.1.1.2.1
    have hIn2' : AtlasInChart O2'.OY (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt.1) b2 := by
      dsimp only [x2]; rw [← hB']; exact hd'.1.2.2.2.1
    have hS21 := (hNear2.self_of_nhds.1 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt.1).2 b1 hIn1'
    have hS22 := (hNear2.self_of_nhds.1 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt.1).2 b2 hIn2'
    have hEq21 : atlasCoord O2.phiY (O2.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt.1) (ref2 b1) =
        atlasCoord O2'.phiY (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt.1) b1 :=
      (h4hb_same_symm hAt2 hS21.1).2
    refine ⟨⟨hDt1C.1, by simpa [hP1b, hP2b] using hd'.1.2.1,
      by simpa [hP1b, hP2b] using hd'.1.2.2.1,
      by rw [← hP1b]; exact (h4hb_same_symm hAt2 hS22.1).1,
      by simpa [hP1b, hP2b] using hDt2C.1,
      by rw [← hP1b, hEq21]; exact (hDovSub a1 a2 b1 b2 _ (by dsimp only [x2]; rw [← hB']; exact hd'.1.2.2.2.2.2)).1⟩,
      hDt1C, by simpa [hP1b, hP2b] using hDt2C⟩
  have hMapC : ∀ pt' ∈ Wt, ∀ q1 : ℂ × ℂ,
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
        (O1.Q 0 (O1.modPatch (ref1 a1)).1 (O1.modPatch (ref1 a1)).2 q1)
        (O2.Q x2 (O2.modPatch (ref2 b1)).1 (O2.modPatch (ref2 b1)).2 pt'.1) →
      (p1p1Coord (O1.modPatch (ref1 a1)) (O1.modPatch (ref1 a2)) q1, pt'.2) ∈ Ws2 := by
    intro pt' hpt' q1 hMpC
    rcases hPair1.2.2.2.2.2.2 pt' hpt' with ⟨q1', hq1'Ws1, hMp1'⟩
    have hMp1C : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
        (O1.Q 0 (O1.modPatch (ref1 a1)).1 (O1.modPatch (ref1 a1)).2 q1')
        (O2.Q x2 (O2.modPatch (ref2 b1)).1 (O2.modPatch (ref2 b1)).2 pt'.1) := by
      rcases (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1').1 with ⟨a0, ha0, hSa0⟩
      rcases (hNear2.self_of_nhds.1 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt'.1).1 with ⟨b0, hb0, hSb0⟩
      rw [← hP1a, ← hP1b]
      rw [hB'] at hMp1'
      exact h4hb_mapsTo_congr hAt1 hAt2 hSa0 hSb0
        (hMapsProj _ _ (h4hb_mapsTo_congr hAt1' hAt2' (h4hb_in_same_coord ha0) (h4hb_in_same_coord hb0) hMp1'))
    have hInvC := hc.1.2.2.2.2.2.2.2.2.1 _ _ hMpC
    have hInvC' := hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp1C
    rcases hInvC with ⟨p0, hp0s, hp0V, hp0f⟩
    have hSameQ := h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hp0f)
      (h4hb_mapsTo_eval hAt1 hc.1.2.2.2.2.2.2.2.1.1 hp0V
        (h4hb_mapsTo_congr hAt2 hAt1 hp0s (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 (h4hb_same_symm hAt1 hInvC'.choose_spec.2.2).1)) hInvC'))
    have hqEq : q1 = q1' := by
      have hP := hSky1At.2.1.1 _ _ q1 _ _ q1' hSameQ
      rcases hP.1 with ⟨_, h1⟩ | ⟨h, _, _⟩
      · rcases hP.2 with ⟨_, h2⟩ | ⟨h, _, _⟩
        · exact Prod.ext h1 h2
        · exact (h rfl).elim
      · exact (h rfl).elim
    rw [hqEq, ← hP1a, ← hP2a]; exact hOv1.2.2.2.2.2.2 (q1', pt'.2) hq1'Ws1
  have hE2 := hc.2.2.2.2.2.2.2.2.1 (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) Ws2 Wt
    ⟨h4hb_cone_open hBs2o, fun pt hpt => ⟨hpt.2, fun c0 hc0 => ⟨hpt.1, mul_ne_zero hc0 hpt.2⟩⟩⟩ hWs2_subC
    ⟨h4hb_cone_open hBto, fun pt hpt => ⟨hpt.2, fun c0 hc0 => ⟨hpt.1, mul_ne_zero hc0 hpt.2⟩⟩⟩ hWt_dovC
    hMapC d v hv2 k pt0 hpt0Wt
  have hFv2_an : opModIsAnalytic d Wt2 (c'.FMod a2 b2 v) := (hC4' a2 b2 Ws2 Wt2 hPair2).2.2.2 d v hv2
  have hTau2_eq : opModEqOn Wt (O2'.tauMod x2 b1 b2 (c'.FMod a2 b2 v)) (O2.tauMod x2 (ref2 b1) (ref2 b2) (c'.FMod a2 b2 v)) :=
    hNear2.self_of_nhds.2.2.2.2.1 b1 b2 Wt2 Wt d (c'.FMod a2 b2 v) hOv2 hFv2_an
  have hTau2_an' : opModIsAnalytic d Wt (O2'.tauMod x2 b1 b2 (c'.FMod a2 b2 v)) :=
    (hMod2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b1 b2 Wt2 Wt hOv2).2.2.2 d _ hFv2_an
  have hOv2_c : OpModOvPair O2 x2 (ref2 b1) (ref2 b2) Wt2 Wt := by
    have hSubOv : ∀ u1 u2, opModDomOv O2' x2 u1 u2 ⊆ opModDomOv O2 x2 (ref2 u1) (ref2 u2) := fun u1 u2 pt hpt => by
      have hS1 := (hNear2.self_of_nhds.1 (O2'.modPatch u1).1 (O2'.modPatch u1).2 pt.1).2 u1 hpt.2.2.2.1
      have hS2 := (hNear2.self_of_nhds.1 (O2'.modPatch u1).1 (O2'.modPatch u1).2 pt.1).2 u2 hpt.2.2.2.2.1
      have hu1 := (hRef2.1 u1).1; have hu2 := (hRef2.1 u2).1
      refine ⟨hNear2.self_of_nhds.2.2.1 u1 hpt.1, by rw [← hu1, ← hu2]; exact hpt.2.1, by rw [← hu1, ← hu2]; exact hpt.2.2.1,
        by rw [← hu1]; exact (h4hb_same_symm hAt2 hS1.1).1,
        by rw [← hu1]; exact (h4hb_same_symm hAt2 hS2.1).1,
        by rw [← hu1]; have hEq : atlasCoord O2.phiY (O2.Q x2 (O2'.modPatch u1).1 (O2'.modPatch u1).2 pt.1) (ref2 u1) =
            atlasCoord O2'.phiY (O2'.Q x2 (O2'.modPatch u1).1 (O2'.modPatch u1).2 pt.1) u1 := (h4hb_same_symm hAt2 hS1.1).2
           rw [hEq]; exact (hRef2.2.1 u1 u2).2 hpt.2.2.2.2.2.1,
        by rw [← hu1, ← hu2]; exact hNear2.self_of_nhds.2.2.1 u2 hpt.2.2.2.2.2.2⟩
    exact ⟨hOv2.1, hOv2.2.1, hOv2.2.2.1.trans (hSubOv b2 b1), hOv2.2.2.2.1, hOv2.2.2.2.2.1,
      hOv2.2.2.2.2.2.1.trans (hSubOv b1 b2), by simpa [hP1b, hP2b] using hOv2.2.2.2.2.2.2⟩
  have hTau2_an : opModIsAnalytic d Wt (O2.tauMod x2 (ref2 b1) (ref2 b2) (c'.FMod a2 b2 v)) :=
    (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref2 b1) (ref2 b2) Wt2 Wt hOv2_c).2.2.2 d _ hFv2_an
  have hE3 := hNear2.self_of_nhds.2.2.2.1 b1 Ut Wt 0 d (c'.TOp a1 a2 b1 b2)
    (O2'.tauMod x2 b1 b2 (c'.FMod a2 b2 v)) hLt hAnT hTau2_an' k pt0 hpt0Wt
  have hE4 := hMod2.2.2.2.2.1 (ref2 b1) Ut Wt 0 d (c'.TOp a1 a2 b1 b2) (c'.TOp a1 a2 b1 b2)
    _ _ (hLiftSub2 b1 Ut Wt hLt) hAnT hAnT hTau2_an' hTau2_an (fun _ _ _ => rfl) hTau2_eq k pt0 hpt0Wt
  rw [hE1, hE2, ← hE4, ← hE3]


/-! ### 4. Main Proof (Helper 1D2b-a2a) -/

theorem S_h_4c2c_refinement_op_module_descent_v1_v1 :
    T_h_4c2c_refinement_op_module_descent_v1 :=
  ⟨fun hO1 hO2 hO1p hO2p hRef1 hRef2 hc hG hU hArr hDtgt hDov hC1 =>
      h4hb_restrict_C2 hO1 hO2 hO1p hO2p hRef1 hRef2 hc hG hU hArr hDtgt hDov hC1,
   fun hO1 hO2 hO1p hO2p hRef1 hRef2 hSubSrc hc hV2 hG hU hArr hD3 hC1 =>
      h4hb_restrict_C3 hO1 hO2 hO1p hO2p hRef1 hRef2 hSubSrc hc hV2 hG hU hArr hD3 hC1,
   fun hO1 hO2 hO1p hO2p hRef1 hRef2 hSky1 hSky1p hSky2p hNear1 hNear2 hc hB hMaps hArr hDov hModP hLift2 hGlM hC4 =>
      h4hb_restrict_C5 hO1 hO2 hO1p hO2p hRef1 hRef2 hSky1 hSky1p hSky2p hNear1 hNear2 hc hB hMaps hArr hDov hModP hLift2 hGlM hC4⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
