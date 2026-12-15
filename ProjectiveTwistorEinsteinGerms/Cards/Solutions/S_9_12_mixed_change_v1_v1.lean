module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_change_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix Classical

-- Local geometry from the common refinement and actual transfer domain proofs.
-- The mixed comparison identities themselves will be used via the H.4 theorem.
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

private lemma h4hb_localSky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4hb_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩
  rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h4hb_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩
  rcases h4hb_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o)
      (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o,
    fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩,
    fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma h4hb_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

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

private lemma h4hb_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4hb_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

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

private lemma p1p1Same_symm {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    P1P1Same c d w a b z :=
  ⟨h.1.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
     (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩),
   h.2.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
     (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩)⟩

private lemma p1p1Same_trans {a b c d e f : Bool} {z w u : ℂ × ℂ}
    (h1 : P1P1Same a b z c d w) (h2 : P1P1Same c d w e f u) : P1P1Same a b z e f u := by
  refine ⟨?_, ?_⟩
  · rcases h1.1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;> rcases h2.1 with ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩
    · exact Or.inl ⟨h1a.trans h2a, h1b.trans h2b⟩
    · exact Or.inr ⟨h1a ▸ h2a, h1b ▸ h2b, h1b ▸ h2c⟩
    · exact Or.inr ⟨h2a ▸ h1a, h1b, h2b ▸ h1c⟩
    · exact Or.inl ⟨by cases a <;> cases c <;> cases e <;> simp_all, by rw [h2c, h1c, inv_inv]⟩
  · rcases h1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;> rcases h2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩
    · exact Or.inl ⟨h1a.trans h2a, h1b.trans h2b⟩
    · exact Or.inr ⟨h1a ▸ h2a, h1b ▸ h2b, h1b ▸ h2c⟩
    · exact Or.inr ⟨h2a ▸ h1a, h1b, h2b ▸ h1c⟩
    · exact Or.inl ⟨by cases b <;> cases d <;> cases f <;> simp_all, by rw [h2c, h1c, inv_inv]⟩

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

private lemma h4hb_p1p1Coord_contAt {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) q := by
  refine ContinuousAt.prodMk ?_ ?_
  · simp only [p1FactorCoord]
    by_cases h : σ.1 = τ.1
    · simp only [h, ite_true]; exact continuous_fst.continuousAt
    · simp only [h, ite_false]; exact continuous_fst.continuousAt.inv₀ (h1 h)
  · simp only [p1FactorCoord]
    by_cases h : σ.2 = τ.2
    · simp only [h, ite_true]; exact continuous_snd.continuousAt
    · simp only [h, ite_false]; exact continuous_snd.continuousAt.inv₀ (h2 h)

private lemma h4hb_opModOv_of_same {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p1 p2 : (ℂ × ℂ) × ℂ}
    (h1 : p1 ∈ O.modDom x i) (h2 : p2 ∈ O.modDom x j)
    (hSame : P1P1Same (O.modPatch i).1 (O.modPatch i).2 p1.1 (O.modPatch j).1 (O.modPatch j).2 p2.1)
    (ht : p1.2 = p2.2) : p1 ∈ opModDomOv O x i j := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1; have hSkyAt := hData.1; have hAt := h4hb_at hO
  have hEq := h4hb_p1p1Same_eq_coord hSame
  have hIn_i := ((hMod.2.1 i p1.1 p1.2).mp h1).2
  have ht0 := ((hMod.2.1 i p1.1 p1.2).mp h1).1
  have hIn_j2 := ((hMod.2.1 j p2.1 p2.2).mp h2).2
  have hIn_j : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p1.1) j :=
    (h4hb_same_trans hAt (hSkyAt.1 _ _ p1.1 _ _ p2.1 hSame) (h4hb_in_same_coord hIn_j2)).1
  exact ⟨h1, hEq.1, hEq.2.1, hIn_i, hIn_j, (hPh _ _ p1.1 p1.2 ht0).2.1 i j hIn_i hIn_j,
    by rw [← hEq.2.2, ht]; exact h2⟩

private lemma h4hb_opMod3_mk {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {i j k : ι} {pt : (ℂ × ℂ) × ℂ}
    (h12 : pt ∈ opModDomOv O x i j) (h13 : pt ∈ opModDomOv O x i k)
    (h23 : (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j k) :
    pt ∈ opModDom3 O x i j k := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1
  have ht0 := ((hMod.1 i).2 pt h12.1).1
  exact ⟨⟨h12, h13⟩, h13.2.1, h13.2.2.1, h23.2.1, h23.2.2.1, h13.2.2.2.2.1,
    (hPh _ _ pt.1 pt.2 ht0).2.2.1 i j k h12.2.2.2.1 h12.2.2.2.2.1 h13.2.2.2.2.1, h23⟩

private lemma ar_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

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

private theorem openCone {W : Set H3ModQ} (h : IsOpen W) : IsOpen (h1SymbolCone W) :=
  (h.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h2b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h4hb_mod hO; hMod 0 (mem_of_mem_nhds hWn)

private theorem phaseScales {U : Set F1PhasePt} {x : P9Pt} (hc : f1IsConic U)
    (hx : f1ContactToPhase x 1 ∈ U) (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase x t ∈ U := by
  simpa only [← h4hb_c2p_smul, mul_one] using hc _ hx t ht

-- Test the normalized lift at height one and use conicity for every other lift.
private theorem angleParent {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i : ι) (u : ℂ × ℂ)
    {Y : Set F1PhasePt} (yo : IsOpen Y) (yc : f1IsConic Y) (ys : Y ⊆ O.UOp i)
    (hu : (u,1) ∈ O.modDom 0 i) (hy : f1ContactToPhase (h912LegCoordV1 O i u) 1 ∈ Y) :
    ∃ X ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ X' : Set H3ModQ, IsOpen X' → X' ⊆ X →
      OpModDomLiftsInto O 0 i Y (h1SymbolCone X') := by
  let σ := O.modPatch i
  have law := h2b_mod0 hO
  have hchart := ((law.2.1 i u 1).mp hu).2
  obtain ⟨D,hD,hQ⟩ := (h4hb_cal hO).1.2.2.1
  obtain ⟨j,hj⟩ := hQ σ.1 σ.2 (0,u) ⟨mem_of_mem_nhds hD,mem_univ _⟩
  have hol := ar_atlasHolAt_inChart (h4hb_at hO) hj hchart
  let z := (![u.1,u.2] : H3ModQ)
  have cq : Continuous (fun q : H3ModQ => (q 0,q 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have cY : ContinuousAt (fun q : H3ModQ => h912LegCoordV1 O i (q 0,q 1)) z :=
    ContinuousAt.comp (f := fun q : H3ModQ => ((0 : MPt),q 0,q 1)) (x := z)
      hol.2.continuousAt (continuous_const.prodMk cq).continuousAt
  have cL : ContinuousAt (fun q : H3ModQ =>
      f1ContactToPhase (h912LegCoordV1 O i (q 0,q 1)) 1) z :=
    h4hb_c2p_cont.continuousAt.comp (cY.prodMk continuousAt_const)
  let X := {q : H3ModQ | ((q 0,q 1),1) ∈ O.modDom 0 i} ∩
    {q : H3ModQ | f1ContactToPhase (h912LegCoordV1 O i (q 0,q 1)) 1 ∈ Y}
  have hx : X ∈ 𝓝 z :=
    inter_mem ((cq.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((law.1 i).1.mem_nhds hu)) (cL.preimage_mem_nhds (yo.mem_nhds hy))
  refine ⟨X,hx,?_⟩
  intro X' ho hs
  have chart : ∀ p ∈ h1SymbolCone X',
      AtlasInChart O.OY (O.Q 0 σ.1 σ.2 p.1) i :=
    fun p h => ((law.2.1 i p.1 1).mp (hs h.1).1).2
  refine ⟨yo,yc,ys,openCone ho,fun _ h => ⟨h.2,fun _ ht => ⟨h.1,mul_ne_zero ht h.2⟩⟩,
    fun p h => (law.2.1 i _ _).mpr ⟨h.2,chart p h⟩,?_⟩
  exact fun p h => ⟨chart p h,phaseScales yc (hs h.1).2 p.2 h.2⟩

private lemma h4c2c_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hUV : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hUV hq)

private lemma h4c2c_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq),
    hVo, hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
    fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hVU)⟩

private lemma h4c2c_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVU : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), fun q hq => hP.2 q (hVU hq)⟩

private lemma h4c2c_g5IsNormalizedUnitary_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V P :=
  ⟨h4c2c_f1ZIsAnalytic_mono hVo hVc hVU hP.1,
    h4c2c_f1FirstUnitClass_mono hVU hP.2.1,
    h4c2c_f1ZEqOn_mono hVU hP.2.2.1,
    h4c2c_f1ZEqOn_mono hVU hP.2.2.2⟩

-- All marked reads below refer to one fixed pair of ruling coordinates.
private def reads {ι : Type} (O : IndependentOperatorTuple ι)
    (s t : Bool) (z : ℂ × ℂ) (i : ι) (u : ℂ × ℂ) : Prop :=
  P1P1Same s t z (O.modPatch i).1 (O.modPatch i).2 u ∧ (u,1) ∈ O.modDom 0 i

private def pointed (p : P9Pt) (V : Set F1PhasePt) : Prop :=
  IsOpen V ∧ f1IsConic V ∧ f1ContactToPhase p 1 ∈ V

private lemma meet {p : P9Pt} {V W : Set F1PhasePt}
    (v : pointed p V) (w : pointed p W) : pointed p (V ∩ W) :=
  ⟨v.1.inter w.1,fun q h c hc => ⟨v.2.1 q h.1 c hc,w.2.1 q h.2 c hc⟩,v.2.2,w.2.2⟩

section
variable {Λ : ℂ} {ι κ : Type} {O : IndependentOperatorTuple ι}
  {J : IndependentOperatorTuple κ} {r : κ → ι} {s t : Bool} {z : ℂ × ℂ}
  {i j k l : ι} {a : κ} {u v w x : ℂ × ℂ}

private lemma bothReads
    (hu : P1P1Same s t z (O.modPatch i).1 (O.modPatch i).2 u)
    (ha : h912ActualLabelV1 O J r i a u x) :
    reads O s t z i u ∧ reads O s t z (r a) x ∧ reads J s t z a x ∧
    h912LegCoordV1 O (r a) x = h912LegCoordV1 J a x := by
  have hx := p1p1Same_trans hu ha.2.1
  have hm := ha.2.2.2.2.2.2.2.2.2.2.2 1 one_ne_zero
  refine ⟨⟨hu,hm.1.1⟩,⟨hx,hm.2.1.1⟩,⟨?_,hm.2.2.1⟩,ha.2.2.2.2.2.2.1⟩
  rw [ha.1]
  exact hx

private lemma readAt (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) (hv : reads O s t z j v) :
    AtlasSame O.OY O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u)
      (j,h912LegCoordV1 O j v) := by
  have q := (h4hb_cal hO).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _
    (p1p1Same_trans (p1p1Same_symm hu.1) hv.1)
  exact h4hb_same_trans (h4hb_at hO) q ⟨(((h2b_mod0 hO).2.1 j v 1).mp hv.2).2,rfl⟩

private lemma three (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) (hv : reads O s t z j v) (hw : reads O s t z k w) :
    pointed (h912LegCoordV1 O i u) (O.O3Op i j k) := by
  have hs := h4hb_localSky0 hO
  have cov := (hs.choose_spec.2.2.2 0 (mem_of_mem_nhds hs.choose_spec.1)).2.1
  have openC := hO.1.2.2.1 i j k
  exact ⟨openC.1,openC.2.1,(cov _ _ u 1 one_ne_zero).2.2.1 i j k
    (readAt hO hu hu).1 (readAt hO hu hv).1 (readAt hO hu hw).1⟩

private lemma four (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) (hv : reads O s t z j v)
    (hw : reads O s t z k w) (hx : reads O s t z l x) :
    pointed (h912LegCoordV1 O i u) (O.O4Op i j k l) := by
  have hs := h4hb_localSky0 hO
  have cov := (hs.choose_spec.2.2.2 0 (mem_of_mem_nhds hs.choose_spec.1)).2.1
  have openC := hO.1.2.2.2.1 i j k l
  exact ⟨openC.1,openC.2.1,(cov _ _ u 1 one_ne_zero).2.2.2 i j k l
    (readAt hO hu hu).1 (readAt hO hu hv).1 (readAt hO hu hw).1 (readAt hO hu hx).1⟩

-- Pull a prescribed testing cone back through the actual contact edge.
-- Its height changes by the inverse contact multiplier, never by zero.
private lemma cut (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) (hv : reads O s t z j v)
    {D V : Set F1PhasePt} (hd : pointed (h912LegCoordV1 O i u) D)
    (ht : pointed (h912LegCoordV1 O j v) V) :
    ∃ W, pointed (h912LegCoordV1 O i u) W ∧ W ⊆ D ∧
      MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) W V := by
  let θ := f1ContactSymplect (O.phiY i j) (O.cY i j)
  let Y := h912LegCoordV1 O i u
  have q := h4hb_same_trans (h4hb_at hO)
    (h4hb_same_symm (h4hb_at hO) (readAt hO hu hu)) (readAt hO hu hv)
  have nz : O.cY i j Y ≠ 0 := h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) q.1
  have e : O.phiY i j Y = h912LegCoordV1 O j v := q.2
  have p : f1ContactToPhase Y 1 ∈ O.OOp i j :=
    (hO.1.2.2.1 i j j).2.2.1 (three hO hu hv hv).2.2
  have mem : θ (f1ContactToPhase Y 1) ∈ V := by
    unfold θ f1ContactSymplect
    rw [h4hb_recovers _ one_ne_zero,e]
    exact phaseScales ht.2.1 ht.2.2 _ (mul_ne_zero (inv_ne_zero nz) one_ne_zero)
  let Z := O.OOp i j ∩ θ ⁻¹' V
  have hz : pointed Y Z := by
    refine ⟨(h4hb_symp_contOn hO i j).isOpen_inter_preimage (hO.1.2.1 i j).1 ht.1,
      ?_,p,mem⟩
    intro u' h c hc
    refine ⟨(hO.1.2.1 i j).2.1 _ h.1 c hc,?_⟩
    change f1ContactSymplect (O.phiY i j) (O.cY i j) (u'.1,c • u'.2) ∈ V
    rw [h4hb_symp_smul _ _ hc]
    exact ht.2.1 _ h.2 c hc
  exact ⟨D ∩ Z,meet hd hz,inter_subset_left,fun _ h => h.2.2⟩

private lemma changeNear (hu : reads O s t z i u) (hv : reads O s t z j v) :
    Tendsto (p1p1Coord (O.modPatch i) (O.modPatch j)) (𝓝 u) (𝓝 v) := by
  obtain ⟨e,f,g⟩ := h4hb_p1p1Same_eq_coord (p1p1Same_trans (p1p1Same_symm hu.1) hv.1)
  rw [g]
  exact h4hb_p1p1Coord_contAt e f

private lemma modNear (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) :
    ∀ᶠ q in 𝓝 u, ∀ d : ℂ, d ≠ 0 → (q,d) ∈ O.modDom 0 i := by
  have h := (h2b_mod0 hO).1 i
  have he : ∀ᶠ q in 𝓝 u, (q,(1 : ℂ)) ∈ O.modDom 0 i :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (h.1.mem_nhds hu.2)
  filter_upwards [he] with q hq d hd
  simpa only [mul_one] using (h.2 _ hq).2 d hd

private lemma pairNear (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) (hv : reads O s t z j v) :
    ∀ᶠ q in 𝓝 u, ∀ d : ℂ, d ≠ 0 → (q,d) ∈ opModDomOv O 0 i j := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  have h := h4hb_p1p1Same_eq_coord (p1p1Same_trans (p1p1Same_symm hu.1) hv.1)
  have e : ∀ᶠ q in 𝓝 u, σ.1 ≠ τ.1 → q.1 ≠ 0 := by
    by_cases he : σ.1 = τ.1
    · exact Eventually.of_forall fun _ hc => (hc he).elim
    · exact Filter.Eventually.mono (continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (h.1 he))) fun _ hw _ => hw
  have f : ∀ᶠ q in 𝓝 u, σ.2 ≠ τ.2 → q.2 ≠ 0 := by
    by_cases he : σ.2 = τ.2
    · exact Eventually.of_forall fun _ hc => (hc he).elim
    · exact Filter.Eventually.mono (continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (h.2.1 he))) fun _ hw _ => hw
  filter_upwards [e,f,modNear hO hu,(changeNear hu hv).eventually (modNear hO hv)]
    with q h1 h2 hi hj d hd
  exact h4hb_opModOv_of_same hO (h4hb_localSky0 hO) (hi d hd) (hj d hd)
    (h4hb_p1p1Same_coord (σ := σ) (τ := τ) (q := q) h1 h2) rfl

private lemma tripleNear (hO : IsIndependentOperatorObjectV2 Λ O)
    (hu : reads O s t z i u) (hv : reads O s t z j v) (hw : reads O s t z k w) :
    ∀ᶠ q in 𝓝 u, ∀ d : ℂ, d ≠ 0 → (q,d) ∈ opModDom3 O 0 i j k := by
  filter_upwards [pairNear hO hu hv,pairNear hO hu hw,
    (changeNear hu hv).eventually (pairNear hO hv hw)] with q e f g d hd
  exact h4hb_opMod3_mk (h4hb_localSky0 hO) (e d hd) (f d hd) (g d hd)

private lemma pickCone {P : (ℂ × ℂ) × ℂ → Prop}
    {U : Set H3ModQ} (hU : U ∈ 𝓝 (![u.1,u.2] : H3ModQ))
    (hp : ∀ᶠ q in 𝓝 u, ∀ d : ℂ, d ≠ 0 → P (q,d)) :
    ∃ X : Set H3ModQ, IsOpen X ∧ (![u.1,u.2] : H3ModQ) ∈ X ∧ X ⊆ U ∧
      ∀ p ∈ h1SymbolCone X, P p := by
  have hc : Continuous (fun q : H3ModQ => (q 0,q 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  let D := {w : ℂ × ℂ | ∀ d : ℂ, d ≠ 0 → P (w,d)}
  have hd : D ∈ 𝓝 u := hp
  have he : (fun q : H3ModQ => (q 0,q 1)) ⁻¹' D ∈ 𝓝 (![u.1,u.2] : H3ModQ) :=
    hc.continuousAt.preimage_mem_nhds hd
  obtain ⟨X,hX,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU he)
  exact ⟨X,ho,hx,fun _ h => (hX h).1,fun p h => (hX h.1).2 p.2 h.2⟩

private lemma toCone {X : Set H3ModQ}
    (hu : reads O s t z i u) (hv : reads O s t z j v)
    (hX : X ∈ 𝓝 (![v.1,v.2] : H3ModQ)) :
    ∀ᶠ q in 𝓝 u, ∀ d : ℂ, d ≠ 0 →
      (p1p1Coord (O.modPatch i) (O.modPatch j) q,d) ∈ h1SymbolCone X := by
  have hc : Continuous (fun y : ℂ × ℂ => (![y.1,y.2] : H3ModQ)) := by
    refine continuous_pi fun n => ?_
    fin_cases n
    · exact continuous_fst
    · exact continuous_snd
  have e : ∀ᶠ q in 𝓝 u,
      let r := p1p1Coord (O.modPatch i) (O.modPatch j) q
      (![r.1,r.2] : H3ModQ) ∈ X :=
    (changeNear hu hv).eventually (hc.continuousAt.preimage_mem_nhds hX)
  exact Filter.Eventually.mono e fun _ h _ hd => ⟨h,hd⟩

end

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
/-- Pull back the two requested test domains in order. The old fourfold
intersections and the refined triple are imposed before choosing angular
neighbourhoods. Apply H.4 to these actual, nonempty tests. -/
theorem S_9_12_mixed_change_v1_v1
    (anchor : T_h_4c2c_common_refinement_cover_and_anchor_v1) :
    T_9_12_mixed_change_v1 := by
  intro Λ ι κ _ O J r hO hJ ref s t z i j k a b c u v w x y h hi hj hk ha hb hc
    A B C Θ Ψ R S T V M₀ N₀ vo vc vs vp mo mc mp no nc np
  obtain ⟨iu,ax,ja,ex⟩ := bothReads hi ha
  obtain ⟨jv,by',jb,ey⟩ := bothReads hj hb
  obtain ⟨kw,ch,jc,_⟩ := bothReads hk hc
  have initN : pointed (h912LegCoordV1 O B y) (N₀ ∩ J.UOp b) := by
    unfold B
    rw [ey]
    exact meet ⟨no,nc,np⟩ ⟨(hJ.1.1 b).1,(hJ.1.1 b).2,(h2b_mod0 hJ).2.2.1 b _ jb.2⟩
  have initM : pointed (h912LegCoordV1 O A x) (M₀ ∩ J.O3Op a b c) := by
    unfold A
    rw [ex]
    exact meet ⟨mo,mc,mp⟩ (three hJ ja jb jc)
  have n3 := meet (three hO by' jv kw) (three hO by' ch kw)
  have m4 := meet (meet (four hO ax iu jv kw) (four hO ax by' jv kw))
    (four hO ax by' ch kw)
  obtain ⟨N,n,ns,nv⟩ := cut hO by' jv (meet initN n3) (V := V) ⟨vo,vc,vp⟩
  obtain ⟨M,m,ms,mn⟩ := cut hO ax by' (meet initM m4) n
  have mJ : M ⊆ J.O3Op a b c := fun _ q => (ms q).1.2
  have mab : M ⊆ J.OOp a b := mJ.trans (hJ.1.2.2.1 a b c).2.2.1
  have mU : M ⊆ J.UOp a := mab.trans (hJ.1.2.1 a b).2.2
  have nU : N ⊆ J.UOp b := fun _ q => (ns q).1.2
  have mR : M ⊆ O.O3Op A i j ∩ O.O3Op A B j := fun _ q =>
    ⟨(hO.1.2.2.2.1 A i j k).2.2.1 (ms q).2.1.1,
     (hO.1.2.2.2.1 A B j k).2.2.1 (ms q).2.1.2⟩
  have mT : M ⊆ O.O3Op A i k ∩ O.O3Op A C k := fun _ q =>
    ⟨(hO.1.2.2.2.1 A i j k).2.2.2.2 (ms q).2.1.1,
     (hO.1.2.2.2.1 A B C k).2.2.2.1 (ms q).2.2⟩
  have nS : N ⊆ O.O3Op B j k ∩ O.O3Op B C k := fun _ q => (ns q).2
  have eΨ : EqOn Ψ (Θ A B) M := by
    intro q hq
    have e := ref.2.2.2.2.2.2.1 a b _ ((h4hb_oop hJ a b).1 (mab hq))
    simp only [Ψ,Θ,f1ContactSymplect,e.1,e.2.1,A,B]
  have mJp : pointed (h912LegCoordV1 J a x) M := ex ▸ m
  have nJp : pointed (h912LegCoordV1 J b y) N := ey ▸ n
  have law := anchor.1 hO A B C i j k
  have normR : g5IsNormalizedUnitary M R :=
    h4c2c_g5IsNormalizedUnitary_mono m.1 m.2.1 mR law.1
  have normS : g5IsNormalizedUnitary N S :=
    h4c2c_g5IsNormalizedUnitary_mono n.1 n.2.1 nS (anchor.1 hO B C C j k k).1
  have normT : g5IsNormalizedUnitary M T :=
    h4c2c_g5IsNormalizedUnitary_mono m.1 m.2.1 mT (anchor.1 hO A C C i k k).1
  refine ⟨M,N,m.1,m.2.1,fun _ q => (ms q).1.1,mJ,n.1,n.2.1,fun _ q => (ns q).1.1,nU,
    fun d hd => ⟨phaseScales m.2.1 mJp.2.2 d hd,phaseScales n.2.1 nJp.2.2 d hd⟩,
    mR,fun _ q => (ms q).2,nS,mn,nv,eΨ,normR,normS,normT,?_,
    fun d q hq => law.2.2 d q (ms hq).2,
    fun d q hq => ref.2.2.2.2.2.2.2.2.2.2.1 a b c d q (mJ hq),?_,?_⟩
  · intro V' M' v'o v'c v's m'o m'c m's map
    exact law.2.1 V' M' v'o v'c (v's.trans vs) m'o m'c (m's.trans mR) map
  · intro d P hp
    exact ref.2.2.2.2.2.2.2.2.2.1 a b N M d P n.1 n.2.1 nU m.1 m.2.1 mab
      (fun q hq => by change Ψ q ∈ N; rw [eΨ hq]; exact mn hq) hp
  intro X₀ hX₀ L₀ hL₀
  obtain ⟨X₁,hX₁,liftX⟩ := angleParent hO j v vo vc vs jv.2 vp
  obtain ⟨L₁,hL₁,liftL⟩ := angleParent hO A x m.1 m.2.1 (mU.trans (ref.1 a).2.2) ax.2 m.2.2
  obtain ⟨L₂,hL₂,liftJ⟩ := angleParent hJ a x m.1 m.2.1 mU ja.2 mJp.2.2
  let src := opModDomOv O 0 j i ∩ opModDomOv O 0 j B ∩ opModDomOv O 0 j A
  have se : ∀ᶠ q in 𝓝 v, ∀ d : ℂ, d ≠ 0 → (q,d) ∈ src := by
    filter_upwards [pairNear hO jv iu,pairNear hO jv by',pairNear hO jv ax]
      with q f g e d hd
    exact ⟨⟨f d hd,g d hd⟩,e d hd⟩
  obtain ⟨X,xo,xp,xs,xm⟩ := pickCone (u := v) (P := fun p => p ∈ src)
    (inter_mem hX₀ hX₁) se
  let dst (p : (ℂ × ℂ) × ℂ) := p ∈ opModDom3 O 0 A i j ∧ p ∈ opModDom3 O 0 A B j ∧
    (p1p1Coord (O.modPatch A) (O.modPatch j) p.1,p.2) ∈ h1SymbolCone X
  have de : ∀ᶠ q in 𝓝 x, ∀ d : ℂ, d ≠ 0 → dst (q,d) := by
    filter_upwards [tripleNear hO ax iu jv,tripleNear hO ax by' jv,
      toCone ax jv (xo.mem_nhds xp)] with q f g e d hd
    exact ⟨f d hd,g d hd,e d hd⟩
  obtain ⟨L,lo,lp,ls,lm⟩ := pickCone (u := x) (P := dst)
    (inter_mem hL₀ (inter_mem hL₁ hL₂)) de
  have lx := liftX X xo (fun _ p => (xs p).2)
  have ll := liftL L lo (fun _ p => (ls p).2.1)
  have lj := liftJ L lo (fun _ p => (ls p).2.2)
  have pair : OpModOvPair O 0 A j (h1SymbolCone X) (h1SymbolCone L) :=
    ⟨lx.2.2.2.1,lx.2.2.2.2.1,fun _ p => (xm _ p).2,
      ll.2.2.2.1,ll.2.2.2.2.1,fun _ p => (lm _ p).1.1.2,fun _ p => (lm _ p).2.2⟩
  refine ⟨X,L,xo,xp,fun _ p => (xs p).1,lo,lp,fun _ p => (ls p).1,
    lx,ll,lj,pair,fun _ p => (lm _ p).1,fun _ p => (lm _ p).2.1,fun _ p => (xm _ p).1,?_,?_⟩
  · intro d f hf
    exact anchor.2.1 hO (h4hb_localSky0 hO) A B i j
      lx.2.2.2.1 lx.2.2.2.2.1 ll.2.2.2.1 ll.2.2.2.2.1 ll mR
      (fun _ p => (lm _ p).1) (fun _ p => (lm _ p).2.1) (fun _ p => xm _ p)
      (fun _ p => (lm _ p).2.2) hf
  · intro d f hf
    exact ref.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.1 a M (h1SymbolCone L)
      0 d R f lj normR.1 hf

end ProjectiveTwistorEinsteinGerms.Cards
end
