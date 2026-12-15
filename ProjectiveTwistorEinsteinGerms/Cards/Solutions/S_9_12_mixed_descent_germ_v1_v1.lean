module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_descent_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_transfer_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_descent_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix Classical

-- Pointed restrictions, as in the proof of the mixed change of labels.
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

private lemma recover_phase {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem same_output_from_atlas_maps {ι κ : Type}
    {U : ι → Set P9Pt} {V : κ → Set P9Pt}
    {O : ι → ι → Set P9Pt} {R : κ → κ → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {ψ : κ → κ → P9Pt → P9Pt}
    {W : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hS : IsHoloAtlas 5 U O φ) (hT : IsHoloAtlas 5 V R ψ)
    (hF : IsAtlasMapOn O φ R ψ W f)
    {p : ι × P9Pt} {q r : κ × P9Pt}
    (hq : AtlasMapsTo O φ R ψ W f p q) (hr : AtlasMapsTo O φ R ψ W f p r) :
    AtlasSame R ψ q r := by
  obtain ⟨a,ha,haV,haF⟩ := hq
  obtain ⟨b,hb,hbV,hbF⟩ := hr
  exact h4hb_same_trans hT (h4hb_same_symm hT haF)
    (h4hb_same_trans hT (hF.1 a b haV hbV (h4hb_same_trans hS (h4hb_same_symm hS ha) hb)) hbF)

-- Diagonal phases are identities. The corresponding operator and module
-- transitions need not be identities, and will be retained throughout.
private lemma diagPhase {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i : ι) {q : F1PhasePt} (hq : q ∈ O.UOp i) :
    f1ContactSymplect (O.phiY i i) (O.cY i i) q = q := by
  have h := (h4hb_uop hO i).2 hq
  unfold f1ContactSymplect
  rw [((h4hb_at hO).2.2.1 i).2 _ h,(h4hb_lb hO).2.1 i _ h,inv_one,one_mul]
  exact recover_phase ((h4hb_uop hO i).1 hq)

private theorem legHom {ι κ : Type} {O : IndependentOperatorTuple ι}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} (q : F1PhasePt) {d : ℂ} (hd : d ≠ 0) :
    opCompPhaseMap O h i j (q.1,d • q.2) =
      ((opCompPhaseMap O h i j q).1,d • (opCompPhaseMap O h i j q).2) := by
  simp only [opCompPhaseMap,h4hb_p2c_smul hd,Pi.smul_apply,smul_eq_mul]
  rw [← h4hb_c2p_smul]
  congr 1
  ring

private lemma diagPhaseDomains {κ δ : Type} {Λ : ℂ}
    {J : IndependentOperatorTuple κ} {I : IndependentOperatorTuple δ}
    (hJ : IsIndependentOperatorObjectV2 Λ J) (hI : IsIndependentOperatorObjectV2 Λ I)
    {h : CalibratedAffineHom κ δ} {a : κ} {l : δ} {T M : Set F1PhasePt}
    (td : T ⊆ opCompDtgt J I h a l) (ti : T ⊆ I.O3Op l l l)
    (mj : M ⊆ J.O3Op a a a) (tm : MapsTo (opCompPhaseMap J h a l) T M) :
    T ⊆ opCompDov J I h a a l l ∧ T ⊆ opCompD3 J I h a a a l l l := by
  have self (q : F1PhasePt) (hq : q ∈ T) :
      I.phiY l l (f1PhaseToContact q) = f1PhaseToContact q :=
    ((h4hb_at hI).2.2.1 l).2 _ ((h4hb_uop hI l).2 (td hq).1)
  constructor
  · intro q hq
    obtain ⟨hu,hv,hc,hs⟩ := td hq
    refine ⟨(hI.1.2.2.1 l l l).2.2.1 (ti hq),hv,?_,hc,?_,
      (hJ.1.2.2.1 a a a).2.2.1 (mj (tm hq)),?_⟩
    · rwa [self q hq]
    · rwa [self q hq]
    · rwa [diagPhase hI l hu]
  · intro q hq
    obtain ⟨_,hv,hc,_⟩ := td hq
    refine ⟨ti hq,hv,?_,?_,hc,?_,?_,mj (tm hq)⟩ <;> rwa [self q hq]

private lemma sameChart (σ : P1P1Chart) (z : ℂ × ℂ) : p1p1Coord σ σ z = z := by
  simp [p1p1Coord,p1FactorCoord]

private lemma diagMod {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) {i : ι} {Y : Set F1PhasePt}
    {X : Set ((ℂ × ℂ) × ℂ)} (h : OpModDomLiftsInto O 0 i Y X) :
    OpModOvPair O 0 i i X X := by
  have sub : X ⊆ opModDomOv O 0 i i := by
    intro q hq
    have hm := h.2.2.2.2.2.1 hq
    exact h4hb_opModOv_of_same hO (h4hb_localSky0 hO) hm hm
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ rfl
  exact ⟨h.2.2.2.1,h.2.2.2.2.1,sub,h.2.2.2.1,h.2.2.2.2.1,sub,fun p hp => by
    rw [sameChart]; exact hp⟩

private lemma diagModDomain {κ δ : Type}
    {J : IndependentOperatorTuple κ} {I : IndependentOperatorTuple δ}
    {h : CalibratedAffineHom κ δ} {a : κ} {l : δ} {T : Set F1PhasePt}
    {Z W : Set ((ℂ × ℂ) × ℂ)}
    (pair : OpCompModPair J I h a l Z W) (lift : OpModDomLiftsInto I (h.base 0) l T W)
    (ov : T ⊆ opCompDov J I h a a l l) :
    W ⊆ opCompModDovV2 J I h a a l l := by
  intro pt hp
  have d := pair.2.2.2.2.2.1 hp
  have m := lift.2.2.2.2.2.2 pt hp
  exact ⟨⟨d.1,fun hn => (hn rfl).elim,fun hn => (hn rfl).elim,m.1,by rw [sameChart]; exact d.1,
    ov m.2⟩,d,by rw [sameChart]; exact d⟩

-- Read back every preimage, not just the witness returned by the pair.
-- The comparison reverses the graph and the marked sky is embedded.
private lemma diagRoute {κ δ : Type} {Λ : ℂ}
    {J : IndependentOperatorTuple κ} {I : IndependentOperatorTuple δ}
    (hJ : IsIndependentOperatorObjectV2 Λ J) (hI : IsIndependentOperatorObjectV2 Λ I)
    {h : CalibratedAffineHom κ δ} {ρ : ℝ} {e : Point → Matrix Index Index ℂ}
    {f g : Point → Point} {s : FullSpinGroup.Spin}
    (leg : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine J) (opToCalibratedAffine I)
      ρ e f g h s)
    {a : κ} {l : δ} {Z W : Set ((ℂ × ℂ) × ℂ)} (pair : OpCompModPair J I h a l Z W) :
    ∀ pt ∈ W, ∀ q : ℂ × ℂ,
      AtlasMapsTo J.OY J.phiY I.OY I.phiY h.Vsrc h.f
        (J.Q 0 (J.modPatch a).1 (J.modPatch a).2 q)
        (I.Q (h.base 0) (I.modPatch l).1 (I.modPatch l).2 pt.1) →
      (p1p1Coord (J.modPatch a) (J.modPatch a) q,pt.2) ∈ Z := by
  intro pt hp q hq
  obtain ⟨q',hq',hg⟩ := pair.2.2.2.2.2.2 pt hp
  have inv := leg.2.2.2.2.2.2.2.2.1
  have eq := same_output_from_atlas_maps (h4hb_at hI) (h4hb_at hJ)
    leg.2.2.2.2.2.2.2.1 (inv _ _ hq) (inv _ _ hg)
  have same := (h4hb_cal hJ).1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ eq
  have e' : q = q' := Prod.ext (same.1.elim And.right (fun hn => (hn.1 rfl).elim))
    (same.2.elim And.right (fun hn => (hn.1 rfl).elim))
  rw [sameChart,e']
  exact hq'

private lemma cutEdge {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {S U V W Y : Set F1PhasePt}
    {G H : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym}
    (e : h912InverseEdgeV1 Ω S U V W G H A k)
    (yo : IsOpen Y) (yc : f1IsConic Y) (ys : Y ⊆ W) :
    h912InverseEdgeV1 Ω S U V Y G H A k :=
  ⟨e.fwd,e.rev,e.revSub,yo,yc,ys.trans e.innerSub,
   fun p hp _ hq => e.innerMaps p hp (ys hq),e.left,e.cancelSrc,
   fun p hp Z N X zo zc zu no nc nv xo xc xy =>
     e.cancelTgt p hp Z N X zo zc zu no nc nv xo xc (xy.trans ys)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
/-- First cut the two old rays and pull the second test back to the
first label and to the common ancestor. Impose all incident triples
and quadruples before opening the physical comparison. Its diagonal
labels make the two middle and two target tests literally equal. -/
theorem S_9_12_mixed_descent_germ_v1_v1
    (windows : T_9_12_actual_transfer_domains_v1)
    (descent : T_9_12_mixed_descent_v1) : T_9_12_mixed_descent_germ_v1 := by
  intro E E' ι κ δ α β _ _ _ _ _ _ _ Λ O J I r L B rs rt Cs Ct ρ e f g U₀ V₀
    hO hJ hI ref rooted h0 i j k a l u v w x y label phase ar uv uw v0 w0
    p Ω S U V W Gi Hi Ai ki p' Ω' S' U' P W' Gj Hj Aj kj ei hp ui ej hp' vj
    X₀ hx Y₀ hy L₀ hl K₀ hk A Θ Φ χ b R D K₁ K₂ G₁ G₂ φ' C' τ' act₁ act₂
  have refl (a b : Bool) (q : ℂ × ℂ) : P1P1Same a b q a b q :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨iu,ax,ja,ex⟩ := bothReads (refl _ _ u) label
  have jv : reads O (O.modPatch i).1 (O.modPatch i).2 u j v := ⟨uv,v0⟩
  have kw : reads O (O.modPatch i).1 (O.modPatch i).2 u k w := ⟨uw,w0⟩
  have ly : reads I (I.modPatch l).1 (I.modPatch l).2 y l y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yp,_,_,_,_,bi⟩ := ar
    have hy' := (bi.1.2.2.2.2.2.1 (show (y,(1 : ℂ)) ∈ _ from ⟨yp,one_ne_zero⟩)).1.1
    rw [h0] at hy'
    exact ⟨refl _ _ _,hy'⟩
  -- The j-window and the two pullbacks through genuine old edges.
  let Z := W' ∩ O.UOp j
  have z : pointed (h912LegCoordV1 O j v) Z :=
    meet ⟨ej.innerOpen,ej.innerConic,vj⟩ ⟨(hO.1.1 j).1,(hO.1.1 j).2,(h2b_mod0 hO).2.2.1 j _ v0⟩
  have zs : Z ⊆ O.UOp j := inter_subset_right
  have zw : Z ⊆ W' := inter_subset_left
  have zp : MapsTo (Gj p') Z P := fun _ q => ej.innerMaps p' hp' (zw q)
  have aj : f1IsSheafLocalOpMap P Z (Aj p') (Gj p') :=
    fun _ _ o c s o' c' s' m =>
      ej.fwd.sheaf p' hp' _ _ o c (s.trans ej.revSub)
        o' c' (s'.trans (zw.trans ej.innerSub)) m
  have yy := meet (W := W) (three hO iu jv kw)
    ⟨ei.innerOpen,ei.innerConic,ui⟩
  obtain ⟨Y',dy,sy,ym⟩ := cut hO iu jv yy z
  have ey := cutEdge ei dy.1 dy.2.1 (sy.trans inter_subset_right)
  have j3 : pointed (h912LegCoordV1 O A x) (J.O3Op a a a) := by
    unfold A
    rw [ex]
    exact three hJ ja ja ja
  have old4 := meet (meet (four hO ax iu jv kw) (four hO ax ax jv kw))
    (four hO ax ax ax kw)
  have old3 := meet (three hO ax jv kw) (three hO ax ax kw)
  obtain ⟨M₀,dm,sm,mz⟩ := cut hO ax jv (meet (meet j3 old4) old3) z
  have mjp : pointed (h912LegCoordV1 J a x) M₀ := ex ▸ dm
  have ph := phase
  obtain ⟨_,_,hn,_,_,_,F,_,_,_,_,fo,fc,_,_,_,co,_,_,_,_,sc⟩ := ph
  have fy : f1ContactToPhase (h912LegCoordV1 I l y) 1 ∈ F := by
    have hf := (sc _ hn).2.1
    rwa [inv_mul_cancel₀ hn] at hf
  have tgt := meet (W := F) (three hI ly ly ly) ⟨fo,fc,fy⟩
  -- First choose the source of the old module transition. Then impose its
  -- two pullbacks and the two triple conditions at the ancestor.
  obtain ⟨Y₁,hY₁,lift⟩ := angleParent hO j v z.1 z.2.1 zs v0 z.2.2
  let src := opModDomOv O 0 j i ∩ opModDomOv O 0 j A
  have se : ∀ᶠ q in 𝓝 v, ∀ d : ℂ, d ≠ 0 → (q,d) ∈ src := by
    filter_upwards [pairNear hO jv iu,pairNear hO jv ax] with q h h' d hd
    exact ⟨h d hd,h' d hd⟩
  obtain ⟨X',ox',vx',xs',xm'⟩ := pickCone (u := v) (P := fun p => p ∈ src)
    (inter_mem hy hY₁) se
  have lj := lift X' ox' (fun _ h => (xs' h).2)
  let toOldJ (m : ι) (pt : (ℂ × ℂ) × ℂ) :=
    (p1p1Coord (O.modPatch m) (O.modPatch j) pt.1,pt.2) ∈ h1SymbolCone X'
  let firstTest := fun pt => pt ∈ opModDomOv O 0 i j ∧ toOldJ i pt
  let middle := fun pt => pt ∈ opModDom3 O 0 A i j ∧ pt ∈ opModDom3 O 0 A A j ∧ toOldJ A pt
  have fe : ∀ᶠ q in 𝓝 u, ∀ d : ℂ, d ≠ 0 → firstTest (q,d) := by
    filter_upwards [pairNear hO iu jv,toCone iu jv (ox'.mem_nhds vx')] with q h h' d hd
    exact ⟨h d hd,h' d hd⟩
  have me : ∀ᶠ q in 𝓝 x, ∀ d : ℂ, d ≠ 0 → middle (q,d) := by
    filter_upwards [tripleNear hO ax iu jv,tripleNear hO ax ax jv,
      toCone ax jv (ox'.mem_nhds vx')] with q h h' hd' d hd
    exact ⟨h d hd,h' d hd,hd' d hd⟩
  obtain ⟨X₃,xo,xu,xs,xm⟩ := pickCone (u := u) (P := firstTest) hx fe
  obtain ⟨L₃,lo,lx,ls,lm⟩ := pickCone (u := x) (P := middle) hl me
  obtain ⟨Y,N,M,T,X,H,K,_,scales,yd,_,no,nc,nv,yn,ny,mm,_,tt,_,td,_,_,my,tm,_,_,_,_,_,
    ux,xh,yk,ox,oh,ok,xx,hh,kk,li,la,la',ll,pai,_,pair,_⟩ :=
    windows hO hJ hI ref h0 label phase ar ey hp dy.2.2 M₀ (I.O3Op l l l ∩ F)
      mjp.1 mjp.2.1 mjp.2.2 tgt.1 tgt.2.1 tgt.2.2
      X₃ (xo.mem_nhds xu) L₃ (lo.mem_nhds lx) K₀ hk
  have ll' : OpModDomLiftsInto I b l T (h1SymbolCone K) := by
    unfold b
    rwa [h0]
  have ys : Y ⊆ O.O3Op i j k := fun _ q => (sy (yd q)).1
  have yw : Y ⊆ W := fun _ q => (sy (yd q)).2
  have yz : MapsTo (Θ i j) Y Z := fun _ q => ym (yd q)
  have mj : M ⊆ J.O3Op a a a := fun _ q => (sm (mm q)).1.1
  have mf : M ⊆ O.O4Op A i j k ∩ O.O4Op A A j k ∩ O.O4Op A A A k :=
    fun _ q => (sm (mm q)).1.2
  have mt : M ⊆ O.O3Op A j k ∩ O.O3Op A A k := fun _ q => (sm (mm q)).2
  have mh : MapsTo (Θ A j) M Z := fun _ q => mz (mm q)
  have ma (q : F1PhasePt) (hq : q ∈ M) : Θ A A q = q := diagPhase hO A (la.2.2.1 hq)
  have ta (q : F1PhasePt) (hq : q ∈ T) : χ q = q := diagPhase hI l (ll.2.2.1 hq)
  have dm' : MapsTo (Θ A A) M M := fun q hq => by rw [ma q hq]; exact hq
  have dt' : MapsTo χ T T := fun q hq => by rw [ta q hq]; exact hq
  have comm (q : F1PhasePt) (hq : q ∈ T) : Φ (χ q) = Θ A A (Φ q) := by
    rw [ta q hq,ma _ (tm hq)]
  have cont : ContinuousOn Φ T := co.mono (tt.trans inter_subset_right)
  have hom (q : F1PhasePt) (_ : q ∈ T) (d : ℂ) (hd : d ≠ 0) :
      Φ (q.1,d • q.2) = ((Φ q).1,d • (Φ q).2) := legHom q hd
  obtain ⟨ov,tr⟩ := diagPhaseDomains hJ hI td (tt.trans inter_subset_left) mj tm
  have xi (pt) (hp : pt ∈ h1SymbolCone X) : firstTest pt := xm pt ⟨xx hp.1,hp.2⟩
  have zi (pt) (hp : pt ∈ h1SymbolCone H) : middle pt := lm pt ⟨hh hp.1,hp.2⟩
  have pij : OpModOvPair O 0 i j (h1SymbolCone X') (h1SymbolCone X) :=
    ⟨lj.2.2.2.1,lj.2.2.2.2.1,fun _ q => (xm' _ q).1,
      li.2.2.2.1,li.2.2.2.2.1,fun _ q => (xi _ q).1,fun _ q => (xi _ q).2⟩
  have paj : OpModOvPair O 0 A j (h1SymbolCone X') (h1SymbolCone H) :=
    ⟨lj.2.2.2.1,lj.2.2.2.2.1,fun _ q => (xm' _ q).2,
      la.2.2.2.1,la.2.2.2.2.1,fun _ q => (zi _ q).1.1.2,fun _ q => (zi _ q).2.2⟩
  have paa := diagMod hO la
  have paa' := diagMod hJ la'
  have pll : OpModOvPair I b l l (h1SymbolCone K) (h1SymbolCone K) := by
    unfold b
    rw [h0]
    exact diagMod hI ll
  have z1 : h1SymbolCone H ⊆ opModDom3 O 0 A i j := fun _ h => (zi _ h).1
  have z2 : h1SymbolCone H ⊆ opModDom3 O 0 A A j := fun _ h => (zi _ h).2.1
  have mov := diagModDomain pair.1 ll' ov
  have route := diagRoute hJ hI rooted.1 pair.1
  -- The old and target associators are untouched by phase diagonality.
  have law := descent hO hJ hI ref rooted i j k a a a l l l (Gj p') (Aj p') ei hp
    Y Z N P M M T T li.1 li.2.1 ys yw z.1 z.2.1 zs yz no nc nv yn ny
    ej.rev.tgtOpen ej.rev.tgtConic zp aj la.1 la.2.1 mj mf la.1 la.2.1 la'.2.2.1 mt
    my mh dm' ll.1 ll.2.1 td ll.1 ll.2.1 td ov ov ov tr tm tm dt' cont hom comm
  have modLaw := law.2.2.2.2.2.2.2 (h1SymbolCone X) (h1SymbolCone X')
    (h1SymbolCone H) (h1SymbolCone H) (h1SymbolCone K) (h1SymbolCone K)
    li lj la la' ll' pij pai paj paj paa paa' z1 z2 pair.1 pair.1 pll mov route
  refine ⟨Y,Z,N,M,T,X,X',H,K,?_,⟨ox,xx.trans xs,ox',fun _ q => (xs' q).1,
    oh,hh.trans ls,ok,kk⟩,?_,?_,law.1,law.2.1,law.2.2.1,law.2.2.2.1,
    law.2.2.2.2.1,law.2.2.2.2.2.1,law.2.2.2.2.2.2.1,modLaw⟩
  · intro d hd
    obtain ⟨hq,hg,hm,ht⟩ := scales d hd
    have hv := phaseScales z.2.1 z.2.2 d hd
    exact ⟨hq,hg,hv,zp hv,hm,ht,⟨ux,hd⟩,⟨vx',hd⟩,⟨xh,hd⟩,⟨yk,hd⟩⟩
  · exact ⟨li.1,li.2.1,ys,yw,z.1,z.2.1,zs,zw,yz,no,nc,nv,yn,ny,
      ej.rev.tgtOpen,ej.rev.tgtConic,zp,aj,la.1,la.2.1,mj,la'.2.2.1,mf,mt,
      my,mh,dm',ll.1,ll.2.1,td,ov,tr,tm,dt',cont,hom,comm⟩
  · exact ⟨li,lj,la,la',ll',pij,pai,paj,paa,paa',z1,z2,pair,pll,mov,route⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
