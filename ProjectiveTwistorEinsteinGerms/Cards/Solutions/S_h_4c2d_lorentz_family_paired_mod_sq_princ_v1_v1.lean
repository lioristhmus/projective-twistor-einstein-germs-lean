module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### Section 1: Primitives and Atlas / Conjugation Bridges -/

private def s33a2_conjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private abbrev s33a2_conjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private abbrev s33a2_f1Z_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2_f1ZAdj_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2_opModGen0_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma s33a2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma s33a2_conjQ_invol (q : H3ModQ) : s33a2_conjQ (s33a2_conjQ q) = q := by funext k; fin_cases k <;> simp [s33a2_conjQ]
private lemma s33a2_conjModPt_invol (pt : (ℂ × ℂ) × ℂ) : s33a2_conjModPt (s33a2_conjModPt pt) = pt :=
  Prod.ext (Prod.ext (star_star _) (star_star _)) (star_star _)
private lemma s33a2_conjQuad_invol (x : F1QuadricPt) : conjQuadricPt (conjQuadricPt x) = x := by
  rcases x with ⟨a, b, c, d⟩; simp [conjQuadricPt]
private lemma s33a2_conjIdx_invol (I : F1ConeCoverIdx) : conjConeCoverIdx (conjConeCoverIdx I) = I := by
  rcases I with ⟨⟨a, b⟩, c⟩; rfl
private lemma s33a2_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma s33a2_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by funext d q t; simp [opModSecConj, conjAngular]
private lemma s33a2_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) : opConjModDom (opConjModDom W) = W := by ext pt; simp [opConjModDom, conjAngular]
private lemma s33a2_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) := continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
private lemma s33a2_cont_conjQ : Continuous s33a2_conjQ := continuous_pi fun k => by fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _)
private lemma s33a2_cont_conjPhase : Continuous g5ConjPhasePt := (s33a2_cont_conjVec.comp continuous_fst).prodMk (s33a2_cont_conjVec.comp continuous_snd)
private lemma s33a2_cont_conjModPt : Continuous s33a2_conjModPt :=
  ((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk
    (Complex.continuous_conj.comp continuous_snd)
private lemma s33a2_conjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (f1ConjPhaseSet U) := hU.preimage s33a2_cont_conjPhase
private lemma s33a2_conjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) :=
  fun q hq c hc => by
    have hEq : conjVec (c • q.2) = star c • conjVec q.2 := funext fun k => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
    simpa [f1ConjPhaseSet, hEq] using hU _ hq (star c) (star_ne_zero.mpr hc)
private lemma s33a2_opConjModDom_open {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) : IsOpen (opConjModDom W) := hW.preimage s33a2_cont_conjModPt
private lemma s33a2_opConjModDom_conic {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    ∀ pt ∈ opConjModDom W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W :=
  fun pt hpt => ⟨star_ne_zero.mp (hW _ hpt).1, fun c hc => by simpa [opConjModDom, star_mul'] using (hW _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩
private lemma s33a2_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun a => by fin_cases a <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)
private lemma s33a2_cone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
private lemma s33a2_tube_open {U0 : Set H3ModQ} {r1 r2 : ℝ} (hUo : IsOpen U0) : IsOpen (h3Tube U0 r1 r2) := by
  have heq : h3Tube U0 r1 r2 = {q : F1PhasePt | ‖q.1 0‖ < r1} ∩ {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ U0} ∩
      {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < r2 ∧ ‖q.2 2 / q.2 0‖ < r2} := by ext q; simp [h3Tube, h3BaseQ]; tauto
  rw [heq]
  have hf1 : Continuous (fun q : F1PhasePt => q.1) := continuous_fst
  have hf2 : Continuous (fun q : F1PhasePt => q.2) := continuous_snd
  exact ((isOpen_lt (continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp hf1)) continuous_const).inter
    (hUo.preimage (continuous_pi fun k : Fin 2 => by fin_cases k <;> [exact (continuous_apply 1).comp hf1; exact (continuous_apply 2).comp hf1]))).inter
    (isOpen_iff_mem_nhds.mpr fun q ⟨hp0, h1', h2'⟩ => by
      have hc1 := (((continuous_apply (1 : Fin 3)).comp hf2).continuousAt.div ((continuous_apply (0 : Fin 3)).comp hf2).continuousAt hp0).norm
      have hc2 := (((continuous_apply (2 : Fin 3)).comp hf2).continuousAt.div ((continuous_apply (0 : Fin 3)).comp hf2).continuousAt hp0).norm
      filter_upwards [(isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp hf2)).mem_nhds hp0,
        hc1.eventually (Iio_mem_nhds h1'), hc2.eventually (Iio_mem_nhds h2')] with z hz1 hz2 hz3
      exact ⟨hz1, hz2, hz3⟩)
private lemma s33a2_tube_conic {U0 : Set H3ModQ} {r1 r2 : ℝ} : f1IsConic (h3Tube U0 r1 r2) :=
  fun _ ⟨hp0, hqV, h0, h1, h2⟩ c hc =>
    ⟨mul_ne_zero hc hp0, hqV, h0, by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩
private lemma s33a2_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma s33a2_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) : opModEqOn W v u := fun d p hp => (h d p hp).symm
private lemma s33a2_modEq_mono {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (hs : W2 ⊆ W1) (h : opModEqOn W1 u v) : opModEqOn W2 u v :=
  fun d p hp => h d p (hs hp)
private lemma s33a2_opMod_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW2o : IsOpen W2) (hW2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hs : W2 ⊆ W1) (hv : opModIsAnalytic d W1 v) : opModIsAnalytic d W2 v := by
  have hSub : opModToH3Set W2 ⊆ opModToH3Set W1 := fun _ h => hs h
  have hO2 : IsOpen (opModToH3Set W2) :=
    hW2o.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hs hpt), hO2, fun qt hqt c hc => (hW2c _ hqt).2 c hc, fun qt hqt => (hW2c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
    fun K hKc hK => hv.2.2.2.2.2 K hKc (hK.trans hSub)⟩
private lemma s33a2_opModAdd_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModAdd u v) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hu.1 k hk pt hpt, hv.1 k hk pt hpt],
    hu.2.1, hu.2.2.1, hu.2.2.2.1, fun r => ⟨fun qt hqt => ((hu.2.2.2.2.1 r).1 qt hqt).add ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        have h1 := (hu.2.2.2.2.1 r).2 qt hqt c hc; have h2 := (hv.2.2.2.2.1 r).2 qt hqt c hc
        simp only [h3ModPiece, opModToH3Form, opModAdd] at h1 h2 ⊢; rw [h1, h2, mul_add]⟩,
    fun K hKc hK => by
      obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hu.2.2.2.2.2 K hKc hK; obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hv.2.2.2.2.2 K hKc hK
      refine ⟨M1 + M2, max A1 A2, by linarith, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      have ha1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
      have ha2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
      calc ‖u (d - r) (qt.1 0, qt.1 1) qt.2 + v (d - r) (qt.1 0, qt.1 1) qt.2‖
          ≤ ‖u (d - r) (qt.1 0, qt.1 1) qt.2‖ + ‖v (d - r) (qt.1 0, qt.1 1) qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
        _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 hM1) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 hM2) (Nat.cast_nonneg _))
        _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring⟩
private lemma s33a2_opModSmul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt a ha => by
        have h1 := (hv.2.2.2.2.1 r).2 qt hqt a ha
        simp only [h3ModPiece, opModToH3Form, opModSmul] at h1 ⊢; rw [h1]; ring⟩,
    fun K hKc hK => by
      obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hKc hK
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
      calc ‖c * v (d - r) (qt.1 0, qt.1 1) qt.2‖ = ‖c‖ * ‖v (d - r) (qt.1 0, qt.1 1) qt.2‖ := norm_mul _ _
        _ ≤ ‖c‖ * (M * A ^ r * r.factorial) := mul_le_mul_of_nonneg_left (hG r qt hqt) (norm_nonneg _)
        _ = ‖c‖ * M * A ^ r * r.factorial := by ring⟩
private lemma s33a2_opModZero_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic d W (fun _ _ _ => 0) := by
  have hO : IsOpen (opModToH3Set W) :=
    hWo.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun _ _ _ _ => rfl, hO, fun qt hqt c hc => (hWc _ hqt).2 c hc, fun qt hqt => (hWc _ hqt).1,
    fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, one_pos, fun _ _ _ => by simp [opModToH3Form]⟩⟩
private lemma s33a2_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma s33a2_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
private lemma s33a2_phaseToContact_conj (q : F1PhasePt) : f1PhaseToContact (g5ConjPhasePt q) = conjVec (f1PhaseToContact q) := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, g5ConjPhasePt, conjVec, star_div₀]
private lemma s33a2_contactToPhase_conj (y : P9Pt) (t : ℂ) : f1ContactToPhase (conjVec y) (star t) = g5ConjPhasePt (f1ContactToPhase y t) := by
  refine Prod.ext ?_ ?_ <;> (funext a; fin_cases a <;> simp [f1ContactToPhase, g5ConjPhasePt, conjVec, star_mul'])
private lemma s33a2_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, mul_assoc])
private lemma s33a2_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma s33a2_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s33a2_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33a2_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩
private lemma s33a2_atlasCoord_eq_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} {i : ι} (hs : AtlasSame O phiA p q) (hq : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord phiA p i = atlasCoord phiA q i :=
  let h := s33a2_atlasSame_trans hA hs (s33a2_atlasSame_chart hq); ⟨h.1, h.2⟩
private lemma s33a2_conjQuadric_slit {I : F1ConeCoverIdx} {x : F1QuadricPt} :
    conjQuadricPt x ∈ f1SkyConeSlitDom (conjConeCoverIdx I) ↔ x ∈ f1SkyConeSlitDom I := by
  have hSlot : f1SkyConeSlot (conjConeCoverIdx I).1 (conjQuadricPt x) = star (f1SkyConeSlot I.1 x) := by
    rcases I with ⟨⟨a, b⟩, s⟩; cases a <;> cases b <;> simp [conjConeCoverIdx, f1SkyConeSlot, conjQuadricPt]
  have hSlit : ∀ (s : Bool) (z : ℂ), star z ∈ f1SlitPlane s ↔ z ∈ f1SlitPlane s := fun s z => by cases s <;> simp [f1SlitPlane]
  have hSet : conjQuadricPt x ∈ f1SkyConeSet ↔ x ∈ f1SkyConeSet := by
    rcases x with ⟨a, b, c, d⟩; constructor
    · rintro ⟨hne, heq⟩; refine ⟨fun h => hne (by simp [conjQuadricPt, Prod.ext_iff] at h ⊢; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩), ?_⟩
      simpa [conjQuadricPt, mul_comm] using congrArg star heq
    · rintro ⟨hne, heq⟩
      refine ⟨fun h => hne (by simpa [s33a2_conjQuad_invol, conjQuadricPt] using congrArg conjQuadricPt h),
        by simpa [conjQuadricPt, mul_comm] using congrArg star heq⟩
  show conjQuadricPt x ∈ f1SkyConeSet ∧ f1SkyConeSlot (conjConeCoverIdx I).1 (conjQuadricPt x) ∈ f1SlitPlane (conjConeCoverIdx I).2 ↔
    x ∈ f1SkyConeSet ∧ f1SkyConeSlot I.1 x ∈ f1SlitPlane I.2
  rw [hSet, hSlot]; simp only [conjConeCoverIdx, hSlit]
private lemma s33a2_h1RootOpMark_conj (I : F1ConeCoverIdx) (z : F1QuadricPt) :
    h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z) = s33a2_conjModPt (h1RootOpMarkV1 I z) := by
  rcases I with ⟨⟨a, b⟩, s⟩; cases a <;> cases b <;>
    simp [h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, conjConeCoverIdx, conjQuadricPt, s33a2_conjModPt, conjAngular, star_div₀]
private lemma s33a2_conj_lift {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} (hL : OpModDomLiftsInto (conjOpTuple O) x i U W) :
    OpModDomLiftsInto O (LorentzWavePair.sigma x) i (f1ConjPhaseSet U) (opConjModDom W) :=
  ⟨s33a2_conjPhaseSet_open hL.1, s33a2_conjPhaseSet_conic hL.2.1,
    fun q hq => by simpa [conjOpTuple, f1ConjPhaseSet, s33a2_conjVec_invol] using hL.2.2.1 hq,
    s33a2_opConjModDom_open hL.2.2.2.1, s33a2_opConjModDom_conic hL.2.2.2.2.1,
    fun pt hpt => by simpa [conjOpTuple, opConjModDom, conjAngular] using hL.2.2.2.2.2.1 hpt,
    fun pt hpt => by
      have h := hL.2.2.2.2.2.2 (s33a2_conjModPt pt) hpt
      have hQ : (conjOpTuple O).Q x ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1) =
          conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAngular]
      rw [hQ] at h
      have hC : atlasCoord (conjOpTuple O).phiY (conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1)) i =
          conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) i) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2_conjVec_invol]
      rw [hC] at h
      refine ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, s33a2_conjVec_invol] using h.1, ?_⟩
      change g5ConjPhasePt (f1ContactToPhase _ pt.2) ∈ U; rw [← s33a2_contactToPhase_conj]; exact h.2⟩
private lemma s33a2_exists_slit_pt (σ : P1P1Chart) (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = σ ∧ z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q, t) := by
  let s : Bool := decide (t.im = 0 ∧ t.re ≤ 0)
  let I : F1ConeCoverIdx := (σ, s)
  let z : F1QuadricPt := f1SkyConeChartInv σ (q.1, q.2, t)
  have ht_slit : t ∈ f1SlitPlane s := by
    by_cases h : t.im = 0 ∧ t.re ≤ 0
    · have hs : s = true := decide_eq_true h
      rw [hs]; simp only [f1SlitPlane, ↓reduceIte, not_and]
      intro _ hr; exact ht (Complex.ext (le_antisymm h.2 hr) h.1)
    · have hs : s = false := decide_eq_false h
      rw [hs]; simp only [f1SlitPlane, Bool.false_eq_true, ↓reduceIte]; exact h
  have hCone : z ∈ f1SkyConeSet := by
    rcases σ with ⟨a, b⟩; cases a <;> cases b <;> refine ⟨fun h => ht ?_, by simp [z, f1SkyConeChartInv]; ring⟩
    · simpa [z, f1SkyConeChartInv] using congrArg Prod.fst h
    · simpa [z, f1SkyConeChartInv] using congrArg (fun p : F1QuadricPt => p.2.1) h
    · simpa [z, f1SkyConeChartInv] using congrArg (fun p : F1QuadricPt => p.2.2.1) h
    · simpa [z, f1SkyConeChartInv] using congrArg (fun p : F1QuadricPt => p.2.2.2) h
  have hSlot : f1SkyConeSlot σ z = t := by rcases σ with ⟨a, b⟩; cases a <;> cases b <;> simp [z, f1SkyConeSlot, f1SkyConeChartInv]
  have hMark : h1RootOpMarkV1 I z = (q, t) := by
    rcases σ with ⟨a, b⟩; cases a <;> cases b <;>
      simp [I, z, h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, f1SkyConeChartInv, mul_div_cancel_right₀ _ ht, mul_assoc]
  exact ⟨I, z, rfl, ⟨hCone, hSlot.symm ▸ ht_slit⟩, hMark⟩

private abbrev s33a2_castAtlasBase {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x1 x2 : MPt} {r : MPt → ι → H3ModQ → Prop} (hx : x1 = x2)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x1) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x2) r :=
  Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) C hx

private lemma s33a2_cancel {t1 t2 s0 a1 a2 nu1 nu2 : ℂ}
    (h1 : t1 * star nu2 = a1 * star s0 * nu1) (h2 : t2 * star nu1 = a2 * star t1 * nu2)
    (ha : a2 * star a1 = 1) (hs0 : s0 ≠ 0) (hnu1 : nu1 ≠ 0) (hnu2 : nu2 ≠ 0) : t2 = s0 := by
  have ht1 : t1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mp (right_ne_zero_of_mul_eq_one ha)) (star_ne_zero.mpr hs0)) hnu1 h1.symm
  have hMul : t2 * star nu1 * star (t1 * star nu2) = a2 * star t1 * nu2 * star (a1 * star s0 * nu1) := by rw [← h1, h2]
  have hL : t2 * star nu1 * star (t1 * star nu2) = t2 * (star t1 * star nu1 * nu2) := by simp only [star_mul', star_star]; ring
  have hR : a2 * star t1 * nu2 * star (a1 * star s0 * nu1) = (a2 * star a1) * s0 * (star t1 * star nu1 * nu2) := by
    simp only [star_mul', star_star]; ring
  rw [hL, hR, ha, one_mul] at hMul
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr ht1) (star_ne_zero.mpr hnu1)) hnu2) hMul

/-! ### Section 2: Germ-Iso Reading, Same-Index Atlas Reading, and Slit-Read Conjugation -/

private lemma s33a2_germ_iso_read (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {i : ι} {V' : Set H3ModQ} {rZ' rTh' : ℝ}
    {U_s : Set F1PhasePt} {φ_st : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hV'o : IsOpen V') (hrZ' : 0 < rZ') (hrTh' : 0 < rTh')
    (hUso : IsOpen U_s) (hUsc : f1IsConic U_s)
    (hφAn : AnalyticOnNhd ℂ φ_st (h3Tube V' rZ' rTh')) (hφMap : Set.MapsTo φ_st (h3Tube V' rZ' rTh') U_s)
    (hφHom : ∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 → φ_st (q.1, c • q.2) = ((φ_st q).1, c • (φ_st q).2))
    (hφLam : ∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set, ∃ t' : ℂ, t' ≠ 0 ∧
      φ_st q = f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (h3BaseQ q 0, h3BaseQ q 1)) i) t')
    (hStSh : f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st)
    (hIso' : ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V' →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' m1 m2 → opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧ opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v → opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧ opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s → Set.MapsTo φ_st (h3Tube V'' rZ'' rTh'') U'' →
        ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v → opModEqOn W'' (iso (O.modAct 0 i P v)) (opStdModAct m d (st P) (iso v))))
    {p : (ℂ × ℂ) × ℂ} (hpV : (![p.1.1, p.1.2] : H3ModQ) ∈ V') (hpt : p.2 ≠ 0) :
    ∃ f : H1RootGermV1 O 0 i p → ℂ, ∀ r : H1RootGermRepV1 O 0 i p, f (Quot.mk _ r) = opModPrincipal 0 (iso r.rep.val) p.1 p.2 := by
  refine ⟨Quot.lift (fun r => opModPrincipal 0 (iso r.rep.val) p.1 p.2) ?_, fun _ => rfl⟩
  rintro a b ⟨U, W, hL, hpW, hUa, hUb, hWa, hWb, v, w, ha, hb, hFib⟩
  have hCtr : (![0, p.1.1, p.1.2], ![1, 0, 0]) ∈ h3Tube V' rZ' rTh' :=
    ⟨one_ne_zero, by simpa [h3BaseQ] using hpV, by simp [hrZ'], by simp [hrTh'], by simp [hrTh']⟩
  have hPhiIn : φ_st (![0, p.1.1, p.1.2], ![1, 0, 0]) ∈ U ∩ U_s := by
    obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨hCtr, rfl, rfl, rfl, one_ne_zero⟩
    refine ⟨?_, hφMap hCtr⟩
    rw [hEq]; have h1 := hL.2.1 _ (hL.2.2.2.2.2.2 p hpW).2 (t' * p.2⁻¹) (mul_ne_zero ht' (inv_ne_zero hpt))
    simpa [s33a2_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ hpt, h3BaseQ, Prod.eta] using h1
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp ((hφAn _ hCtr).continuousAt.eventually ((hL.1.inter hUso).mem_nhds hPhiIn))
  have hW1_o : IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W} :=
    hL.2.2.2.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hp_in_W1 : (![p.1.1, p.1.2] : H3ModQ) ∈ V' ∩ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W} :=
    ⟨hpV, by simpa [inv_mul_cancel₀ hpt] using (hL.2.2.2.2.1 p hpW).2 p.2⁻¹ (inv_ne_zero hpt)⟩
  obtain ⟨r_w, hr_w, hBallW⟩ := Metric.isOpen_iff.mp (hV'o.inter hW1_o) ![p.1.1, p.1.2] hp_in_W1
  let r0 := min r_w δ; let r1 := min rZ' δ; let r2 := min rTh' δ
  have hr0 : 0 < r0 := lt_min hr_w hδ; have hr1 : 0 < r1 := lt_min hrZ' hδ; have hr2 : 0 < r2 := lt_min hrTh' hδ
  let V0 : Set H3ModQ := Metric.ball ![p.1.1, p.1.2] r0
  let W0 : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V0
  have hV0s : V0 ⊆ V' := fun _ h => (hBallW (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).1
  have hW0s : W0 ⊆ W := fun ⟨q, t⟩ ⟨hq, ht⟩ => by
    simpa [mul_one] using (hL.2.2.2.2.1 _ (hBallW (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _)))).2).2 t ht
  have hpW0 : p ∈ W0 := ⟨Metric.mem_ball_self hr0, hpt⟩
  have hMap : Set.MapsTo φ_st (h3Tube V0 r1 r2) (U ∩ U_s) := fun q ⟨hp0, hqV, h0, h1, h2⟩ => by
    let qn : F1PhasePt := (q.1, (q.2 0)⁻¹ • q.2)
    have hqn_d : dist qn (![0, p.1.1, p.1.2], ![1, 0, 0]) < δ := by
      have hqV' : dist (![q.1 1, q.1 2] : H3ModQ) ![p.1.1, p.1.2] < δ := lt_of_lt_of_le hqV (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff]; constructor
      · rw [dist_pi_lt_iff hδ]; intro k; fin_cases k
        · simpa [qn] using lt_of_lt_of_le h0 (min_le_right _ _)
        · exact lt_of_le_of_lt (dist_le_pi_dist (![q.1 1, q.1 2] : H3ModQ) ![p.1.1, p.1.2] 0) hqV'
        · exact lt_of_le_of_lt (dist_le_pi_dist (![q.1 1, q.1 2] : H3ModQ) ![p.1.1, p.1.2] 1) hqV'
      · rw [dist_pi_lt_iff hδ]; intro k; fin_cases k
        · simp [qn, inv_mul_cancel₀ hp0, hδ]
        · simpa [qn, div_eq_inv_mul] using lt_of_lt_of_le h1 (min_le_right _ _)
        · simpa [qn, div_eq_inv_mul] using lt_of_lt_of_le h2 (min_le_right _ _)
    have hqn_t : qn ∈ h3Tube V' rZ' rTh' :=
      ⟨by simp [qn, inv_mul_cancel₀ hp0], hV0s hqV, lt_of_lt_of_le h0 (min_le_left _ _),
       by simpa [qn, inv_mul_cancel₀ hp0, div_eq_inv_mul] using lt_of_lt_of_le h1 (min_le_left _ _),
       by simpa [qn, inv_mul_cancel₀ hp0, div_eq_inv_mul] using lt_of_lt_of_le h2 (min_le_left _ _)⟩
    have hHom := hφHom qn hqn_t (q.2 0) hp0
    have hq_eq : (qn.1, q.2 0 • qn.2) = q := Prod.ext rfl (by simp [qn, smul_smul, mul_inv_cancel₀ hp0])
    rw [hq_eq] at hHom; rw [hHom]; exact ⟨hL.2.1 _ (hBall hqn_d).1 _ hp0, hUsc _ (hBall hqn_d).2 _ hp0⟩
  have hI0 := hIso' V0 Metric.isOpen_ball hV0s
  have hAn0 : ∀ {d s}, opModIsAnalytic d W s → opModIsAnalytic d W0 s :=
    fun hs => s33a2_opMod_mono (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic hW0s hs
  have hLiftFib : ∀ {s1 s2 : H1SymbolSection W}, H1SymbolFiberRel O 0 i U W p s1 s2 →
      opModPrincipal 0 (iso s1.val) p.1 p.2 = opModPrincipal 0 (iso s2.val) p.1 p.2 := fun {s1 s2} hRel => by
    cases hRel with
    | agree h => exact (hI0.1 0 _ _ (hAn0 s1.property) (hAn0 s2.property) (s33a2_modEq_mono hW0s h)).1 0 p hpW0
    | lower u hu heq =>
        have h1 := (hI0.1 0 _ _ (hAn0 s1.property) (s33a2_opModAdd_an (hAn0 s2.property) (hAn0 u.property)) (s33a2_modEq_mono hW0s heq)).1 0 p hpW0
        have h2 := (hI0.2.1 0 _ _ (hAn0 s2.property) (hAn0 u.property)).1 0 p hpW0
        have h3 : (iso u.val) 0 p.1 p.2 = 0 := ((hI0.2.2.2.1 (-1) _ (hAn0 hu)).1).1 0 (by omega) p hpW0
        simpa [opModPrincipal, opModAdd, h3] using h1.trans h2
    | balance P hP u z ha' hb' =>
        have hP0 := s33a2_f1Z_mono hB2a 0 U (U ∩ U_s) P (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.1) hP
        have hIsoAct := hI0.2.2.2.2.2 (U ∩ U_s) r1 r2 hr1 (min_le_left _ _) hr2 (min_le_left _ _)
          (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.2) hMap 0 0 P u.val hP0 (hAn0 u.property)
        have hStAn : f1ZIsAnalytic 0 (h3Tube V0 r1 r2) (st P) :=
          ((hStSh (U ∩ U_s) (h3Tube V0 r1 r2) (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.2)
            (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic
            (fun _ ⟨a1, b1, c1, d1, e1⟩ => ⟨a1, hV0s b1, lt_of_lt_of_le c1 (min_le_left _ _), lt_of_lt_of_le d1 (min_le_left _ _), lt_of_lt_of_le e1 (min_le_left _ _)⟩) hMap).2.2.2.2.1 0 P hP0).1
        have hStdAn : opModIsAnalytic 0 W0 (O.modAct 0 i P u.val) := by
          have hEqOn : opModEqOn W0 (O.modAct 0 i P u.val) (opModAdd s1.val (opModSmul (-1) z.val)) := fun d' pt hpt' => by
            have h := ha' d' pt (hW0s hpt'); simp only [opModAdd, opModSmul] at h ⊢; rw [h]; ring
          have hA2 := s33a2_opModAdd_an (hAn0 s1.property) (s33a2_opModSmul_an (-1) (hAn0 z.property))
          exact ⟨fun k hk pt hpt' => by rw [hEqOn k pt hpt']; exact hA2.1 k hk pt hpt', hA2.2.1, hA2.2.2.1, hA2.2.2.2.1,
            fun r => ⟨fun qt hqt => ((hA2.2.2.2.2.1 r).1 qt hqt).congr (Filter.eventually_of_mem (hA2.2.1.mem_nhds hqt) fun q' hq' => (hEqOn _ _ hq').symm),
              fun qt hqt c hc => by change O.modAct 0 i P u.val (0 - r) _ _ = c ^ (0 - (r : ℤ)) * O.modAct 0 i P u.val (0 - r) _ _; rw [hEqOn _ _ (hA2.2.2.1 qt hqt c hc), hEqOn _ _ hqt]; exact (hA2.2.2.2.2.1 r).2 qt hqt c hc⟩,
            fun K hKc hK => let ⟨M, A, hM, hA, hG⟩ := hA2.2.2.2.2.2 K hKc hK
              ⟨M, A, hM, hA, fun r qt hqt => by change ‖O.modAct 0 i P u.val (0 - r) _ _‖ ≤ _; rw [hEqOn _ _ (hK hqt)]; exact hG r qt hqt⟩⟩
        have hLHS := ((hI0.1 0 _ _ (hAn0 s1.property) (s33a2_opModAdd_an (hAn0 z.property) hStdAn) (s33a2_modEq_mono hW0s ha')).1 0 p hpW0).trans
          ((hI0.2.1 0 _ _ (hAn0 z.property) hStdAn).1 0 p hpW0)
        have hRHS := ((hI0.1 0 _ _ (hAn0 s2.property) (s33a2_opModAdd_an (hAn0 z.property) (s33a2_opModSmul_an _ (hAn0 u.property))) (s33a2_modEq_mono hW0s hb')).1 0 p hpW0).trans
          ((hI0.2.1 0 _ _ (hAn0 z.property) (s33a2_opModSmul_an _ (hAn0 u.property))).1 0 p hpW0)
        have hSm := (hI0.2.2.1 0 (f1Principal 0 P (h1SymbolSkyLift O 0 i p)) u.val (hAn0 u.property)).1 0 p hpW0
        have hEqG := hB2a.1.2.2 V0 r1 r2 W0 0 0 (st P) (iso u.val) Metric.isOpen_ball hr1 hr2 (s33a2_cone_open Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩) hStAn (hI0.2.2.2.1 0 _ (hAn0 u.property)).1
        have hPr := (hB2a.2.2.1 (h3Tube V0 r1 r2) W0 (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hr1], by simp [hr2], by simp [hr2]⟩)).2.2.2.2.2.2.2.2
          (st P) (iso u.val) hStAn (hI0.2.2.2.1 0 _ (hAn0 u.property)).1 p hpW0
        have hStPr : f1Principal 0 (st P) (![0, p.1.1, p.1.2], ![p.2, 0, 0]) = f1Principal 0 P (h1SymbolSkyLift O 0 i p) := by
          have hpT : (![0, p.1.1, p.1.2], ![p.2, 0, 0]) ∈ h3Tube V0 r1 r2 := ⟨hpt, by simpa [h3BaseQ] using hpW0.1, by simp [hr1], by simp [hr2], by simp [hr2]⟩
          have h1 := ((hStSh (U ∩ U_s) (h3Tube V0 r1 r2) (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.2)
            (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic
            (fun _ ⟨a1, b1, c1, d1, e1⟩ => ⟨a1, hV0s b1, lt_of_lt_of_le c1 (min_le_left _ _), lt_of_lt_of_le d1 (min_le_left _ _), lt_of_lt_of_le e1 (min_le_left _ _)⟩)
            hMap).2.2.2.2.1 0 P hP0).2 _ hpT
          obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨⟨hpt, hV0s hpT.2.1, lt_of_lt_of_le hpT.2.2.1 (min_le_left _ _), lt_of_lt_of_le hpT.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hpT.2.2.2.2 (min_le_left _ _)⟩, rfl, rfl, rfl, hpt⟩
          rw [h1]; dsimp only; rw [hEq]
          have hBaseEq : (h3BaseQ (![0, p.1.1, p.1.2], ![p.2, 0, 0]) 0, h3BaseQ (![0, p.1.1, p.1.2], ![p.2, 0, 0]) 1) = p.1 := by simp [h3BaseQ]
          rw [hBaseEq]
          have hScale : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 p.1) i) t' =
              ((h1SymbolSkyLift O 0 i p).1, (t' * p.2⁻¹) • (h1SymbolSkyLift O 0 i p).2) := by
            unfold h1SymbolSkyLift; rw [s33a2_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ hpt, mul_one]
          rw [hScale]; have hHom := (hP.2.2.2.1 0).2 (h1SymbolSkyLift O 0 i p) (hL.2.2.2.2.2.2 p hpW).2 (t' * p.2⁻¹) (mul_ne_zero ht' (inv_ne_zero hpt))
          simpa [f1Principal, f1ZPiece, f1Piece, f1ToDrop] using hHom
        have hActEq : opModPrincipal 0 (iso (O.modAct 0 i P u.val)) p.1 p.2 =
            f1Principal 0 P (h1SymbolSkyLift O 0 i p) * opModPrincipal 0 (iso u.val) p.1 p.2 := by
          change (iso (O.modAct 0 i P u.val)) 0 p.1 p.2 = _
          rw [hIsoAct 0 p hpW0, ← hEqG 0 p hpW0]; exact hPr.trans (by rw [hStPr])
        change (iso s1.val) 0 p.1 p.2 = (iso s2.val) 0 p.1 p.2
        rw [hLHS, hRHS]; simp only [opModAdd, hSm, opModSmul]
        rw [show (iso (O.modAct 0 i P u.val)) 0 p.1 p.2 = f1Principal 0 P (h1SymbolSkyLift O 0 i p) * (iso u.val) 0 p.1 p.2 from hActEq]
  have hFibEq : opModPrincipal 0 (iso v.val) p.1 p.2 = opModPrincipal 0 (iso w.val) p.1 p.2 :=
    congrArg (Quot.lift (fun s : H1SymbolSection W => opModPrincipal 0 (iso s.val) p.1 p.2) (fun _ _ hr => hLiftFib hr)) hFib
  have hA := (hI0.1 0 _ _ (s33a2_opMod_mono (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic (hW0s.trans hWa) a.rep.property) (hAn0 v.property) (s33a2_modEq_mono hW0s ha)).1 0 p hpW0
  have hB := (hI0.1 0 _ _ (s33a2_opMod_mono (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic (hW0s.trans hWb) b.rep.property) (hAn0 w.property) (s33a2_modEq_mono hW0s hb)).1 0 p hpW0
  exact hA.trans (hFibEq.trans hB.symm)

private lemma s33a2_atlas_same_index_read {Lam : ℂ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} (hO : IsIndependentOperatorObjectV2 Lam O)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r)
    {a b : α} (hab : C.index a = C.index b) (hXa : (0 : MPt) ∈ C.X a) (hXb : (0 : MPt) ∈ C.X b)
    {p : (ℂ × ℂ) × ℂ} (ha : p ∈ h1SymbolCone (C.V a)) (hb : p ∈ h1SymbolCone (C.V b))
    (rep : H1RootGermRepV1 O 0 (C.index a) p) :
    h1GermAngularReadV1 (C.line a) 0 hXa p ha (Quot.mk _ rep) =
      h1GermAngularReadV1 (C.line b) 0 hXb p hb (Quot.mk _ (hab ▸ rep)) := by
  have hMod0 := s33a2_modAt0 hO
  let W0 := rep.W ∩ h1SymbolCone (C.V a ∩ C.V b)
  have hW0o : IsOpen W0 := rep.lift.2.2.2.1.inter (s33a2_cone_open ((C.open_angle a).inter (C.open_angle b)))
  have hW0c : ∀ pt ∈ W0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W0 :=
    fun _ h => ⟨h.2.2, fun _ hc => ⟨(rep.lift.2.2.2.2.1 _ h.1).2 _ hc, h.2.1, mul_ne_zero hc h.2.2⟩⟩
  have hpW0 : p ∈ W0 := ⟨rep.at_point, ⟨ha.1, hb.1⟩, ha.2⟩
  have hL0 : OpModDomLiftsInto O 0 (C.index a) rep.U W0 :=
    ⟨rep.lift.1, rep.lift.2.1, rep.lift.2.2.1, hW0o, hW0c, fun _ h => rep.lift.2.2.2.2.2.1 h.1, fun _ h => rep.lift.2.2.2.2.2.2 _ h.1⟩
  have hDomSelf : ∀ pt ∈ W0, pt ∈ opModDomOv O 0 (C.index a) (C.index a) := fun pt hpt => by
    have hL := hL0.2.2.2.2.2.2 pt hpt; have hD := hL0.2.2.2.2.2.1 hpt
    have hOOp : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 pt.1) (C.index a)) pt.2 ∈ O.OOp (C.index a) (C.index a) :=
      (hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.1.choose_spec.1)
        (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 pt.1 pt.2 (hW0c _ hpt).1).2.1 _ _ hL.1 hL.1
    exact ⟨hD, fun h => (h rfl).elim, fun h => (h rfl).elim, hL.1, hL.1, hOOp, by simpa [p1p1Coord, p1FactorCoord] using hD⟩
  have hOvSelf : OpModOvPair O 0 (C.index a) (C.index a) W0 W0 :=
    ⟨hW0o, hW0c, hDomSelf, hW0o, hW0c, hDomSelf, fun pt hpt => by simpa [p1p1Coord, p1FactorCoord] using hpt⟩
  have hRepAn := s33a2_opMod_mono hW0o hW0c (fun _ h => h.1) rep.rep.property
  have hTauEq : opModEqOn W0 (O.tauMod 0 (C.index a) (C.index a) rep.rep.val) rep.rep.val :=
    hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.index a) W0 0 rep.rep.val hOvSelf hRepAn
  have hTauAn : opModIsAnalytic 0 W0 (O.tauMod 0 (C.index a) (C.index a) rep.rep.val) :=
    (hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.index a) (C.index a) W0 W0 hOvSelf).2.2.2 0 _ hRepAn
  have hAng := C.angular a b 0 hXa hXb rep.U rep.U W0 W0 (hab ▸ hOvSelf) hL0 (hab ▸ hL0)
    (fun _ h => ⟨h.2.1.1, h.2.2⟩) (fun _ h => ⟨h.2.1.2, h.2.2⟩) p p (by simp [hab, p1p1Coord, p1FactorCoord]) hpW0 hpW0 ha hb ⟨rep.rep.val, hRepAn⟩ (hab ▸ hTauAn)
  have hRoot1 : O.rootTrans (C.index a) (C.index b) 0 (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 p.1 = 1 := by
    rw [← hab]
    exact (hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.2.2.2.1 (C.index a) _ _ 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1) p.1 (hL0.2.2.2.2.2.2 p hpW0).1).1
  rw [hRoot1, one_mul] at hAng
  have hEq1 : (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := C.index a) (p := p)) rep : H1RootGermV1 O 0 (C.index a) p) =
      Quot.mk _ ⟨rep.U, W0, hL0, hpW0, ⟨O.tauMod 0 (C.index a) (C.index b) rep.rep.val, hab ▸ hTauAn⟩⟩ :=
    Quot.sound ⟨rep.U, W0, hL0, hpW0, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h.1, Set.Subset.rfl,
      ⟨rep.rep.val, hRepAn⟩, ⟨O.tauMod 0 (C.index a) (C.index b) rep.rep.val, hab ▸ hTauAn⟩, s33a2_modEq_refl _, s33a2_modEq_refl _,
      Quot.sound (H1SymbolFiberRel.agree (s33a2_modEq_symm (by simpa [hab] using hTauEq)))⟩
  have hEq2 : ∀ (j : ι) (hj : C.index a = j),
      (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := j) (p := p)) ⟨rep.U, W0, hj ▸ hL0, hpW0, ⟨rep.rep.val, hRepAn⟩⟩ : H1RootGermV1 O 0 j p) =
      Quot.mk _ (hj ▸ rep) := by
    rintro _ rfl
    exact Quot.sound ⟨rep.U, W0, hL0, hpW0, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h.1,
      ⟨rep.rep.val, hRepAn⟩, ⟨rep.rep.val, hRepAn⟩, s33a2_modEq_refl _, s33a2_modEq_refl _, rfl⟩
  rw [hEq1, hAng, hEq2 (C.index b) hab]

private lemma s33a2_readConj (hTr : T_h_4c2d_real_structure_transport_v1)
    {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (hC_conj_read : ∀ (a : α) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (Cbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
      v.W ⊆ h1SymbolCone (Cbar.V a) →
      h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
        star ((C0.line a).frame.line (0, s33a2_conjQ (h1ProjectiveAngleV1 p)) 1 *
          opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))
    (hC_idx : ∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧ Cbar.V a = s33a2_conjQ ⁻¹' C0.V a)
    (hNuConj : ∀ I z, h1ProjectiveFlatReadV1 (Cbar.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) = star (h1ProjectiveFlatReadV1 (C0.flat 0) I z))
    (a : α) (I : F1ConeCoverIdx) (z : F1QuadricPt)
    (hp : h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z) ∈ h1SymbolCone (Cbar.V a))
    (r : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hW : r.W ⊆ h1SymbolCone (Cbar.V a)) :
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) (Cbar.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) hp (Quot.mk _ r) =
    star (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 ((hC_idx a).2.2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I z
      (by rw [← s33a2_conjModPt_invol (h1RootOpMarkV1 I z), ← s33a2_h1RootOpMark_conj]
          exact ⟨by simpa [(hC_idx a).2.2.2, s33a2_conjQ, h1ProjectiveAngleV1, s33a2_conjModPt, conjAngular] using hp.1, star_ne_zero.mpr hp.2⟩)
      (Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, by simpa [s33a2_sigma_zero, (hC_idx a).1] using s33a2_conj_lift r.lift,
        by simpa [s33a2_h1RootOpMark_conj, opConjModDom, s33a2_conjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)) := by
  unfold h1GermSlitReadV1
  have hMk : s33a2_conjModPt (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)) = h1RootOpMarkV1 I z := by
    rw [s33a2_h1RootOpMark_conj, s33a2_conjModPt_invol]
  have h1 := hC_conj_read a 0 ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) _ hp r hW
  have hp0 : h1RootOpMarkV1 I z ∈ h1SymbolCone (C0.V a) := by
    rw [← hMk]; exact ⟨by simpa [(hC_idx a).2.2.2, s33a2_conjQ, h1ProjectiveAngleV1, s33a2_conjModPt, conjAngular] using hp.1, star_ne_zero.mpr hp.2⟩
  have h2 := (C0.line a).model_reads 0 ((hC_idx a).2.2.1.symm ▸ Set.mem_univ (0 : MPt)) (h1RootOpMarkV1 I z) hp0
    ⟨f1ConjPhaseSet r.U, opConjModDom r.W, by simpa [s33a2_sigma_zero, (hC_idx a).1] using s33a2_conj_lift r.lift,
      by simpa [s33a2_h1RootOpMark_conj, opConjModDom, s33a2_conjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩
    (fun _ h => ⟨by simpa [(hC_idx a).2.2.2, s33a2_conjQ, conjAngular] using (hW h).1, star_ne_zero.mp (hW h).2⟩)
  have hAngEq : h1ProjectiveAngleV1 (h1RootOpMarkV1 I z) = s33a2_conjQ (h1ProjectiveAngleV1 (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z))) := by
    rw [← hMk]; rfl
  have hLin : ∀ w : ℂ, (C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z)) w =
      (C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z)) 1 * w :=
    fun w => by simpa [smul_eq_mul, mul_comm] using ((C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z))).map_smul w 1
  have hAng1 : h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cbar ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) _ hp (Quot.mk _ r) =
      star (h1GermAngularReadV1 (h4SingleRootSliceLineV1 C0 ((hC_idx a).2.2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) (h1RootOpMarkV1 I z) hp0
        (Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, by simpa [s33a2_sigma_zero, (hC_idx a).1] using s33a2_conj_lift r.lift,
          by simpa [s33a2_h1RootOpMark_conj, opConjModDom, s33a2_conjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)) := by
    change h1GermAngularReadV1 (Cbar.line a) 0 ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) _ hp (Quot.mk _ r) = _
    rw [h1]; congr 1
    change _ = (C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z)) ((C0.line a).model 0 _ (h1RootOpMarkV1 I z) hp0 _)
    rw [h2, hLin, hAngEq]; congr 1; dsimp only
    have hP1 : (h1RootOpMarkV1 I z).1 = conjAngular (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)).1 := by rw [← hMk]
    have hP2 : (h1RootOpMarkV1 I z).2 = star (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)).2 := by rw [← hMk]
    rw [hP1, hP2]
  rw [hAng1, hNuConj I z, ← star_mul']

/-! ### Section 4: Part (2) Paired Contact-Factor Cancellation & Principal-Symbol-1 Identity -/

private lemma s33a2_factor1
    {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
    {O_p O_pbar : IndependentOperatorTuple ι}
    {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
    {chartSwapBar : ι → ι} {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
    (hOp : IsIndependentOperatorObjectV2 Lam O_p) (hObarP : IsIndependentOperatorObjectV2 Lam (conjOpTuple O_pbar))
    (hOpbar : IsIndependentOperatorObjectV2 (star Lam) O_pbar) (hObarPbar : IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O_p))
    (hJpbar : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_p)) (opToCalibratedAffine O_pbar) (conjCalibratedAffineHom J_aff_p))
    (hBaseP : (conjCalibratedAffineHom J_aff_pbar).base 0 = 0)
    (hBasePbar : (conjCalibratedAffineHom J_aff_p).base 0 = 0)
    {C_p0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i)}
    {C_pbar0 : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i)}
    {Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O_pbar) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_pbar).modDom 0 i)}
    {Cbar_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O_p) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_p).modDom 0 i)}
    (j : ι) (q0 : ℂ × ℂ) (t0 : ℂ) (hpt0_dom : (q0, t0) ∈ O_p.modDom 0 j)
    (hq0_Dsq : f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1 ∈
      opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j)
    (hq0_in_O : AtlasInChart O_p.OY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j)
    (R1 : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_p) (k := k_pbar) Cbar_pbar (s33a2_castAtlasBase hBasePbar.symm C_pbar0))
    (R2 : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_pbar) (k := k_p) Cbar_p (s33a2_castAtlasBase hBaseP.symm C_p0))
    (hR1i : R1.P.i = j) (hR1j : R1.P.j = chartSwapBar j) (hR2i : R2.P.i = chartSwapBar j) (hR2j : R2.P.j = j)
    (hC_mid : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap (conjOpTuple O_pbar) (conjCalibratedAffineHom J_aff_pbar) (chartSwapBar j) j
      (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1))) =
      atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))) (chartSwapBar j))
    (hQ_mid : (conjOpTuple O_pbar).Q 0 ((conjOpTuple O_pbar).modPatch (chartSwapBar j)).1 ((conjOpTuple O_pbar).modPatch (chartSwapBar j)).2
        (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1) =
      conjAtlasPt (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))))
    (hq_mid_tgt : (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1), (1 : ℂ)) ∈
      h4ModTgtAtV1 (conjOpTuple O_p) O_pbar (conjCalibratedAffineHom J_aff_p) 0 j (chartSwapBar j))
    (r_loc : ℝ) (hr_loc : 0 < r_loc)
    (hR1_angle_back : ∀ u : H3ModQ, u ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc →
      s33a2_conjQ (R2.P.angle u) ∈ R1.window → R1.P.angle (s33a2_conjQ (R2.P.angle u)) = s33a2_conjQ u)
    (hq_mid_in_R1 : (![(conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).1,
      (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).2] : H3ModQ) ∈ R1.window) :
    ((O_p.coneFrame ((conjCalibratedAffineHom J_aff_pbar).base 0) / (conjOpTuple O_pbar).coneFrame 0) * R2.contactFactor ![q0.1, q0.2]) *
      star ((O_pbar.coneFrame ((conjCalibratedAffineHom J_aff_p).base 0) / (conjOpTuple O_p).coneFrame 0) *
        R1.contactFactor ![(conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).1,
          (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).2]) = 1 := by
  let Obar_p := conjOpTuple O_pbar; let Obar_pbar := conjOpTuple O_p
  let J_rev_p := conjCalibratedAffineHom J_aff_pbar; let J_rev_pbar := conjCalibratedAffineHom J_aff_p
  have hMod0P := s33a2_modAt0 hOp; have hMod0Pbar := s33a2_modAt0 hOpbar
  have hR1spec := R1.P.spec
  set q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
  set q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
  have hUnitProd : J_rev_p.unit (chartSwapBar j) j (atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1)) (chartSwapBar j)) *
      star (J_rev_pbar.unit j (chartSwapBar j) (atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j)) = 1 := by
    let q1 : F1PhasePt := f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1
    have hq1_p0 : q1.2 0 = 1 := rfl
    have hY1 : atlasCoord Obar_p.phiY (J_rev_p.fInv (j, f1PhaseToContact q1)) (chartSwapBar j) =
        atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1)) (chartSwapBar j) := by
      have := congrArg conjVec hC_mid
      rw [s33a2_phaseToContact_conj, s33a2_conjVec_invol] at this
      have hp_ne : (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q1).2 0 ≠ 0 :=
        (hObarP.2.2.2.2.1 (chartSwapBar j)).1 (interior_subset hq0_Dsq).1.2.2.2
      have hPC : f1PhaseToContact (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q1) =
          atlasCoord Obar_p.phiY (J_rev_p.fInv (j, f1PhaseToContact q1)) (chartSwapBar j) :=
        s33a2_phaseToContact_contactToPhase _ (by simpa [opCompPhaseMap, f1ContactToPhase] using hp_ne)
      rw [← hPC, this, hQ_mid]; simp [Obar_p, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2_conjVec_invol]
    have hY2 : atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q1)))) j =
        atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j := by
      rw [hC_mid]
      have hBack := hR1_angle_back ![q0.1, q0.2] (Metric.mem_ball_self hr_loc)
        (by rw [show s33a2_conjQ (R2.P.angle ![q0.1, q0.2]) = ![q_mid.1, q_mid.2] from by funext a; fin_cases a <;> rfl]; exact hq_mid_in_R1)
      have hMap1 := (hR1spec.2.2.2.2.2.2.2.1 ![q_mid.1, q_mid.2] (R1.in_parent hq_mid_in_R1)).2.2
      have hA1 : R1.P.angle ![q_mid.1, q_mid.2] = s33a2_conjQ ![q0.1, q0.2] := by
        rw [show (![q_mid.1, q_mid.2] : H3ModQ) = s33a2_conjQ q_s2 from by funext a; fin_cases a <;> rfl]; exact hBack
      rw [hR1i, hR1j, hA1] at hMap1
      obtain ⟨p1, hp1S, hp1V, hp1I⟩ := hJpbar.2.2.2.2.2.2.2.1 _ _ hMap1
      have hSame1 := s33a2_atlasSame_trans (s33a2_calObj hObarPbar).1.1
        (hJpbar.2.2.2.2.2.2.1.1 (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j)) p1
          (by simpa [hBasePbar, s33a2_phaseToContact_contactToPhase _ one_ne_zero] using hq_mid_tgt.1.2.2.2.1) hp1V
          (s33a2_atlasSame_trans (s33a2_calObj hOpbar).1.1 (s33a2_atlasSame_symm (s33a2_calObj hOpbar).1.1 ⟨by simpa [hBasePbar, AtlasInChart, opToCalibratedAffine] using hq_mid_tgt.1.2.1, rfl⟩) (by simpa [hBasePbar] using hp1S))) hp1I
      have hQu : Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0) = conjAtlasPt (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) := by
        simp [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2_sigma_zero, conjAngular]
      have hIn_u : AtlasInChart Obar_pbar.OY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j := by
        rw [hQu]; simpa [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, s33a2_conjVec_invol] using hq0_in_O
      exact (s33a2_atlasCoord_eq_of_same (s33a2_calObj hObarPbar).1.1 (by simpa [s33a2_conjQ, conjAngular] using hSame1) hIn_u).2
    have hSq : (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q1))).2 0 = (g5ConjPhasePt q1).2 0 :=
      congrArg (fun p : F1PhasePt => p.2 0) (interior_subset hq0_Dsq).2.2
    have hSq' : J_rev_pbar.unit j (chartSwapBar j) (atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j) *
        star (J_rev_p.unit (chartSwapBar j) j (atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1)) (chartSwapBar j))) = 1 := by
      have hL : (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q1))).2 0 =
          J_rev_pbar.unit j (chartSwapBar j) (atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q1)))) j) *
          star (J_rev_p.unit (chartSwapBar j) j (atlasCoord Obar_p.phiY (J_rev_p.fInv (j, f1PhaseToContact q1)) (chartSwapBar j)) * q1.2 0) := rfl
      have hR : (g5ConjPhasePt q1).2 0 = star (q1.2 0) := rfl
      rw [hL, hR, hY2, hY1, hq1_p0, mul_one, star_one] at hSq; exact hSq
    simpa [star_mul', mul_comm] using congrArg star hSq'
  obtain ⟨W_cf, hW_cf, _, _, _, _, _, _, _, _, _, _, _, _, _, hCFNe, _⟩ := hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W_cfb, hW_cfb, _, _, _, _, _, _, _, _, _, _, _, _, _, hCFNeb, _⟩ := hOpbar.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hConeNe : O_p.coneFrame 0 ≠ 0 := hCFNe 0 (mem_of_mem_nhds hW_cf)
  have hConeNeb : O_pbar.coneFrame 0 ≠ 0 := hCFNeb 0 (mem_of_mem_nhds hW_cfb)
  have hSky1 : O_p.skyFrame 0 j q0 ≠ 0 := (hMod0P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j (q0, t0) hpt0_dom).2
  have hSky2 : O_pbar.skyFrame 0 (chartSwapBar j) q_mid ≠ 0 :=
    (hMod0Pbar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (chartSwapBar j) (q_mid, 1) (hBasePbar ▸ hq_mid_tgt.1.1)).2
  have hR1a : R1.P.angle ![q_mid.1, q_mid.2] = ![star q0.2, star q0.1] := by
    have hb := hR1_angle_back ![q0.1, q0.2] (Metric.mem_ball_self hr_loc)
      (by rw [show s33a2_conjQ (R2.P.angle ![q0.1, q0.2]) = ![q_mid.1, q_mid.2] from by funext a; fin_cases a <;> rfl]; exact hq_mid_in_R1)
    have hqm_eq : s33a2_conjQ q_s2 = ![q_mid.1, q_mid.2] := by funext a; fin_cases a <;> rfl
    rw [← hqm_eq, hb]; rfl
  have hU2_ne : J_rev_p.unit (chartSwapBar j) j (atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1)) (chartSwapBar j)) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hUnitProd
  have hU1_inv : star (J_rev_pbar.unit j (chartSwapBar j) (atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j)) =
      (J_rev_p.unit (chartSwapBar j) j (atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1)) (chartSwapBar j)))⁻¹ :=
    eq_inv_of_mul_eq_one_right hUnitProd
  simp only [Obar_p, Obar_pbar, J_rev_p, J_rev_pbar, conjOpTuple, q_s2] at hU1_inv hU2_ne
  unfold H4RootedPhysicalSliceWindowV1.contactFactor
  simp only [hR2i, hR2j, hR1i, hR1j, hBaseP, hBasePbar, hR1a, Matrix.cons_val_zero, Matrix.cons_val_one, conjOpTuple, s33a2_sigma_zero,
    star_mul', star_div₀, star_inv₀, star_star, show (star q0.2, star q0.1) = conjAngular q0 from rfl]
  rw [hU1_inv, show conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1) = q_mid from rfl,
    show (q_mid.1, q_mid.2) = q_mid from rfl, show (q0.1, q0.2) = q0 from rfl,
    show conjAngular (conjAngular q0) = q0 from by simp [conjAngular]]
  field_simp [hConeNe, star_ne_zero.mpr hConeNeb, hSky1, hSky2, star_ne_zero.mpr hSky2, hU2_ne]
  exact div_self (star_ne_zero.mpr hConeNeb)

private lemma s33a2_part2
    (hTr : T_h_4c2d_real_structure_transport_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
    {O_p O_pbar : IndependentOperatorTuple ι}
    {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
    {chartSwap chartSwapBar : ι → ι}
    {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
    {ZOp_p : ι → F1ZSym}
    {FMod_p FMod_pbar : ι → ι → OpModSec → OpModSec}
    (C_p0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i))
    (C_pbar0 : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i))
    (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O_pbar) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_pbar).modDom 0 i))
    (Cbar_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O_p) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_p).modDom 0 i))
    (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p) (fun _ => (conjCalibratedAffineHom J_aff_pbar).base 0) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i))
    (C_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar) (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i))
    (hOp : IsIndependentOperatorObjectV2 Lam O_p) (hObarP : IsIndependentOperatorObjectV2 Lam (conjOpTuple O_pbar))
    (hOpbar : IsIndependentOperatorObjectV2 (star Lam) O_pbar) (hObarPbar : IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O_p))
    (_hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (_hJp : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_pbar)) (opToCalibratedAffine O_p) (conjCalibratedAffineHom J_aff_pbar))
    (hJpbar : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_p)) (opToCalibratedAffine O_pbar) (conjCalibratedAffineHom J_aff_p))
    (hBaseP : (conjCalibratedAffineHom J_aff_pbar).base 0 = 0)
    (hBasePbar : (conjCalibratedAffineHom J_aff_p).base 0 = 0)
    (hCp0_std : h4RootSliceStandardAtV1 C_p0) (_hCpbar0_std : h4RootSliceStandardAtV1 C_pbar0)
    (hCp_eq : ∀ h0 : (conjCalibratedAffineHom J_aff_pbar).base 0 = 0, s33a2_castAtlasBase h0.symm C_p0 = C_p)
    (hCpbar_eq : ∀ h0 : (conjCalibratedAffineHom J_aff_p).base 0 = 0, s33a2_castAtlasBase h0.symm C_pbar0 = C_pbar)
    (hCbarP_flat : ∀ I z, Cbar_p.flat 0 I z = star (C_pbar0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hCbarPbar_flat : ∀ I z, Cbar_pbar.flat 0 I z = star (C_p0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hCbarP_read : ∀ (a : γBar) (s : MPt) (hs : s ∈ Cbar_p.X a) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar_p.V a)) (v : H1RootGermRepV1 (conjOpTuple O_pbar) 0 (Cbar_p.index a) pt),
      v.W ⊆ h1SymbolCone (Cbar_p.V a) →
      h1GermAngularReadV1 (Cbar_p.line a) s hs pt hp (Quot.mk _ v) =
        star ((C_pbar0.line a).frame.line (0, s33a2_conjQ (h1ProjectiveAngleV1 pt)) 1 *
          opModPrincipal 0 (C_pbar0.standard a 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2)))
    (hCbarPbar_read : ∀ (a : γ) (s : MPt) (hs : s ∈ Cbar_pbar.X a) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar_pbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O_p) 0 (Cbar_pbar.index a) pt),
      v.W ⊆ h1SymbolCone (Cbar_pbar.V a) →
      h1GermAngularReadV1 (Cbar_pbar.line a) s hs pt hp (Quot.mk _ v) =
        star ((C_p0.line a).frame.line (0, s33a2_conjQ (h1ProjectiveAngleV1 pt)) 1 *
          opModPrincipal 0 (C_p0.standard a 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2)))
    (hCbarP_idx : ∀ a : γBar, Cbar_p.index a = C_pbar0.index a ∧ Cbar_p.X a = Set.univ ∧ C_pbar0.X a = Set.univ ∧ Cbar_p.V a = s33a2_conjQ ⁻¹' C_pbar0.V a)
    (hCbarPbar_idx : ∀ a : γ, Cbar_pbar.index a = C_p0.index a ∧ Cbar_pbar.X a = Set.univ ∧ C_p0.X a = Set.univ ∧ Cbar_pbar.V a = s33a2_conjQ ⁻¹' C_p0.V a)
    (hZSpec : ∀ j : ι, g5IsNormalizedUnitary (opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j) (ZOp_p j))
    (j : ι) (q0 : ℂ × ℂ) (t0 : ℂ) (ht0 : t0 ≠ 0) (hpt0_dom : (q0, t0) ∈ O_p.modDom 0 j)
    (hq0_Dsq : f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1 ∈
      opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j)
    (hq0_in_O : AtlasInChart O_p.OY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j)
    (R1 : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_p) (k := k_pbar) Cbar_pbar C_pbar)
    (R2 : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_pbar) (k := k_p) Cbar_p C_p)
    (hR1i : R1.P.i = j) (hR1j : R1.P.j = chartSwapBar j) (hR2i : R2.P.i = chartSwapBar j) (hR2j : R2.P.j = j)
    (hR1c : R1.center = ![star (R2.P.angle ![q0.1, q0.2] 1), star (R2.P.angle ![q0.1, q0.2] 0)])
    (hq0_in_R2 : (![q0.1, q0.2] : H3ModQ) ∈ R2.window)
    (hSlit1 : h4GluedSliceWindowSlitMarkComparisonV1 R1 FMod_pbar)
    (hSlit2 : h4GluedSliceWindowSlitMarkComparisonV1 R2 FMod_p)
    (hC_mid : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap (conjOpTuple O_pbar) (conjCalibratedAffineHom J_aff_pbar) (chartSwapBar j) j
      (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1))) =
      atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))) (chartSwapBar j))
    (hQ_mid : (conjOpTuple O_pbar).Q 0 ((conjOpTuple O_pbar).modPatch (chartSwapBar j)).1 ((conjOpTuple O_pbar).modPatch (chartSwapBar j)).2
        (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1) =
      conjAtlasPt (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))))
    (hq_mid_tgt : (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1), (1 : ℂ)) ∈
      h4ModTgtAtV1 (conjOpTuple O_p) O_pbar (conjCalibratedAffineHom J_aff_p) 0 j (chartSwapBar j))
    (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt) (φ_st : F1PhasePt → F1PhasePt)
    (st : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec)
    (hV'o : IsOpen V') (hrZ' : 0 < rZ') (hrTh' : 0 < rTh')
    (hUso : IsOpen U_s) (hUsc : f1IsConic U_s) (hUsSub : U_s ⊆ O_p.UOp j)
    (hφAn : AnalyticOnNhd ℂ φ_st (h3Tube V' rZ' rTh')) (hφMap : Set.MapsTo φ_st (h3Tube V' rZ' rTh') U_s)
    (hφHom : ∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 → φ_st (q.1, c • q.2) = ((φ_st q).1, c • (φ_st q).2))
    (hφLam : ∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set, ∃ t' : ℂ, t' ≠ 0 ∧
      φ_st q = f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (h3BaseQ q 0, h3BaseQ q 1)) j) t')
    (hStSh : f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st)
    (hIso' : ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V' →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' m1 m2 → opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧ opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v → opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧ opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s → Set.MapsTo φ_st (h3Tube V'' rZ'' rTh'') U'' →
        ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v → opModEqOn W'' (iso (O_p.modAct 0 j P v)) (opStdModAct m d (st P) (iso v))))
    (hq0V' : (![q0.1, q0.2] : H3ModQ) ∈ V')
    (r_loc : ℝ) (hr_loc : 0 < r_loc)
    (hR1_angle_back : ∀ u ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc,
      s33a2_conjQ (R2.P.angle u) ∈ R1.window → R1.P.angle (s33a2_conjQ (R2.P.angle u)) = s33a2_conjQ u)
    (U_loc : Set F1PhasePt) (hUloc_o : IsOpen U_loc) (hUloc_c : f1IsConic U_loc)
    (hUloc_sub : U_loc ⊆ U_s ∩ opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j)
    (hL_loc : OpModDomLiftsInto O_p 0 j U_loc (h1SymbolCone (Metric.ball ![q0.1, q0.2] r_loc)))
    (hVloc_V' : Metric.ball ![q0.1, q0.2] r_loc ⊆ V')
    (_hVloc_Dsq : Metric.ball ![q0.1, q0.2] r_loc ⊆ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ opPairedRealDmodSqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j})
    (hVloc_R2 : Metric.ball ![q0.1, q0.2] r_loc ⊆ R2.window)
    (hVloc_R1 : Set.MapsTo R2.P.angle (Metric.ball ![q0.1, q0.2] r_loc) (s33a2_conjQ ⁻¹' R1.window))
    (hVs2_o : IsOpen (R2.P.angle '' Metric.ball ![q0.1, q0.2] r_loc))
    (hStepAn0 : opModIsAnalytic 0 (h1SymbolCone (Metric.ball ![q0.1, q0.2] r_loc))
      (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv opModGen0)))))) :
    opModPrincipal 0 (iso (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j))
      (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv opModGen0))))))) q0 t0 =
      opModPrincipal 0 opModGen0 q0 t0 := by
  have hCp_e := hCp_eq hBaseP; subst hCp_e
  have hCpbar_e := hCpbar_eq hBasePbar; subst hCpbar_e
  let Obar_p := conjOpTuple O_pbar; let Obar_pbar := conjOpTuple O_p
  let J_rev_p := conjCalibratedAffineHom J_aff_pbar; let J_rev_pbar := conjCalibratedAffineHom J_aff_p
  let C_p := s33a2_castAtlasBase hBaseP.symm C_p0; let C_pbar := s33a2_castAtlasBase hBasePbar.symm C_pbar0
  have hMod0P := s33a2_modAt0 hOp
  have hR1spec := R1.P.spec; have hR2spec := R2.P.spec
  set q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
  set q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
  let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
  let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
  let V_s2 : Set H3ModQ := R2.P.angle '' V_loc
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_s2
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_s2
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_loc
  have hI_loc := hIso' V_loc Metric.isOpen_ball hVloc_V'
  have hZ_loc := s33a2_f1Z_mono hB2a 0 _ U_loc _ hUloc_o hUloc_c (fun _ h => (hUloc_sub h).2) (hZSpec j).1
  have hZa_loc := s33a2_f1ZAdj_an hB2a 0 _ _ hZ_loc
  have hGen_an : opModIsAnalytic 0 W_loc opModGen0 := s33a2_opModGen0_an hB2a W_loc (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
  set v0 : OpModSec := isoInv opModGen0
  have hv0_an : opModIsAnalytic 0 W_loc v0 := (hI_loc.2.2.2.1 0 opModGen0 hGen_an).2
  obtain ⟨I2, z2, _, hz2, hMark2⟩ := s33a2_exists_slit_pt (O_p.modPatch j) q0 ht0
  obtain ⟨I1, z1, _, hz1, hMark1⟩ := s33a2_exists_slit_pt (O_pbar.modPatch (chartSwapBar j)) q_mid (star_ne_zero.mpr ht0)
  let I2bar := conjConeCoverIdx I2; let z2bar := conjQuadricPt z2
  let I1bar := conjConeCoverIdx I1; let z1bar := conjQuadricPt z1
  have hMark2bar : h1RootOpMarkV1 I2bar z2bar = (conjAngular q0, star t0) := by rw [s33a2_h1RootOpMark_conj, hMark2]
  have hMark1bar : h1RootOpMarkV1 I1bar z1bar = ((q_s2 0, q_s2 1), t0) := by
    rw [s33a2_h1RootOpMark_conj, hMark1]; simp [s33a2_conjModPt, q_mid, conjAngular]
  obtain ⟨U_s2, hL_s2_0⟩ := Cbar_p.lift R2.s 0 (by simp [(hCbarP_idx R2.s).2.1])
  obtain ⟨U_t2, hL_t2_0⟩ := C_p.lift R2.t (J_rev_p.base 0) R2.target_base
  obtain ⟨U_s1, hL_s1_0⟩ := Cbar_pbar.lift R1.s 0 (by simp [(hCbarPbar_idx R1.s).2.1])
  obtain ⟨U_t1, hL_t1_0⟩ := C_pbar.lift R1.t (J_rev_pbar.base 0) R1.target_base
  have hVs2_sub : V_s2 ⊆ R2.P.source ∩ Cbar_p.V R2.s := fun w ⟨u, hu, huw⟩ =>
    huw ▸ ⟨(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_R2 hu))).1, R2.in_source (hVloc_R2 hu)⟩
  have hL_s2 : OpModDomLiftsInto Obar_p 0 R2.P.i U_s2 W_s2 := by
    rw [← R2.source_index]; exact ⟨hL_s2_0.1, hL_s2_0.2.1, hL_s2_0.2.2.1, s33a2_cone_open hVs2_o, s33a2_cone_conic,
      fun _ h => hL_s2_0.2.2.2.2.2.1 ⟨(hVs2_sub h.1).2, h.2⟩, fun _ h => hL_s2_0.2.2.2.2.2.2 _ ⟨(hVs2_sub h.1).2, h.2⟩⟩
  have hL_t2 : OpModDomLiftsInto O_p (J_rev_p.base 0) R2.P.j U_t2 W_loc := by
    rw [← R2.target_index]; exact ⟨hL_t2_0.1, hL_t2_0.2.1, hL_t2_0.2.2.1, s33a2_cone_open Metric.isOpen_ball, s33a2_cone_conic,
      fun _ h => hL_t2_0.2.2.2.2.2.1 ⟨R2.in_target (hVloc_R2 h.1), h.2⟩, fun _ h => hL_t2_0.2.2.2.2.2.2 _ ⟨R2.in_target (hVloc_R2 h.1), h.2⟩⟩
  let V_t1 : Set H3ModQ := s33a2_conjQ ⁻¹' V_s2
  let V_s1 : Set H3ModQ := s33a2_conjQ ⁻¹' V_loc
  have hVt1_sub : V_t1 ⊆ R1.window := fun w ⟨u, hu, huw⟩ => by
    have h1 : w = s33a2_conjQ (R2.P.angle u) := by rw [huw, s33a2_conjQ_invol]
    rw [h1]; exact hVloc_R1 hu
  have hVs1_sub : V_s1 ⊆ R1.P.source ∩ Cbar_pbar.V R1.s := fun w hw => by
    have h1 : s33a2_conjQ (R2.P.angle (s33a2_conjQ w)) ∈ V_t1 := by
      show s33a2_conjQ (s33a2_conjQ (R2.P.angle (s33a2_conjQ w))) ∈ V_s2
      rw [s33a2_conjQ_invol]; exact Set.mem_image_of_mem R2.P.angle hw
    have h2 := hR1_angle_back (s33a2_conjQ w) hw (hVt1_sub h1)
    rw [s33a2_conjQ_invol] at h2; rw [← h2]; exact ⟨(hR1spec.2.2.2.2.2.2.2.1 _ (R1.in_parent (hVt1_sub h1))).1, R1.in_source (hVt1_sub h1)⟩
  have hMapR1_a : Set.MapsTo R1.P.angle V_t1 V_s1 := fun w ⟨u, hu, huw⟩ => by
    have h1 : w = s33a2_conjQ (R2.P.angle u) := by rw [huw, s33a2_conjQ_invol]
    rw [h1, hR1_angle_back u hu (h1 ▸ hVt1_sub ⟨u, hu, huw⟩)]; simpa [V_s1, s33a2_conjQ_invol] using hu
  have hMapR1_i : Set.MapsTo R1.P.angleInv V_s1 V_t1 := fun w hw => by
    have h1 : s33a2_conjQ (R2.P.angle (s33a2_conjQ w)) ∈ V_t1 := by
      show s33a2_conjQ (s33a2_conjQ (R2.P.angle (s33a2_conjQ w))) ∈ V_s2
      rw [s33a2_conjQ_invol]; exact Set.mem_image_of_mem R2.P.angle hw
    have h2 := hR1_angle_back (s33a2_conjQ w) hw (hVt1_sub h1)
    rw [s33a2_conjQ_invol] at h2
    have h3 := (hR1spec.2.2.2.2.2.2.2.1 _ (R1.in_parent (hVt1_sub h1))).2.1; rw [h2] at h3; rwa [h3]
  have hL_s1 : OpModDomLiftsInto Obar_pbar 0 R1.P.i U_s1 (h1SymbolCone V_s1) := by
    rw [← R1.source_index]; exact ⟨hL_s1_0.1, hL_s1_0.2.1, hL_s1_0.2.2.1, s33a2_cone_open (Metric.isOpen_ball.preimage s33a2_cont_conjQ), s33a2_cone_conic,
      fun _ h => hL_s1_0.2.2.2.2.2.1 ⟨(hVs1_sub h.1).2, h.2⟩, fun _ h => hL_s1_0.2.2.2.2.2.2 _ ⟨(hVs1_sub h.1).2, h.2⟩⟩
  have hL_t1 : OpModDomLiftsInto O_pbar (J_rev_pbar.base 0) R1.P.j U_t1 (h1SymbolCone V_t1) := by
    rw [← R1.target_index]; exact ⟨hL_t1_0.1, hL_t1_0.2.1, hL_t1_0.2.2.1, s33a2_cone_open (hVs2_o.preimage s33a2_cont_conjQ), s33a2_cone_conic,
      fun _ h => hL_t1_0.2.2.2.2.2.1 ⟨R1.in_target (hVt1_sub h.1), h.2⟩, fun _ h => hL_t1_0.2.2.2.2.2.2 _ ⟨R1.in_target (hVt1_sub h.1), h.2⟩⟩
  have hWs1_eq : h1SymbolCone V_s1 = W_s1 := by ext ⟨q, t⟩; simp [h1SymbolCone, V_s1, W_s1, W_loc, opConjModDom, conjAngular, s33a2_conjQ]
  have hWt1_eq : h1SymbolCone V_t1 = W_t1 := by ext ⟨q, t⟩; simp [h1SymbolCone, V_t1, W_t1, W_s2, opConjModDom, conjAngular, s33a2_conjQ]
  have hq_mid_in_R1 : (![q_mid.1, q_mid.2] : H3ModQ) ∈ R1.window := by
    rw [H4RootedPhysicalSliceWindowV1.window, hR1c]; exact Metric.mem_ball_self R1.positive_radius
  have hMark2bar_in_Vs1 : h1RootOpMarkV1 I2bar z2bar ∈ h1SymbolCone V_s1 := by
    rw [hMark2bar]; exact ⟨by show s33a2_conjQ (s33a2_conjQ ![q0.1, q0.2]) ∈ V_loc; rw [s33a2_conjQ_invol]; exact Metric.mem_ball_self hr_loc, star_ne_zero.mpr ht0⟩
  have hMark1_in_Vt1 : h1RootOpMarkV1 I1 z1 ∈ h1SymbolCone V_t1 := by
    rw [hMark1]; exact ⟨by change s33a2_conjQ ![q_mid.1, q_mid.2] ∈ V_s2; exact ⟨![q0.1, q0.2], Metric.mem_ball_self hr_loc, by funext a; fin_cases a <;> simp [s33a2_conjQ, q_mid, q_s2, conjAngular]⟩, star_ne_zero.mpr ht0⟩
  have hMark1bar_in_Ws2 : h1RootOpMarkV1 I1bar z1bar ∈ W_s2 := by
    rw [hMark1bar]; exact ⟨⟨![q0.1, q0.2], Metric.mem_ball_self hr_loc, by funext a; fin_cases a <;> rfl⟩, ht0⟩
  obtain ⟨hf1, hEqR1, _⟩ := hSlit1.2 ![q_mid.1, q_mid.2] hq_mid_in_R1
    V_s1 V_t1 (Metric.isOpen_ball.preimage s33a2_cont_conjQ) hVs1_sub (hVs2_o.preimage s33a2_cont_conjQ) hVt1_sub hMapR1_a hMapR1_i
    U_s1 U_t1 hL_s1 hL_t1 I2bar I1 z2bar z1 (s33a2_conjQuadric_slit.mpr hz2) hz1
    (by rw [hMark2bar]
        have hb := hR1_angle_back ![q0.1, q0.2] (Metric.mem_ball_self hr_loc) hq_mid_in_R1
        have hqm_eq : s33a2_conjQ q_s2 = ![q_mid.1, q_mid.2] := by funext a; fin_cases a <;> rfl
        rw [← hqm_eq, hb]; simp [s33a2_conjQ, conjAngular])
    (by rw [hMark1]; rfl) hMark2bar_in_Vs1 hMark1_in_Vt1
    ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩
  have hf1_conj : opModIsAnalytic 0 W_s2 (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))) := by
    have h1 : opModIsAnalytic 0 W_t1 (FMod_pbar R1.P.i R1.P.j (opModSecConj v0)) := hWt1_eq ▸ hf1
    simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 0 _ _ h1
  obtain ⟨hf2, hEqR2, _⟩ := hSlit2.2 ![q0.1, q0.2] hq0_in_R2 V_s2 V_loc hVs2_o hVs2_sub Metric.isOpen_ball hVloc_R2
    (fun _ h => Set.mem_image_of_mem R2.P.angle h)
    (fun _ ⟨u, hu, huw⟩ => by rw [← huw, (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_R2 hu))).2.1]; exact hu)
    U_s2 U_t2 hL_s2 hL_t2 I1bar I2 z1bar z2 (s33a2_conjQuadric_slit.mpr hz1) hz2
    (by rw [hMark1bar]) (by rw [hMark2]; rfl) hMark1bar_in_Ws2
    (by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩)
    ⟨opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩
  have hNuConjP : ∀ I z, h1ProjectiveFlatReadV1 (Cbar_p.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) = star (h1ProjectiveFlatReadV1 (C_pbar0.flat 0) I z) := fun I z => by
    have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
    have hIdx : conjConeCoverIdx ((false, false), false) = ((false, false), false) := rfl
    simp [h1ProjectiveFlatReadV1, hCbarP_flat, s33a2_conjIdx_invol, s33a2_conjQuad_invol, hCal, hIdx, star_div₀]
  have hNuConjPbar : ∀ I z, h1ProjectiveFlatReadV1 (Cbar_pbar.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) = star (h1ProjectiveFlatReadV1 (C_p0.flat 0) I z) := fun I z => by
    have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
    have hIdx : conjConeCoverIdx ((false, false), false) = ((false, false), false) := rfl
    simp [h1ProjectiveFlatReadV1, hCbarPbar_flat, s33a2_conjIdx_invol, s33a2_conjQuad_invol, hCal, hIdx, star_div₀]
  have hCastC_eq : ∀ {α' : Type} [Fintype α'] {O' : IndependentOperatorTuple ι}
      (C0' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O') (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 i))
      (x1 : MPt) (hx : (0 : MPt) = x1),
      (∀ a, (s33a2_castAtlasBase hx C0').index a = C0'.index a ∧ (s33a2_castAtlasBase hx C0').V a = C0'.V a) ∧
      (∀ I z, (s33a2_castAtlasBase hx C0').flat x1 I z = C0'.flat 0 I z) := by
    rintro _ _ _ _ _ rfl; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have hCC_p := hCastC_eq C_p0 (J_rev_p.base 0) hBaseP.symm
  have hCC_pbar := hCastC_eq C_pbar0 (J_rev_pbar.base 0) hBasePbar.symm
  have hSingleCbarIdx : ∀ {α' : Type} [Fintype α'] {O' : IndependentOperatorTuple ι}
      {Cb : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O') (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 i)}
      {a : α'} {j0 : ι} (hj : Cb.index a = j0) (hb : (0 : MPt) ∈ Cb.X a)
      (I : F1ConeCoverIdx) (z : F1QuadricPt) (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone (Cb.V a))
      (r : H1RootGermRepV1 O' 0 (Cb.index a) (h1RootOpMarkV1 I z)),
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cb hb hj) 0 (Set.mem_singleton _) (Cb.flat 0) I z hp (Quot.mk _ (hj ▸ r)) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cb hb rfl) 0 (Set.mem_singleton _) (Cb.flat 0) I z hp (Quot.mk _ r) := by
    rintro _ _ _ _ _ _ rfl _ _ _ _ _; rfl
  have hCastC_read : ∀ {α' : Type} [Fintype α'] {O' : IndependentOperatorTuple ι}
      (C0' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O') (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 i))
      (x1 : MPt) (hx : (0 : MPt) = x1) (a : α') (hb : x1 ∈ (s33a2_castAtlasBase hx C0').X a)
      (hb0 : (0 : MPt) ∈ C0'.X a) (j0 : ι) (hj : (s33a2_castAtlasBase hx C0').index a = j0)
      (I : F1ConeCoverIdx) (z : F1QuadricPt)
      (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone ((s33a2_castAtlasBase hx C0').V a))
      (hp0 : h1RootOpMarkV1 I z ∈ h1SymbolCone (C0'.V a))
      (r : H1RootGermRepV1 O' x1 j0 (h1RootOpMarkV1 I z)),
      ∃ r0 : H1RootGermRepV1 O' 0 (C0'.index a) (h1RootOpMarkV1 I z),
        r0.U = r.U ∧ r0.W = r.W ∧ r0.rep.val = r.rep.val ∧
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (s33a2_castAtlasBase hx C0') hb hj) x1 (Set.mem_singleton _) ((s33a2_castAtlasBase hx C0').flat x1) I z hp (Quot.mk _ r) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0' hb0 rfl) 0 (Set.mem_singleton _) (C0'.flat 0) I z hp0 (Quot.mk _ r0) := by
    rintro _ _ _ _ _ rfl _ _ _ _ rfl _ _ _ _ r; exact ⟨r, rfl, rfl, rfl, rfl⟩
  have hReadConjPbar := s33a2_readConj hTr Cbar_pbar C_p0 hCbarPbar_read hCbarPbar_idx hNuConjPbar
  have hReadConjP := s33a2_readConj hTr Cbar_p C_pbar0 hCbarP_read hCbarP_idx hNuConjP
  have hFactor1 := s33a2_factor1 hOp hObarP hOpbar hObarPbar hJpbar hBaseP hBasePbar j q0 t0 hpt0_dom hq0_Dsq hq0_in_O R1 R2
    hR1i hR1j hR2i hR2j hC_mid hQ_mid hq_mid_tgt r_loc hr_loc hR1_angle_back hq_mid_in_R1
  obtain ⟨fIso, hfIso⟩ := s33a2_germ_iso_read hB2a hV'o hrZ' hrTh' hUso hUsc hφAn hφMap hφHom hφLam hStSh hIso' (p := (q0, t0)) hq0V' ht0
  have hFl_ne2 : C_p0.flat 0 I2 z2 ≠ 0 := (C_p0.flat_iso 0 ⟨R2.t, by simp [(hCbarPbar_idx R2.t).2.2.1]⟩).2.1 I2 z2 hz2
  have hFl_ne1 : C_pbar0.flat 0 I1 z1 ≠ 0 := (C_pbar0.flat_iso 0 ⟨R1.t, by simp [(hCbarP_idx R1.t).2.2.1]⟩).2.1 I1 z1 hz1
  have hNu1_ne : h1ProjectiveFlatReadV1 (C_pbar0.flat 0) I1 z1 ≠ 0 :=
    div_ne_zero hFl_ne1 ((C_pbar0.flat_iso 0 ⟨R1.t, by simp [(hCbarP_idx R1.t).2.2.1]⟩).2.1 ((false, false), false) f1CalibratedConePt
      ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
  have hNu2_ne : h1ProjectiveFlatReadV1 (C_p0.flat 0) I2 z2 ≠ 0 :=
    div_ne_zero hFl_ne2 ((C_p0.flat_iso 0 ⟨R2.t, by simp [(hCbarPbar_idx R2.t).2.2.1]⟩).2.1 ((false, false), false) f1CalibratedConePt
      ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
  have hR2t_in : h1RootOpMarkV1 I2 z2 ∈ h1SymbolCone (C_p0.V R2.t) := by
    rw [hMark2]; exact ⟨(hCC_p.1 R2.t).2 ▸ R2.in_target hq0_in_R2, ht0⟩
  have hSlitInj : ∀ (g1 g2 : H1RootGermV1 O_p 0 (C_p0.index R2.t) (h1RootOpMarkV1 I2 z2)),
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in g1 =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in g2 → g1 = g2 := fun g1 g2 hEq => by
    unfold h1GermSlitReadV1 h1GermAngularReadV1 at hEq
    have h1 := mul_right_cancel₀ hNu2_ne hEq
    have h2 := ((h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I2 z2))).injective h1
    exact ((h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl).model 0 (Set.mem_singleton _) (h1RootOpMarkV1 I2 z2) hR2t_in).injective h2
  have hR2t_idx : C_p0.index R2.t = j := (hCC_p.1 R2.t).1.symm.trans (R2.target_index.trans hR2j)
  have hR1s_idx : C_p0.index R1.s = j := (hCbarPbar_idx R1.s).1.symm.trans (R1.source_index.trans hR1i)
  have hR1t_idx : C_pbar0.index R1.t = chartSwapBar j := (hCC_pbar.1 R1.t).1.symm.trans (R1.target_index.trans hR1j)
  have hR2s_idx : C_pbar0.index R2.s = chartSwapBar j := (hCbarP_idx R2.s).1.symm.trans (R2.source_index.trans hR2i)
  have hL_t2_0' : OpModDomLiftsInto O_p 0 (C_p0.index R2.t) U_t2 W_loc := by
    rw [hR2t_idx]; simpa [J_rev_p, hBaseP, hR2j] using hL_t2
  let repV0 : H1RootGermRepV1 O_p 0 (C_p0.index R2.t) (q0, t0) := ⟨U_t2, W_loc, hL_t2_0', ⟨Metric.mem_ball_self hr_loc, ht0⟩, ⟨v0, hv0_an⟩⟩
  let repSq : H1RootGermRepV1 O_p 0 (C_p0.index R2.t) (q0, t0) :=
    ⟨U_t2, W_loc, hL_t2_0', ⟨Metric.mem_ball_self hr_loc, ht0⟩, ⟨FMod_p R2.P.i R2.P.j (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))), hf2⟩⟩
  have hCastGerm : ∀ (j0 : ι) (hj : j0 = j) (p' : (ℂ × ℂ) × ℂ) (hp' : p' = (q0, t0)) (a b : H1RootGermRepV1 O_p 0 j0 (q0, t0)),
      (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := j0) (p := p')) (hp'.symm ▸ a) : H1RootGermV1 O_p 0 j0 p') = Quot.mk _ (hp'.symm ▸ b) →
      (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := j) (p := (q0, t0))) (hj ▸ a) : H1RootGermV1 O_p 0 j (q0, t0)) = Quot.mk _ (hj ▸ b) := by
    rintro _ rfl _ rfl _ _ h; exact h
  have hCastFields : ∀ {O' : IndependentOperatorTuple ι} {j0 j1 : ι} (hj : j0 = j1) {p0 : (ℂ × ℂ) × ℂ} (r : H1RootGermRepV1 O' 0 j0 p0),
      (hj ▸ r).U = r.U ∧ (hj ▸ r).W = r.W ∧ (hj ▸ r).rep.val = r.rep.val := by rintro _ _ _ rfl _ _; exact ⟨rfl, rfl, rfl⟩
  have hCastPtFields : ∀ {j0 : ι} {p0 p1 : (ℂ × ℂ) × ℂ} (hp : p0 = p1) (r : H1RootGermRepV1 O_p 0 j0 p0),
      (hp ▸ r).U = r.U ∧ (hp ▸ r).W = r.W ∧ (hp ▸ r).rep.val = r.rep.val := by rintro _ _ _ rfl _; exact ⟨rfl, rfl, rfl⟩
  have hReadV0_ne : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in
      (Quot.mk _ (hMark2.symm ▸ repV0)) ≠ 0 := by
    intro hZ
    let h0rep : H1RootGermRepV1 O_p 0 (C_p0.index R2.t) (q0, t0) :=
      ⟨U_t2, W_loc, hL_t2_0', ⟨Metric.mem_ball_self hr_loc, ht0⟩, ⟨fun _ _ _ => 0, s33a2_opModZero_an (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic⟩⟩
    have h0r : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in
        (Quot.mk _ (hMark2.symm ▸ h0rep)) = 0 := by
      unfold h1GermSlitReadV1 h1GermAngularReadV1
      have hM := (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl).model_reads 0 (Set.mem_singleton _) (h1RootOpMarkV1 I2 z2) hR2t_in
        (hMark2.symm ▸ h0rep) (fun _ h => by rw [(hCastPtFields hMark2.symm h0rep).2.1] at h; exact ⟨(hCC_p.1 R2.t).2 ▸ R2.in_target (hVloc_R2 h.1), h.2⟩)
      have hZsm : opModSmul (0 : ℂ) (fun _ _ _ => 0) = (fun _ _ _ => 0) := by funext _ _ _; simp [opModSmul]
      have hS0 := (hCp0_std R2.t (by simp [(hCbarPbar_idx R2.t).2.2.1]) V_loc Metric.isOpen_ball (fun _ h => (hCC_p.1 R2.t).2 ▸ R2.in_target (hVloc_R2 h))).2 0
        (fun _ _ _ => 0) (s33a2_opModZero_an (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic) 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
      rw [hZsm] at hS0; simp only [opModSmul, zero_mul] at hS0
      rw [hM]; simp only [h4SingleRootSliceLineV1, (hCastPtFields hMark2.symm h0rep).2.2, hMark2, h0rep, opModPrincipal, hS0, LinearEquiv.map_zero, zero_mul]
    have hQeq' := hCastGerm (C_p0.index R2.t) hR2t_idx (h1RootOpMarkV1 I2 z2) hMark2 repV0 h0rep (hSlitInj _ _ (hZ.trans h0r.symm))
    have hF := congrArg fIso hQeq'; rw [hfIso, hfIso, (hCastFields hR2t_idx repV0).2.2, (hCastFields hR2t_idx h0rep).2.2] at hF
    have hIsoV0 : opModPrincipal 0 (iso v0) q0 t0 = 1 := by
      have h := (hI_loc.2.2.2.2.1 0 opModGen0 hGen_an).2 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
      simpa [v0, opModPrincipal, opModGen0] using h
    have hIso0 : opModPrincipal 0 (iso (fun _ _ _ => 0)) q0 t0 = 0 := by
      have hZsm : opModSmul (0 : ℂ) (fun _ _ _ => 0) = (fun _ _ _ => 0) := by funext _ _ _; simp [opModSmul]
      have h := (hI_loc.2.2.1 0 0 (fun _ _ _ => 0) (s33a2_opModZero_an (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic)).1 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
      rw [hZsm] at h; simpa [opModPrincipal, opModSmul] using h
    simp [repV0, h0rep, hIsoV0, hIso0] at hF
  have hRead1_s : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar_pbar R1.source_base R1.source_index) 0 (Set.mem_singleton _) (Cbar_pbar.flat 0) I2bar z2bar
      ⟨(hVs1_sub hMark2bar_in_Vs1.1).2, hMark2bar_in_Vs1.2⟩
      (Quot.mk _ ⟨U_s1, h1SymbolCone V_s1, hL_s1, hMark2bar_in_Vs1, ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩⟩) =
      star (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in
        (Quot.mk _ (hMark2.symm ▸ repV0))) := by
    let r1s : H1RootGermRepV1 Obar_pbar 0 (Cbar_pbar.index R1.s) (h1RootOpMarkV1 I2bar z2bar) :=
      ⟨U_s1, h1SymbolCone V_s1, R1.source_index.symm ▸ hL_s1, hMark2bar_in_Vs1, ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩⟩
    have hR1s_cast : R1.source_index ▸ r1s = ⟨U_s1, h1SymbolCone V_s1, hL_s1, hMark2bar_in_Vs1,
        ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩⟩ := by
      have : ∀ (j0 : ι) (hj : Cbar_pbar.index R1.s = j0) (hL : OpModDomLiftsInto Obar_pbar 0 j0 U_s1 (h1SymbolCone V_s1))
          (hat : h1RootOpMarkV1 I2bar z2bar ∈ h1SymbolCone V_s1) (s : H1SymbolSection (h1SymbolCone V_s1)),
          (hj ▸ (⟨U_s1, h1SymbolCone V_s1, hj.symm ▸ hL, hat, s⟩ : H1RootGermRepV1 Obar_pbar 0 (Cbar_pbar.index R1.s) _)) = ⟨U_s1, h1SymbolCone V_s1, hL, hat, s⟩ := by
        rintro _ rfl _ _ _; rfl
      exact this R1.P.i R1.source_index hL_s1 _ _
    rw [← hR1s_cast]
    refine (hSingleCbarIdx R1.source_index R1.source_base I2bar z2bar _ r1s).trans ?_
    refine (hReadConjPbar R1.s I2 z2 _ r1s (fun _ h => ⟨(hVs1_sub h.1).2, h.2⟩)).trans ?_
    congr 1; unfold h1GermSlitReadV1; congr 1
    let r1c : H1RootGermRepV1 O_p 0 (C_p0.index R1.s) (h1RootOpMarkV1 I2 z2) :=
      ⟨f1ConjPhaseSet U_s1, opConjModDom (h1SymbolCone V_s1), by simpa [s33a2_sigma_zero, (hCbarPbar_idx R1.s).1] using s33a2_conj_lift r1s.lift,
        by show s33a2_conjModPt (h1RootOpMarkV1 I2 z2) ∈ h1SymbolCone V_s1; rw [← s33a2_h1RootOpMark_conj]; exact r1s.at_point,
        ⟨opModSecConj (opModSecConj v0), hTr.1.2.2.1 0 _ _ (hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an)⟩⟩
    have h2 := s33a2_atlas_same_index_read hOp C_p0 (hR1s_idx.trans hR2t_idx.symm) (by simp [(hCbarPbar_idx R1.s).2.2.1]) (by simp [(hCbarPbar_idx R2.t).2.2.1])
      (by rw [hMark2]; refine ⟨?_, ht0⟩
          have h := (hVs1_sub (show s33a2_conjQ ![q0.1, q0.2] ∈ V_s1 by show s33a2_conjQ (s33a2_conjQ ![q0.1, q0.2]) ∈ V_loc; rw [s33a2_conjQ_invol]; exact Metric.mem_ball_self hr_loc)).2
          rw [(hCbarPbar_idx R1.s).2.2.2] at h; simpa [s33a2_conjQ_invol] using h)
      hR2t_in r1c
    have hSameRep : (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := C_p0.index R2.t) (p := h1RootOpMarkV1 I2 z2)) ((hR1s_idx.trans hR2t_idx.symm) ▸ r1c) : H1RootGermV1 O_p 0 (C_p0.index R2.t) (h1RootOpMarkV1 I2 z2)) =
        Quot.mk _ (hMark2.symm ▸ repV0) := by
      have hW_eq : opConjModDom (h1SymbolCone V_s1) = W_loc := by rw [hWs1_eq, s33a2_opConjModDom_invol]
      have hC1 := hCastFields (hR1s_idx.trans hR2t_idx.symm) r1c
      have hC2 := hCastPtFields hMark2.symm repV0
      refine Quot.sound ⟨f1ConjPhaseSet U_s1 ∩ U_t2, W_loc,
        ⟨(s33a2_conjPhaseSet_open hL_s1.1).inter hL_t2_0'.1, fun _ h c hc => ⟨s33a2_conjPhaseSet_conic hL_s1.2.1 _ h.1 c hc, hL_t2_0'.2.1 _ h.2 c hc⟩,
          fun _ h => hL_t2_0'.2.2.1 h.2, s33a2_cone_open Metric.isOpen_ball, s33a2_cone_conic, hL_t2_0'.2.2.2.2.2.1,
          fun pt hpt => ⟨(hL_t2_0'.2.2.2.2.2.2 pt hpt).1,
            by have h1' := (s33a2_conj_lift (R1.source_index.symm ▸ hL_s1)).2.2.2.2.2.2 pt (hW_eq.symm ▸ hpt)
               simpa [s33a2_sigma_zero, (hCbarPbar_idx R1.s).1, hR1s_idx, hR2t_idx] using h1'.2,
            (hL_t2_0'.2.2.2.2.2.2 pt hpt).2⟩⟩,
        by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        fun _ h => hC1.1.symm ▸ h.1, fun _ h => hC2.1.symm ▸ h.2, by rw [hC1.2.1]; exact hW_eq.symm.subset, by rw [hC2.2.1],
        ⟨v0, hv0_an⟩, ⟨v0, hv0_an⟩, by rw [hC1.2.2]; simp [r1c, s33a2_opModSecConj_invol]; exact s33a2_modEq_refl _,
        by rw [hC2.2.2]; exact s33a2_modEq_refl _, rfl⟩
    change h1GermAngularReadV1 (C_p0.line R1.s) 0 _ _ _ (Quot.mk _ r1c) = h1GermAngularReadV1 (C_p0.line R2.t) 0 _ _ _ (Quot.mk _ (hMark2.symm ▸ repV0))
    rw [h2, hSameRep]
  let rT1_raw : H1RootGermRepV1 O_pbar (J_rev_pbar.base 0) R1.P.j (h1RootOpMarkV1 I1 z1) :=
    ⟨U_t1, h1SymbolCone V_t1, hL_t1, hMark1_in_Vt1, ⟨FMod_pbar R1.P.i R1.P.j (opModSecConj v0), hf1⟩⟩
  have hRead2_s : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar_p R2.source_base R2.source_index) 0 (Set.mem_singleton _) (Cbar_p.flat 0) I1bar z1bar
      ⟨(hVs2_sub hMark1bar_in_Ws2.1).2, hMark1bar_in_Ws2.2⟩
      (Quot.mk _ ⟨U_s2, W_s2, hL_s2, hMark1bar_in_Ws2, ⟨opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩⟩) =
      star (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_pbar R1.target_base R1.target_index) (J_rev_pbar.base 0) (Set.mem_singleton _) (C_pbar.flat (J_rev_pbar.base 0)) I1 z1
        (by rw [hMark1]; exact ⟨R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩)
        (Quot.mk _ rT1_raw)) := by
    let r2s : H1RootGermRepV1 Obar_p 0 (Cbar_p.index R2.s) (h1RootOpMarkV1 I1bar z1bar) :=
      ⟨U_s2, W_s2, R2.source_index.symm ▸ hL_s2, hMark1bar_in_Ws2, ⟨opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩⟩
    have hR2s_cast : R2.source_index ▸ r2s = ⟨U_s2, W_s2, hL_s2, hMark1bar_in_Ws2,
        ⟨opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩⟩ := by
      have : ∀ (j0 : ι) (hj : Cbar_p.index R2.s = j0) (hL : OpModDomLiftsInto Obar_p 0 j0 U_s2 W_s2)
          (hat : h1RootOpMarkV1 I1bar z1bar ∈ W_s2) (s : H1SymbolSection W_s2),
          (hj ▸ (⟨U_s2, W_s2, hj.symm ▸ hL, hat, s⟩ : H1RootGermRepV1 Obar_p 0 (Cbar_p.index R2.s) _)) = ⟨U_s2, W_s2, hL, hat, s⟩ := by
        rintro _ rfl _ _ _; rfl
      exact this R2.P.i R2.source_index hL_s2 _ _
    have hR1t_in0 : h1RootOpMarkV1 I1 z1 ∈ h1SymbolCone (C_pbar0.V R1.t) := by
      rw [hMark1]; exact ⟨(hCC_pbar.1 R1.t).2 ▸ R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩
    obtain ⟨rT1_0, hrT1_U, hrT1_W, hrT1_rep, hrT1_read⟩ :=
      hCastC_read C_pbar0 (J_rev_pbar.base 0) hBasePbar.symm R1.t R1.target_base (by simp [(hCbarP_idx R1.t).2.2.1]) R1.P.j R1.target_index I1 z1
        (by rw [hMark1]; exact ⟨R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩)
        hR1t_in0 rT1_raw
    rw [← hR2s_cast]
    refine (hSingleCbarIdx R2.source_index R2.source_base I1bar z1bar _ r2s).trans ?_
    refine (hReadConjP R2.s I1 z1 _ r2s (fun _ h => ⟨(hVs2_sub h.1).2, h.2⟩)).trans ?_
    rw [hrT1_read]; congr 1; unfold h1GermSlitReadV1; congr 1
    let r2c : H1RootGermRepV1 O_pbar 0 (C_pbar0.index R2.s) (h1RootOpMarkV1 I1 z1) :=
      ⟨f1ConjPhaseSet U_s2, opConjModDom W_s2, by simpa [s33a2_sigma_zero, (hCbarP_idx R2.s).1] using s33a2_conj_lift r2s.lift,
        by show s33a2_conjModPt (h1RootOpMarkV1 I1 z1) ∈ W_s2; rw [← s33a2_h1RootOpMark_conj]; exact r2s.at_point,
        ⟨opModSecConj (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))), hTr.1.2.2.1 0 _ _ hf1_conj⟩⟩
    have h2 := s33a2_atlas_same_index_read hOpbar C_pbar0 (hR2s_idx.trans hR1t_idx.symm) (by simp [(hCbarP_idx R2.s).2.2.1]) (by simp [(hCbarP_idx R1.t).2.2.1])
      (by have h := (hVs2_sub hMark1bar_in_Ws2.1).2; rw [(hCbarP_idx R2.s).2.2.2] at h
          show (h1ProjectiveAngleV1 (h1RootOpMarkV1 I1 z1) ∈ C_pbar0.V R2.s) ∧ (h1RootOpMarkV1 I1 z1).2 ≠ 0
          refine ⟨?_, hMark1_in_Vt1.2⟩
          have hA : s33a2_conjQ (h1ProjectiveAngleV1 (h1RootOpMarkV1 I1 z1)) = h1ProjectiveAngleV1 (h1RootOpMarkV1 I1bar z1bar) := by
            rw [hMark1, hMark1bar]; funext a; fin_cases a <;> simp [s33a2_conjQ, h1ProjectiveAngleV1, q_mid, q_s2, conjAngular]
          change s33a2_conjQ (h1ProjectiveAngleV1 (h1RootOpMarkV1 I1bar z1bar)) ∈ C_pbar0.V R2.s at h
          rwa [← hA, s33a2_conjQ_invol] at h)
      hR1t_in0 r2c
    have hSameRep : (Quot.mk (H1RootGermRelV1 (O := O_pbar) (x := 0) (i := C_pbar0.index R1.t) (p := h1RootOpMarkV1 I1 z1)) ((hR2s_idx.trans hR1t_idx.symm) ▸ r2c) : H1RootGermV1 O_pbar 0 (C_pbar0.index R1.t) (h1RootOpMarkV1 I1 z1)) =
        Quot.mk _ rT1_0 := by
      have hC1 := hCastFields (hR2s_idx.trans hR1t_idx.symm) r2c
      have hL_t1_0' : OpModDomLiftsInto O_pbar 0 (C_pbar0.index R1.t) U_t1 (h1SymbolCone V_t1) := by
        rw [hR1t_idx]; simpa [J_rev_pbar, hBasePbar, hR1j] using hL_t1
      refine Quot.sound ⟨f1ConjPhaseSet U_s2 ∩ U_t1, h1SymbolCone V_t1,
        ⟨(s33a2_conjPhaseSet_open hL_s2.1).inter hL_t1_0'.1, fun _ h c hc => ⟨s33a2_conjPhaseSet_conic hL_s2.2.1 _ h.1 c hc, hL_t1_0'.2.1 _ h.2 c hc⟩,
          fun _ h => hL_t1_0'.2.2.1 h.2, s33a2_cone_open (hVs2_o.preimage s33a2_cont_conjQ), s33a2_cone_conic, hL_t1_0'.2.2.2.2.2.1,
          fun pt hpt => ⟨(hL_t1_0'.2.2.2.2.2.2 pt hpt).1,
            by have hpt_W : pt ∈ W_t1 := hWt1_eq ▸ hpt
               have h1' := (s33a2_conj_lift (R2.source_index.symm ▸ hL_s2)).2.2.2.2.2.2 pt hpt_W
               simpa [s33a2_sigma_zero, (hCbarP_idx R2.s).1, hR2s_idx, hR1t_idx] using h1'.2,
            (hL_t1_0'.2.2.2.2.2.2 pt hpt).2⟩⟩,
        hMark1_in_Vt1, fun _ h => hC1.1.symm ▸ h.1, fun _ h => hrT1_U.symm ▸ h.2, by rw [hC1.2.1]; exact hWt1_eq.subset, by rw [hrT1_W],
        ⟨FMod_pbar R1.P.i R1.P.j (opModSecConj v0), hf1⟩, ⟨FMod_pbar R1.P.i R1.P.j (opModSecConj v0), hf1⟩,
        by rw [hC1.2.2]; simp [r2c, s33a2_opModSecConj_invol]; exact s33a2_modEq_refl _,
        by rw [hrT1_rep]; exact s33a2_modEq_refl _, rfl⟩
    change h1GermAngularReadV1 (C_pbar0.line R2.s) 0 _ _ _ (Quot.mk _ r2c) = h1GermAngularReadV1 (C_pbar0.line R1.t) 0 _ _ _ _
    rw [h2, hSameRep]
  let t1 : ℂ := h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_pbar R1.target_base R1.target_index) (J_rev_pbar.base 0) (Set.mem_singleton _) (C_pbar.flat (J_rev_pbar.base 0)) I1 z1
    (by rw [hMark1]; exact ⟨R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩) (Quot.mk _ rT1_raw)
  let t2 : ℂ := h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in
    (Quot.mk _ (hMark2.symm ▸ repSq))
  let s0 : ℂ := h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p0 (by simp [(hCbarPbar_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C_p0.flat 0) I2 z2 hR2t_in
    (Quot.mk _ (hMark2.symm ▸ repV0))
  have hT2_eq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C_p R2.target_base R2.target_index) (J_rev_p.base 0) (Set.mem_singleton _) (C_p.flat (J_rev_p.base 0)) I2 z2
      (by rw [hMark2]; exact ⟨R2.in_target hq0_in_R2, ht0⟩)
      (Quot.mk _ ⟨U_t2, W_loc, hL_t2, by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        ⟨FMod_p R2.P.i R2.P.j (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))), hf2⟩⟩) = t2 := by
    let rT2_raw : H1RootGermRepV1 O_p (J_rev_p.base 0) R2.P.j (h1RootOpMarkV1 I2 z2) :=
      ⟨U_t2, W_loc, hL_t2, by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        ⟨FMod_p R2.P.i R2.P.j (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))), hf2⟩⟩
    obtain ⟨rT2_0, hrT2_U, hrT2_W, hrT2_rep, hrT2_read⟩ :=
      hCastC_read C_p0 (J_rev_p.base 0) hBaseP.symm R2.t R2.target_base (by simp [(hCbarPbar_idx R2.t).2.2.1]) R2.P.j R2.target_index I2 z2
        (by rw [hMark2]; exact ⟨R2.in_target hq0_in_R2, ht0⟩) hR2t_in rT2_raw
    rw [hrT2_read]; congr 1
    have hC2 := hCastPtFields hMark2.symm repSq
    exact Quot.sound ⟨U_t2, W_loc, hL_t2_0', by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
      by rw [hrT2_U], by rw [hC2.1], by rw [hrT2_W], by rw [hC2.2.1],
      ⟨FMod_p R2.P.i R2.P.j (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))), hf2⟩,
      ⟨FMod_p R2.P.i R2.P.j (opModSecConj (FMod_pbar R1.P.i R1.P.j (opModSecConj v0))), hf2⟩,
      by rw [hrT2_rep]; exact s33a2_modEq_refl _, by rw [hC2.2.2]; exact s33a2_modEq_refl _, rfl⟩
  have hNuC : ∀ I z, h1ProjectiveFlatReadV1 (C_p.flat (J_rev_p.base 0)) I z = h1ProjectiveFlatReadV1 (C_p0.flat 0) I z := fun I z => by
    unfold h1ProjectiveFlatReadV1; dsimp only [C_p]; rw [hCC_p.2, hCC_p.2]
  have hNuCbar : ∀ I z, h1ProjectiveFlatReadV1 (C_pbar.flat (J_rev_pbar.base 0)) I z = h1ProjectiveFlatReadV1 (C_pbar0.flat 0) I z := fun I z => by
    unfold h1ProjectiveFlatReadV1; dsimp only [C_pbar]; rw [hCC_pbar.2, hCC_pbar.2]
  have hEq1' : t1 * star (h1ProjectiveFlatReadV1 (C_p0.flat 0) I2 z2) =
      ((O_pbar.coneFrame (J_rev_pbar.base 0) / Obar_pbar.coneFrame 0) * R1.contactFactor ![q_mid.1, q_mid.2]) * star s0 * h1ProjectiveFlatReadV1 (C_pbar0.flat 0) I1 z1 :=
    (congrArg (t1 * ·) (hNuConjPbar I2 z2).symm).trans <|
      hEqR1.trans <|
        congrArg₂ (· * ·) (congrArg (((O_pbar.coneFrame (J_rev_pbar.base 0) / Obar_pbar.coneFrame 0) * R1.contactFactor ![q_mid.1, q_mid.2]) * ·) hRead1_s) (hNuCbar I1 z1)
  have hEq2' : t2 * star (h1ProjectiveFlatReadV1 (C_pbar0.flat 0) I1 z1) =
      ((O_p.coneFrame (J_rev_p.base 0) / Obar_p.coneFrame 0) * R2.contactFactor ![q0.1, q0.2]) * star t1 * h1ProjectiveFlatReadV1 (C_p0.flat 0) I2 z2 :=
    (congrArg₂ (· * ·) hT2_eq.symm (hNuConjP I1 z1).symm).trans <|
      hEqR2.trans <|
        congrArg₂ (· * ·) (congrArg (((O_p.coneFrame (J_rev_p.base 0) / Obar_p.coneFrame 0) * R2.contactFactor ![q0.1, q0.2]) * ·) hRead2_s) (hNuC I2 z2)
  have ht2_eq : t2 = s0 := s33a2_cancel hEq1' hEq2' hFactor1 hReadV0_ne hNu1_ne hNu2_ne
  have hQeq' := hCastGerm (C_p0.index R2.t) hR2t_idx (h1RootOpMarkV1 I2 z2) hMark2 repSq repV0 (hSlitInj _ _ ht2_eq)
  have hZa_princ : f1Principal 0 (f1ZAdjoint 0 (ZOp_p j)) (h1SymbolSkyLift O_p 0 j (q0, t0)) = 1 := by
    have hLift := (hL_loc.2.2.2.2.2.2 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩).2
    have hProd := (hZSpec j).2.2.1 0 (h1SymbolSkyLift O_p 0 j (q0, t0)) (hUloc_sub hLift).2
    have hZ1 : f1Principal 0 (ZOp_p j) (h1SymbolSkyLift O_p 0 j (q0, t0)) = 1 :=
      (hZSpec j).2.1.2 (h1SymbolSkyLift O_p 0 j (q0, t0)) (hUloc_sub hLift).2
    have hP0 : f1ZProd 0 0 (f1ZAdjoint 0 (ZOp_p j)) (ZOp_p j) 0 (h1SymbolSkyLift O_p 0 j (q0, t0)).1 (h1SymbolSkyLift O_p 0 j (q0, t0)).2 =
        f1Principal 0 (f1ZAdjoint 0 (ZOp_p j)) (h1SymbolSkyLift O_p 0 j (q0, t0)) * f1Principal 0 (ZOp_p j) (h1SymbolSkyLift O_p 0 j (q0, t0)) := by
      unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1MultiSum f1MultiFact f1IterP f1IterY f1Piece f1Principal
      simp only [zero_add, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, Nat.cast_zero]
      change ((1 : ℕ) : ℂ)⁻¹ * _ * _ = _
      rw [Nat.cast_one, inv_one, one_mul]; rfl
    rw [hP0, hZ1, mul_one] at hProd; simpa [f1ZOne, f1OfDrop, f1DropOne] using hProd
  have hActFix : (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := j) (p := (q0, t0)))
      ⟨U_loc, W_loc, hL_loc, ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        ⟨O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v0)))),
          by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 0 _ _ hL_loc hZa_loc hStepAn0⟩⟩ : H1RootGermV1 O_p 0 j (q0, t0)) =
      Quot.mk _ (hR2t_idx ▸ repSq) := by
    have hCSq := hCastFields hR2t_idx repSq
    refine Quot.sound ⟨U_loc ∩ U_t2, W_loc,
      ⟨hUloc_o.inter hL_t2_0'.1, fun _ h c hc => ⟨hUloc_c _ h.1 c hc, hL_t2_0'.2.1 _ h.2 c hc⟩, fun _ h => hUsSub (hUloc_sub h.1).1,
        s33a2_cone_open Metric.isOpen_ball, s33a2_cone_conic, hL_loc.2.2.2.2.2.1,
        fun pt hpt => ⟨(hL_loc.2.2.2.2.2.2 pt hpt).1, (hL_loc.2.2.2.2.2.2 pt hpt).2, by simpa [hR2t_idx] using (hL_t2_0'.2.2.2.2.2.2 pt hpt).2⟩⟩,
      ⟨Metric.mem_ball_self hr_loc, ht0⟩, fun _ h => h.1, fun _ h => hCSq.1.symm ▸ h.2, Set.Subset.rfl, by rw [hCSq.2.1],
      ⟨O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v0)))),
        by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 0 _ _ hL_loc hZa_loc hStepAn0⟩,
      ⟨FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v0))), hStepAn0⟩,
      s33a2_modEq_refl _, by rw [hCSq.2.2]; simpa [repSq, hR1i, hR1j, hR2i, hR2j] using s33a2_modEq_refl _,
      Quot.sound (H1SymbolFiberRel.balance (f1ZAdjoint 0 (ZOp_p j))
        (s33a2_f1Z_mono hB2a 0 U_loc (U_loc ∩ U_t2) _ (hUloc_o.inter hL_t2_0'.1) (fun _ h c hc => ⟨hUloc_c _ h.1 c hc, hL_t2_0'.2.1 _ h.2 c hc⟩) (fun _ h => h.1) hZa_loc)
        ⟨FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v0))), hStepAn0⟩
        ⟨fun _ _ _ => 0, s33a2_opModZero_an (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic⟩
        (fun _ _ _ => by simp [opModAdd]) (fun _ _ _ => by simp [opModAdd, opModSmul, hZa_princ]))⟩
  have hF := congrArg fIso (hActFix.trans hQeq')
  rw [hfIso, hfIso, (hCastFields hR2t_idx repV0).2.2] at hF
  have hIsoV0 : opModPrincipal 0 (iso v0) q0 t0 = opModPrincipal 0 opModGen0 q0 t0 :=
    (hI_loc.2.2.2.2.1 0 opModGen0 hGen_an).2 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
  simpa [v0, repV0, hIsoV0] using hF


/-- Final solution theorem for S3 Helper S3.3a2b. -/
theorem S_h_4c2d_lorentz_family_paired_mod_sq_princ_v1_v1
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1 :=
  fun C_p0 C_pbar0 Cbar_p Cbar_pbar C_p C_pbar hOp hObarP hOpbar hObarPbar hSwap hJp hJpbar
      hBaseP hBasePbar hCp0_std hCpbar0_std hCp_eq hCpbar_eq hCbarP_flat hCbarPbar_flat
      hCbarP_read hCbarPbar_read hCbarP_idx hCbarPbar_idx hZSpec j q0 t0 ht0 hpt0_dom hq0_Dsq
      hq0_in_O R1 R2 hR1i hR1j hR2i hR2j hR1c hq0_in_R2 hSlit1 hSlit2 hC_mid hQ_mid hq_mid_tgt
      V' rZ' rTh' U_s φ_st st iso isoInv hV'o hrZ' hrTh' hUso hUsc hUsSub hφAn hφMap hφHom
      hφLam hStSh hIso' hq0V' r_loc hr_loc hR1_angle_back U_loc hUloc_o hUloc_c hUloc_sub
      hL_loc hVloc_V' hVloc_Dsq hVloc_R2 hVloc_R1 hVs2_o hStepAn0 =>
    s33a2_part2 hTr hB2a C_p0 C_pbar0 Cbar_p Cbar_pbar C_p C_pbar hOp hObarP hOpbar hObarPbar
      hSwap hJp hJpbar hBaseP hBasePbar hCp0_std hCpbar0_std hCp_eq hCpbar_eq hCbarP_flat
      hCbarPbar_flat hCbarP_read hCbarPbar_read hCbarP_idx hCbarPbar_idx hZSpec j q0 t0 ht0
      hpt0_dom hq0_Dsq hq0_in_O R1 R2 hR1i hR1j hR2i hR2j hR1c hq0_in_R2 hSlit1 hSlit2
      hC_mid hQ_mid hq_mid_tgt V' rZ' rTh' U_s φ_st st iso isoInv hV'o hrZ' hrTh' hUso hUsc
      hUsSub hφAn hφMap hφHom hφLam hStSh hIso' hq0V' r_loc hr_loc hR1_angle_back U_loc
      hUloc_o hUloc_c hUloc_sub hL_loc hVloc_V' hVloc_Dsq hVloc_R2 hVloc_R1 hVs2_o hStepAn0

end ProjectiveTwistorEinsteinGerms.Cards

end
