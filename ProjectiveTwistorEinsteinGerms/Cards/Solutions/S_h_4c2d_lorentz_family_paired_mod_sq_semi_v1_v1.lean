module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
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

private abbrev s33a2_conjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private abbrev s33a2_f1Z_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2_f1ZProd_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2_f1ZAdj_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2_f1ZOne_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma s33a2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma s33a2_conjModPt_invol (pt : (ℂ × ℂ) × ℂ) : s33a2_conjModPt (s33a2_conjModPt pt) = pt :=
  Prod.ext (Prod.ext (star_star _) (star_star _)) (star_star _)
private lemma s33a2_conjPhase_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (s33a2_conjVec_invol q.1) (s33a2_conjVec_invol q.2)
private lemma s33a2_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma s33a2_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by funext d x p; simp [f1ZConj, s33a2_conjVec_invol]
private lemma s33a2_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by funext d q t; simp [opModSecConj, conjAngular]
private lemma s33a2_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) : opConjModDom (opConjModDom W) = W := by ext pt; simp [opConjModDom, conjAngular]
private lemma s33a2_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) := continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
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
private lemma s33a2_opModSecConj_eqOn {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn (opConjModDom W) (opModSecConj u) (opModSecConj v) := fun d p hp => congrArg star (h d (s33a2_conjModPt p) hp)
private lemma s33a2_eqOn_refl {U : Set F1PhasePt} (P : F1ZSym) : f1ZEqOn U P P := fun _ _ _ => rfl
private lemma s33a2_eqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hs : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q := fun d q hq => h d q (hs hq)
private lemma s33a2_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma s33a2_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) : opModEqOn W v u := fun d p hp => (h d p hp).symm
private lemma s33a2_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec} (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d p hp => (h1 d p hp).trans (h2 d p hp)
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
private lemma s33a2_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma s33a2_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma s33a2_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) : f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun a => by fin_cases a <;> rfl)
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma s33a2_cont_f1PhaseToContact : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun a => by
    fin_cases a
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma s33a2_cont_f1ContactToPhase : Continuous (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) :=
  (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop)).prodMk
    (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop))
private lemma s33a2_phaseHom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (a : ι) (b : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h a b (q.1, c • q.2) = ((opCompPhaseMap O1 h a b q).1, c • (opCompPhaseMap O1 h a b q).2) := by
  simp only [opCompPhaseMap, s33a2_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, s33a2_contactToPhase_smul]
private lemma s33a2_dtgt_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (a : ι) (b : κ) : f1IsConic (opCompDtgt O1 O2 h a b) := fun q hq c hc =>
  ⟨(hO2.1.1 b).2 q hq.1 c hc, by simpa [s33a2_phaseToContact_smul q hc] using hq.2.1,
   by simpa [s33a2_phaseToContact_smul q hc] using hq.2.2.1, by rw [s33a2_phaseHom O1 h a b q hc]; exact (hO1.1.1 a).2 _ hq.2.2.2 c hc⟩
private lemma s33a2_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩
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
private lemma s33a2_phaseContAt {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {a : ι} {b : κ} {q : F1PhasePt} (hq : q ∈ opCompDtgt O1 O2 h a b)
    (hSrc : atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a ∈ h.Vsrc a) :
    ContinuousAt (opCompPhaseMap O1 h a b) q := by
  have hA1 := (s33a2_calObj hO1).1.1; have hA2 := (s33a2_calObj hO2).1.1
  obtain ⟨k0, hk0⟩ := hh.2.2.2.2.2.2.1.2 (b, f1PhaseToContact q) hq.2.1
  have hSame := s33a2_atlasSame_trans hA1 (s33a2_atlasSame_symm hA1 (s33a2_atlasSame_chart (phiA := O1.phiY) hk0.1.self_of_nhds)) (s33a2_atlasSame_chart hq.2.2.1)
  have hPhiC : ContinuousAt (O1.phiY k0 a) (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) k0) :=
    (hA1.2.2.2.1 k0 a _ hSame.1).continuousWithinAt.continuousAt ((hA1.2.1 k0 a).1.mem_nhds hSame.1)
  have hF0 : ContinuousAt (fun y => atlasCoord O1.phiY (h.fInv (b, y)) k0) (f1PhaseToContact q) := hk0.2.continuousAt
  have hContF : ContinuousAt (fun y => atlasCoord O1.phiY (h.fInv (b, y)) a) (f1PhaseToContact q) :=
    (ContinuousAt.comp (g := O1.phiY k0 a) (f := fun y => atlasCoord O1.phiY (h.fInv (b, y)) k0) hPhiC hF0).congr (by
      filter_upwards [hk0.1, hF0.eventually ((hA1.2.1 k0 a).1.mem_nhds hSame.1)] with y hy1 hy2
      exact (s33a2_atlasSame_trans hA1 (s33a2_atlasSame_chart (phiA := O1.phiY) hy1) (s33a2_atlasSame_chart (phiA := O1.phiY) hy2)).2.symm)
  have hInB : AtlasInChart O2.OY (h.f (a, atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a)) b := by
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hh.2.2.2.2.2.2.2.2.1 _ _
      ⟨(b, f1PhaseToContact q), s33a2_atlasSame_refl hA2 ((hh.2.2.2.2.1.1 b).2 hq.2.1), hq.2.1, s33a2_atlasSame_chart hq.2.2.1⟩
    exact (s33a2_atlasSame_trans hA2 (hh.2.2.2.2.2.1.1 _ _ hSrc hp0V hp0S) hp0I).1
  have hUnitOpen : IsOpen {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b} :=
    isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
      obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.1.2 (a, y) hy1
      have hS1 := s33a2_atlasSame_trans hA2 (s33a2_atlasSame_symm hA2 (s33a2_atlasSame_chart (phiA := O2.phiY) hk1.1.self_of_nhds)) (s33a2_atlasSame_chart hy2)
      have hk1C : ContinuousAt (fun z : P9Pt => atlasCoord O2.phiY (h.f (a, z)) k1) y := hk1.2.continuousAt
      filter_upwards [(hh.2.2.2.1.1 a).1.mem_nhds hy1, hk1.1,
        hk1C.eventually ((hA2.2.1 k1 b).1.mem_nhds hS1.1)] with z hz1 hz2 hz3
      exact ⟨hz1, (s33a2_atlasSame_trans hA2 (s33a2_atlasSame_chart (phiA := O2.phiY) hz2) (s33a2_atlasSame_chart (phiA := O2.phiY) hz3)).1⟩
  have hContU : ContinuousAt (h.unit a b) (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a) :=
    ((hh.2.2.2.2.2.2.2.2.2.1 a b).1 _ ⟨hSrc, hInB⟩).continuousWithinAt.continuousAt (hUnitOpen.mem_nhds ⟨hSrc, hInB⟩)
  have h1 : ContinuousAt (fun z => atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) q :=
    ContinuousAt.comp (g := fun y => atlasCoord O1.phiY (h.fInv (b, y)) a) hContF
      (s33a2_cont_f1PhaseToContact.continuousAt
        ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds ((hO2.2.2.2.2.1 b).1 hq.1)))
  have hEq : opCompPhaseMap O1 h a b = fun z =>
      f1ContactToPhase (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a)
        (h.unit a b (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) * z.2 0) := funext fun _ => rfl
  rw [hEq]; exact s33a2_cont_f1ContactToPhase.continuousAt.comp
    (h1.prodMk ((ContinuousAt.comp (g := h.unit a b) (f := fun z => atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) hContU h1).mul ((continuous_apply 0).comp continuous_snd).continuousAt))
private lemma s33a2_dtgt_open {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {a : ι} {b : κ} (hSrcAll : ∀ q ∈ opCompDtgt O1 O2 h a b, atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a ∈ h.Vsrc a) :
    IsOpen (opCompDtgt O1 O2 h a b) :=
  isOpen_iff_mem_nhds.mpr fun q hq => by
    have hA1 := (s33a2_calObj hO1).1.1
    have hInOpen : IsOpen {y | y ∈ h.Vtgt b ∧ AtlasInChart O1.OY (h.fInv (b, y)) a} :=
      isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
        obtain ⟨k0, hk0⟩ := hh.2.2.2.2.2.2.1.2 (b, y) hy1
        have hSame := s33a2_atlasSame_trans hA1 (s33a2_atlasSame_symm hA1 (s33a2_atlasSame_chart (phiA := O1.phiY) hk0.1.self_of_nhds)) (s33a2_atlasSame_chart hy2)
        have hk0C : ContinuousAt (fun z : P9Pt => atlasCoord O1.phiY (h.fInv (b, z)) k0) y := hk0.2.continuousAt
        filter_upwards [(hh.2.2.2.2.1.1 b).1.mem_nhds hy1, hk0.1,
          hk0C.eventually ((hA1.2.1 k0 a).1.mem_nhds hSame.1)] with z hz1 hz2 hz3
        exact ⟨hz1, (s33a2_atlasSame_trans hA1 (s33a2_atlasSame_chart (phiA := O1.phiY) hz2) (s33a2_atlasSame_chart (phiA := O1.phiY) hz3)).1⟩
    have hPC := s33a2_cont_f1PhaseToContact.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds ((hO2.2.2.2.2.1 b).1 hq.1))
    filter_upwards [(hO2.1.1 b).1.mem_nhds hq.1, hPC.eventually (hInOpen.mem_nhds ⟨hq.2.1, hq.2.2.1⟩),
      (s33a2_phaseContAt hO1 hO2 hh hq (hSrcAll q hq)).eventually ((hO1.1.1 a).1.mem_nhds hq.2.2.2)] with z hz1 hz2 hz3
    exact ⟨hz1, hz2.1, hz2.2, hz3⟩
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
private lemma s33a2_conj_liftInv {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} (hL : OpModDomLiftsInto O 0 i U W) :
    OpModDomLiftsInto (conjOpTuple O) 0 i (f1ConjPhaseSet U) (opConjModDom W) :=
  ⟨s33a2_conjPhaseSet_open hL.1, s33a2_conjPhaseSet_conic hL.2.1, fun _ hq => hL.2.2.1 hq,
    s33a2_opConjModDom_open hL.2.2.2.1, s33a2_opConjModDom_conic hL.2.2.2.2.1,
    fun _ hpt => by simpa [conjOpTuple, opConjModDom, s33a2_sigma_zero] using hL.2.2.2.2.2.1 hpt,
    fun pt hpt => by
      have h := hL.2.2.2.2.2.2 (s33a2_conjModPt pt) hpt
      have hQ : (conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 pt.1 =
          conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2_sigma_zero]
      have hC : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 pt.1) i =
          conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i) := by
        rw [hQ]; simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2_conjVec_invol]
      refine ⟨by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2_sigma_zero, AtlasInChart, conjAtlasPt, s33a2_conjVec_invol] using h.1, ?_⟩
      change g5ConjPhasePt (f1ContactToPhase _ pt.2) ∈ U; rw [hC, ← star_star pt.2, s33a2_contactToPhase_conj, s33a2_conjPhase_invol]; exact h.2⟩
/-! ### Section 3: Part (1) Local Semilinearity of `T_loc` -/

private lemma s33a2_part1
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
    {O_p O_pbar : IndependentOperatorTuple ι}
    {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
    {chartSwap chartSwapBar : ι → ι}
    {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
    {TOp_p TOp_pbar : ι → ι → ι → ι → F1ZSym}
    {ZOp_p : ι → F1ZSym}
    {FMod_p FMod_pbar : ι → ι → OpModSec → OpModSec}
    (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O_pbar)
      (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_pbar).modDom 0 i))
    (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p)
      (fun _ => (conjCalibratedAffineHom J_aff_pbar).base 0)
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i))
    (Cbar_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O_p)
      (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_p).modDom 0 i))
    (C_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar)
      (fun _ => (conjCalibratedAffineHom J_aff_p).base 0)
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i))
    (hOp : IsIndependentOperatorObjectV2 Lam O_p)
    (_hObarP : IsIndependentOperatorObjectV2 Lam (conjOpTuple O_pbar))
    (hOpbar : IsIndependentOperatorObjectV2 (star Lam) O_pbar)
    (hObarPbar : IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O_p))
    (_hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (_hJp : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_pbar)) (opToCalibratedAffine O_p)
      (conjCalibratedAffineHom J_aff_pbar))
    (hJpbar : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_p)) (opToCalibratedAffine O_pbar)
      (conjCalibratedAffineHom J_aff_p))
    (hBaseP : (conjCalibratedAffineHom J_aff_pbar).base 0 = 0)
    (hBasePbar : (conjCalibratedAffineHom J_aff_p).base 0 = 0)
    (hQuantP : h4c2cIsQuantizedOperatorArrow (conjOpTuple O_pbar) O_p 1 (fun _ => 1) id id
      (conjCalibratedAffineHom J_aff_pbar) 1 k_p)
    (hQuantPbar : h4c2cIsQuantizedOperatorArrow (conjOpTuple O_p) O_pbar 1 (fun _ => 1) id id
      (conjCalibratedAffineHom J_aff_p) 1 k_pbar)
    (hCompP : IsRootedOpPhysicalComparisonV1 (conjOpTuple O_pbar) O_p 1 (fun _ => 1) id id
      ⟨conjCalibratedAffineHom J_aff_pbar, 1, k_p, TOp_p, FMod_p⟩ Cbar_p C_p)
    (hCompPbar : IsRootedOpPhysicalComparisonV1 (conjOpTuple O_p) O_pbar 1 (fun _ => 1) id id
      ⟨conjCalibratedAffineHom J_aff_p, 1, k_pbar, TOp_pbar, FMod_pbar⟩ Cbar_pbar C_pbar)
    (hZSpec : ∀ j : ι,
      g5IsNormalizedUnitary (opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j) (ZOp_p j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O_p.UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj P)))) (g5Ad (ZOp_p j) m P))
    (j : ι) (q0 : ℂ × ℂ) (V' : Set H3ModQ) (rZ' rTh' : ℝ)
    (U_s : Set F1PhasePt) (φ_st φInv_st : F1PhasePt → F1PhasePt)
    (st stInv : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec)
    (hUsSub : U_s ⊆ O_p.UOp j)
    (hStSh : f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st)
    (hStInvSh : f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') U_s stInv φInv_st)
    (hStRI : ∀ W, IsOpen W → f1IsConic W → W ⊆ h3Tube V' rZ' rTh' →
      ∀ m P, f1ZIsAnalytic m W P → f1ZEqOn W (st (stInv P)) P)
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
    (r_loc rZ_loc rTh_loc : ℝ) (hrZ_loc : 0 < rZ_loc) (hrTh_loc : 0 < rTh_loc)
    (hrZ_le : rZ_loc ≤ rZ') (hrTh_le : rTh_loc ≤ rTh')
    (hVloc_V' : Metric.ball ![q0.1, q0.2] r_loc ⊆ V')
    (U_loc : Set F1PhasePt) (hUloc_o : IsOpen U_loc) (hUloc_c : f1IsConic U_loc)
    (hUloc_sub : U_loc ⊆ U_s ∩ opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j)
    (hMap_Uloc : Set.MapsTo φ_st (h3Tube (Metric.ball ![q0.1, q0.2] r_loc) rZ_loc rTh_loc) U_loc)
    (hMapInv_Uloc : Set.MapsTo φInv_st U_loc (h3Tube (Metric.ball ![q0.1, q0.2] r_loc) rZ_loc rTh_loc))
    (hL_loc : OpModDomLiftsInto O_p 0 j U_loc (h1SymbolCone (Metric.ball ![q0.1, q0.2] r_loc)))
    (V_s2 : Set H3ModQ) (hVs2_o : IsOpen V_s2)
    (hPair1 : OpCompModPair (conjOpTuple O_p) O_pbar (conjCalibratedAffineHom J_aff_p) j (chartSwapBar j)
      (opConjModDom (h1SymbolCone (Metric.ball ![q0.1, q0.2] r_loc))) (opConjModDom (h1SymbolCone V_s2)))
    (hPair2 : OpCompModPair (conjOpTuple O_pbar) O_p (conjCalibratedAffineHom J_aff_pbar) (chartSwapBar j) j
      (h1SymbolCone V_s2) (h1SymbolCone (Metric.ball ![q0.1, q0.2] r_loc))) :
    let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
    let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
    h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc h4GermStdModAct h4GermStdModAct id
      (fun w => iso (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j))
        (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))))) := by
  intro V_loc W_loc
  let Obar_p := conjOpTuple O_pbar; let Obar_pbar := conjOpTuple O_p
  let J_rev_p := conjCalibratedAffineHom J_aff_pbar; let J_rev_pbar := conjCalibratedAffineHom J_aff_p
  let Dtgt_pbar := opCompDtgt Obar_pbar O_pbar J_rev_pbar j (chartSwapBar j)
  have hMod0P := s33a2_modAt0 hOp; have hMod0Pbar := s33a2_modAt0 hOpbar
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_s2
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_s2
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_loc
  let T_loc : OpModSec → OpModSec := fun w =>
    iso (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j))
      (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))))
  have hI_loc := hIso' V_loc Metric.isOpen_ball hVloc_V'
  have hF1 := (hCompPbar.2.2.2.2.2.2.2.1 j (chartSwapBar j)).1 _ _ hPair1
  have hF2 := (hCompP.2.2.2.2.2.2.2.1 (chartSwapBar j) j).1 _ _ hPair2
  have hZ_loc := s33a2_f1Z_mono hB2a 0 _ U_loc _ hUloc_o hUloc_c (fun _ h => (hUloc_sub h).2) (hZSpec j).1.1
  have hZa_loc := s33a2_f1ZAdj_an hB2a 0 _ _ hZ_loc
  have hStepAn : ∀ d w, opModIsAnalytic d W_loc w →
      opModIsAnalytic d W_loc (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))) :=
    fun d w hw => hF2.2.2.2 d _ (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w hw).2)))
  have hStepEq : ∀ d w1 w2, opModIsAnalytic d W_loc w1 → opModIsAnalytic d W_loc w2 → opModEqOn W_loc w1 w2 →
      opModEqOn W_loc (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w1)))))
        (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w2))))) :=
    fun d w1 w2 hw1 hw2 heq => hF2.1 d _ _
      (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w1 hw1).2)))
      (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w2 hw2).2)))
      (by simpa [W_t1, s33a2_opConjModDom_invol] using s33a2_opModSecConj_eqOn (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w1 hw1).2)
        (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w2 hw2).2) (s33a2_opModSecConj_eqOn (hI_loc.1 d w1 w2 hw1 hw2 heq).2)))
  have hZaAn : ∀ {d'' u'}, opModIsAnalytic d'' W_loc u' →
      opModIsAnalytic d'' {pt | ![pt.1.1, pt.1.2] ∈ V_loc ∧ pt.2 ≠ 0} (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) u') := fun {d'' u'} hu' => by
    have h := hMod0P.2.2.2.2.2.1 j U_loc W_loc 0 d'' (f1ZAdjoint 0 (ZOp_p j)) u' hL_loc hZa_loc hu'
    rwa [zero_add] at h
  refine ⟨fun d w1 w2 hw1 hw2 heq => (hI_loc.1 d _ _ (hZaAn (hStepAn d w1 hw1)) (hZaAn (hStepAn d w2 hw2))
      (hMod0P.2.2.2.2.1 j _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc (hStepAn d w1 hw1) (hStepAn d w2 hw2) (s33a2_eqOn_refl _) (hStepEq d w1 w2 hw1 hw2 heq))).1,
    fun d w1 w2 hw1 hw2 => by
      have h1 := (hI_loc.2.2.2.1 d w1 hw1).2; have h2 := (hI_loc.2.2.2.1 d w2 hw2).2
      have hAddC : ∀ u1 u2, opModSecConj (opModAdd u1 u2) = opModAdd (opModSecConj u1) (opModSecConj u2) := fun _ _ => by funext _ _ _; simp [opModSecConj, opModAdd]
      have hS1 := s33a2_modEq_trans (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (s33a2_opModAdd_an hw1 hw2)).2) (s33a2_opModAdd_an (hTr.1.2.2.1 d _ _ h1) (hTr.1.2.2.1 d _ _ h2))
        (by rw [← hAddC]; exact s33a2_opModSecConj_eqOn (hI_loc.2.1 d w1 w2 hw1 hw2).2)) (hF1.2.1 d _ _ (hTr.1.2.2.1 d _ _ h1) (hTr.1.2.2.1 d _ _ h2))
      have hS2 := s33a2_modEq_trans (hF2.1 d _ _
        (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (s33a2_opModAdd_an hw1 hw2)).2)))
        (s33a2_opModAdd_an (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1)))
          (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h2))))
        (by simpa [W_t1, s33a2_opConjModDom_invol, hAddC] using s33a2_opModSecConj_eqOn hS1))
        (hF2.2.1 d _ _ (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1)))
          (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h2))))
      have hS3 := s33a2_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc (hStepAn d _ (s33a2_opModAdd_an hw1 hw2))
        (s33a2_opModAdd_an (hStepAn d w1 hw1) (hStepAn d w2 hw2)) (s33a2_eqOn_refl _) hS2)
        (hMod0P.2.2.2.2.2.2.2.2.2.2.1 j _ _ 0 d _ _ _ hL_loc hZa_loc (hStepAn d w1 hw1) (hStepAn d w2 hw2))
      exact s33a2_modEq_trans (hI_loc.1 d _ _ (hZaAn (hStepAn d _ (s33a2_opModAdd_an hw1 hw2)))
        (s33a2_opModAdd_an (hZaAn (hStepAn d w1 hw1)) (hZaAn (hStepAn d w2 hw2))) hS3).1
        (hI_loc.2.1 d _ _ (hZaAn (hStepAn d w1 hw1)) (hZaAn (hStepAn d w2 hw2))).1,
    fun d c w hw => by
      have h1 := (hI_loc.2.2.2.1 d w hw).2
      have hSmC : ∀ (a : ℂ) u, opModSecConj (opModSmul a u) = opModSmul (star a) (opModSecConj u) := fun _ _ => by funext _ _ _; simp [opModSecConj, opModSmul]
      have hS1 := s33a2_modEq_trans (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (s33a2_opModSmul_an c hw)).2) (s33a2_opModSmul_an (star c) (hTr.1.2.2.1 d _ _ h1))
        (by rw [← hSmC]; exact s33a2_opModSecConj_eqOn (hI_loc.2.2.1 d c w hw).2)) (hF1.2.2.1 d (star c) _ (hTr.1.2.2.1 d _ _ h1))
      have hS2 := s33a2_modEq_trans (hF2.1 d _ _
        (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (s33a2_opModSmul_an c hw)).2)))
        (s33a2_opModSmul_an c (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1))))
        (by simpa [W_t1, s33a2_opConjModDom_invol, hSmC] using s33a2_opModSecConj_eqOn hS1))
        (hF2.2.2.1 d c _ (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1))))
      have hS3 := s33a2_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc (hStepAn d _ (s33a2_opModSmul_an c hw))
        (s33a2_opModSmul_an c (hStepAn d w hw)) (s33a2_eqOn_refl _) hS2) (hMod0P.2.2.2.2.2.2.2.2.2.2.2.1 j _ _ 0 d c _ _ hL_loc hZa_loc (hStepAn d w hw))
      exact s33a2_modEq_trans (hI_loc.1 d _ _ (hZaAn (hStepAn d _ (s33a2_opModSmul_an c hw)))
        (s33a2_opModSmul_an c (hZaAn (hStepAn d w hw))) hS3).1
        (hI_loc.2.2.1 d c _ (hZaAn (hStepAn d w hw))).1,
    fun d w hw => (hI_loc.2.2.2.1 d _ (hZaAn (hStepAn d w hw))).1,
    fun m d' P w hP hw => by
      let Q : F1ZSym := stInv P
      have hTubeSub : h3Tube V_loc rZ_loc rTh_loc ⊆ h3Tube V' rZ' rTh' :=
        fun _ ⟨a1, b1, c1, d1, e1⟩ => ⟨a1, hVloc_V' b1, lt_of_lt_of_le c1 hrZ_le, lt_of_lt_of_le d1 hrTh_le, lt_of_lt_of_le e1 hrTh_le⟩
      have hQ_an : f1ZIsAnalytic m U_loc Q :=
        ((hStInvSh (h3Tube V_loc rZ_loc rTh_loc) U_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic hTubeSub
          hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) hMapInv_Uloc).2.2.2.2.1 m P hP).1
      have hStQ : f1ZEqOn (h3Tube V_loc rZ_loc rTh_loc) (st Q) P :=
        hStRI (h3Tube V_loc rZ_loc rTh_loc) (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic hTubeSub m P hP
      have hStQ_an : f1ZIsAnalytic m (h3Tube V_loc rZ_loc rTh_loc) (st Q) :=
        ((hStSh U_loc (h3Tube V_loc rZ_loc rTh_loc) hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic
          hTubeSub hMap_Uloc).2.2.2.2.1 m Q hQ_an).1
      have hInt : ∀ {d'' u}, opModIsAnalytic d'' W_loc u →
          opModEqOn W_loc (isoInv (h4GermStdModAct P u)) (O_p.modAct 0 j Q (isoInv u)) := fun {d'' u} hu => by
        have h1 := hI_loc.2.2.2.2.2 U_loc rZ_loc rTh_loc hrZ_loc hrZ_le hrTh_loc hrTh_le hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) hMap_Uloc m d'' Q (isoInv u) hQ_an (hI_loc.2.2.2.1 d'' u hu).2
        have h2 := hB2a.1.2.2 V_loc rZ_loc rTh_loc W_loc m d'' (st Q) (iso (isoInv u)) Metric.isOpen_ball hrZ_loc hrTh_loc (s33a2_cone_open Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩) hStQ_an (hI_loc.2.2.2.1 d'' _ (hI_loc.2.2.2.1 d'' u hu).2).1
        have h3 := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).1 m d'' (st Q) P (iso (isoInv u)) u
          hStQ_an hP (hI_loc.2.2.2.1 d'' _ (hI_loc.2.2.2.1 d'' u hu).2).1 hu hStQ (hI_loc.2.2.2.2.1 d'' u hu).2
        have hAnG := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d'' P u hP hu
        exact s33a2_modEq_trans (hI_loc.1 (m + d'') _ _ hAnG (hI_loc.2.2.2.1 (m + d'') _ (hMod0P.2.2.2.2.2.1 j _ _ m d'' _ _ hL_loc hQ_an (hI_loc.2.2.2.1 d'' u hu).2)).1
          (s33a2_modEq_symm (s33a2_modEq_trans h1 (s33a2_modEq_trans (s33a2_modEq_symm h2) h3)))).2 (hI_loc.2.2.2.2.1 (m + d'') _ (hMod0P.2.2.2.2.2.1 j _ _ m d'' _ _ hL_loc hQ_an (hI_loc.2.2.2.1 d'' u hu).2)).1
      let U_mid : Set F1PhasePt := {q ∈ Dtgt_pbar | g5ConjPhasePt (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q) ∈ U_loc}
      have hDtgtPbar_o : IsOpen Dtgt_pbar := s33a2_dtgt_open hObarPbar hOpbar hJpbar (fun q hq => hQuantPbar.2.2.2.2.1 j (chartSwapBar j) q hq)
      have hDtgtPbar_c : f1IsConic Dtgt_pbar := s33a2_dtgt_conic hObarPbar hOpbar J_rev_pbar j (chartSwapBar j)
      have hUmid_o : IsOpen U_mid := isOpen_iff_mem_nhds.mpr fun q ⟨hqD, hqU⟩ => by
        filter_upwards [hDtgtPbar_o.mem_nhds hqD,
          (s33a2_cont_conjPhase.continuousAt.comp (s33a2_phaseContAt hObarPbar hOpbar hJpbar hqD (hQuantPbar.2.2.2.2.1 j (chartSwapBar j) q hqD))).eventually (hUloc_o.mem_nhds hqU)] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      have hUmid_c : f1IsConic U_mid := fun q ⟨hqD, hqU⟩ c hc => by
        refine ⟨hDtgtPbar_c q hqD c hc, ?_⟩
        rw [s33a2_phaseHom Obar_pbar J_rev_pbar j (chartSwapBar j) q hc]
        have h2 : g5ConjPhasePt ((opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q).1, c • (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q).2) =
            ((g5ConjPhasePt (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q)).1, star c • (g5ConjPhasePt (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q)).2) :=
          Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
        rw [h2]; exact hUloc_c _ hqU (star c) (star_ne_zero.mpr hc)
      have hMap_Umid : Set.MapsTo (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j) U_loc (f1ConjPhaseSet U_mid) := fun q hq => by
        have hIntD := interior_subset (hUloc_sub hq).2
        refine ⟨hIntD.2.1, ?_⟩
        change g5ConjPhasePt (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q))) ∈ U_loc
        have hRt : opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q)) = g5ConjPhasePt q := hIntD.2.2
        rw [hRt, s33a2_conjPhase_invol]; exact hq
      have hL_s1 : OpModDomLiftsInto Obar_pbar 0 j (f1ConjPhaseSet U_loc) W_s1 := s33a2_conj_liftInv hL_loc
      have hL_t1 : OpModDomLiftsInto O_pbar 0 (chartSwapBar j) U_mid W_t1 := by
        refine ⟨hUmid_o, hUmid_c, fun _ h => h.1.1, s33a2_opConjModDom_open (s33a2_cone_open hVs2_o), s33a2_opConjModDom_conic s33a2_cone_conic,
          fun pt hpt => hBasePbar ▸ (hPair1.2.2.2.2.2.1 hpt).1.1, fun ⟨q, t⟩ hqt => ?_⟩
        have hIn := hBasePbar ▸ (hPair1.2.2.2.2.2.1 hqt).1.2.1
        refine ⟨hIn, ?_⟩
        obtain ⟨q1, hq1, hMap1⟩ := hPair1.2.2.2.2.2.2 (q, t) hqt
        have hU1 := (hL_loc.2.2.2.2.2.2 (conjAngular q1, star t) hq1).2
        have h1 : g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) (star t))) ∈ U_mid :=
          hMap_Umid hU1
        have hC_eq : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) (star t)))) =
            atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j) := by
          obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJpbar.2.2.2.2.2.2.2.1 _ _ hMap1
          have hD1 := (hUloc_sub hU1).2
          have hQ1 : Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 q1 = conjAtlasPt (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) := by
            simp [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2_sigma_zero, conjAngular]
          have hSame0 := s33a2_atlasSame_trans (s33a2_calObj hObarPbar).1.1
            (hJpbar.2.2.2.2.2.2.1.1 (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j)) p0
              (by simpa [Obar_pbar, J_rev_pbar, hBasePbar, s33a2_phaseToContact_contactToPhase _ (star_ne_zero.mp hqt.2)] using (hPair1.2.2.2.2.2.1 hqt).1.2.2.2.1) hp0V
              (s33a2_atlasSame_trans (s33a2_calObj hOpbar).1.1 (s33a2_atlasSame_symm (s33a2_calObj hOpbar).1.1 ⟨hIn, rfl⟩) (hBasePbar ▸ hp0S))) hp0I
          have hIn_q1 : AtlasInChart Obar_pbar.OY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 q1) j := by
            rw [hQ1]; simpa [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, s33a2_conjVec_invol] using (hL_loc.2.2.2.2.2.2 _ hq1).1
          have hEq_y := (s33a2_atlasCoord_eq_of_same (s33a2_calObj hObarPbar).1.1 hSame0 hIn_q1).2
          rw [hQ1] at hEq_y
          have hEq_z : atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j))) j =
              conjVec (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) := by
            simpa [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2_conjVec_invol] using hEq_y
          set q_m := g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) (star t)))
          have hInv2 : opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q_m =
              g5ConjPhasePt (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) (star t)) :=
            (interior_subset hD1).2.2
          have hpc_ne : (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q_m).2 0 ≠ 0 := by
            rw [hInv2]; simp [g5ConjPhasePt, conjVec, f1ContactToPhase, star_ne_zero.mp hqt.2]
          have hC_back : atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, f1PhaseToContact q_m)) j =
              conjVec (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) := by
            have hL := s33a2_phaseToContact_contactToPhase (atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, f1PhaseToContact q_m)) j) hpc_ne
            change f1PhaseToContact (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) q_m) = _ at hL
            rw [hInv2, s33a2_phaseToContact_conj, s33a2_phaseToContact_contactToPhase _ (star_ne_zero.mpr (star_ne_zero.mp hqt.2))] at hL; exact hL.symm
          have hIn_qm : q_m ∈ Dtgt_pbar := (interior_subset hD1).2.1
          have hIn_q : AtlasInChart Obar_pbar.OY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j))) j := by
            simpa [Obar_pbar, J_rev_pbar, hBasePbar, s33a2_phaseToContact_contactToPhase _ (star_ne_zero.mp hqt.2)] using (hPair1.2.2.2.2.2.1 hqt).1.2.2.2.2.1
          have hVtgt_q : atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j) ∈ J_rev_pbar.Vtgt (chartSwapBar j) := by
            simpa [Obar_pbar, J_rev_pbar, hBasePbar, s33a2_phaseToContact_contactToPhase _ (star_ne_zero.mp hqt.2)] using (hPair1.2.2.2.2.2.1 hqt).1.2.2.2.1
          have hM_qm := hJpbar.2.2.2.2.2.2.2.2.1 _ _ ⟨(chartSwapBar j, f1PhaseToContact q_m), s33a2_atlasSame_refl (s33a2_calObj hOpbar).1.1 ((hJpbar.2.2.2.2.1.1 (chartSwapBar j)).2 hIn_qm.2.1), hIn_qm.2.1, s33a2_atlasSame_chart (phiA := Obar_pbar.phiY) hIn_qm.2.2.1⟩
          have hM_q := hJpbar.2.2.2.2.2.2.2.2.1 _ _ ⟨(chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j)),
            s33a2_atlasSame_refl (s33a2_calObj hOpbar).1.1 ((hJpbar.2.2.2.2.1.1 (chartSwapBar j)).2 hVtgt_q), hVtgt_q, s33a2_atlasSame_chart (phiA := Obar_pbar.phiY) hIn_q⟩
          obtain ⟨pa, hpaS, hpaV, hpaI⟩ := hM_qm; obtain ⟨pb, hpbS, hpbV, hpbI⟩ := hM_q
          have hSab := s33a2_atlasSame_trans (s33a2_calObj hOpbar).1.1 (s33a2_atlasSame_symm (s33a2_calObj hOpbar).1.1 hpaI)
            (s33a2_atlasSame_trans (s33a2_calObj hOpbar).1.1 (hJpbar.2.2.2.2.2.1.1 pa pb hpaV hpbV
              (s33a2_atlasSame_trans (s33a2_calObj hObarPbar).1.1 (s33a2_atlasSame_symm (s33a2_calObj hObarPbar).1.1 hpaS) ((hC_back.trans hEq_z.symm) ▸ hpbS))) hpbI)
          exact (((s33a2_calObj hOpbar).1.1.2.2.1 (chartSwapBar j)).2 _ ((hJpbar.2.2.2.2.1.1 (chartSwapBar j)).2 hIn_qm.2.1)).symm.trans hSab.2
        set p_im1 := g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 (conjAngular q1)) j) (star t)))
        have hp_ne : p_im1.2 0 ≠ 0 := (hOpbar.2.2.2.2.1 (chartSwapBar j)).1 h1.1.1
        have hSc := hUmid_c _ h1 (t * (p_im1.2 0)⁻¹) (mul_ne_zero (star_ne_zero.mp hqt.2) (inv_ne_zero hp_ne))
        have hEqP : f1ContactToPhase (atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q) (chartSwapBar j)) t =
            (p_im1.1, (t * (p_im1.2 0)⁻¹) • p_im1.2) := by
          have hEq1 : (p_im1.1, (t * (p_im1.2 0)⁻¹) • p_im1.2) =
              ((f1ContactToPhase (f1PhaseToContact p_im1) (p_im1.2 0)).1, (t * (p_im1.2 0)⁻¹) • (f1ContactToPhase (f1PhaseToContact p_im1) (p_im1.2 0)).2) := by
            rw [s33a2_contactToPhase_phaseToContact hp_ne]
          rw [← hC_eq, hEq1, s33a2_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
        rwa [hEqP]
      have hSemi1 := (hCompPbar.2.2.2.2.2.2.2.1 j (chartSwapBar j)).2.2 (f1ConjPhaseSet U_loc) U_mid W_s1 W_t1 hPair1 hL_s1 (hBasePbar.symm ▸ hL_t1)
        (fun _ h => h.1) (fun _ h => h.2) m d' (f1ZConj Q) (opModSecConj (isoInv w)) (hC2a.2.1.1 m _ _ hQ_an) (hTr.1.2.2.1 d' _ _ (hI_loc.2.2.2.1 d' w hw).2)
      have hKQ_an : f1ZIsAnalytic m U_mid (k_pbar j (chartSwapBar j) (f1ZConj Q)) :=
        ((hQuantPbar.2.2.2.2.2 j (chartSwapBar j) (f1ConjPhaseSet U_loc) U_mid (s33a2_conjPhaseSet_open hUloc_o) (s33a2_conjPhaseSet_conic hUloc_c) (fun _ h => hUsSub (hUloc_sub h).1)
          hUmid_o hUmid_c (fun _ h => h.1) (fun _ h => h.2)).2.2.2.2.1 m _ (hC2a.2.1.1 m _ _ hQ_an)).1
      have hSemi2 := (hCompP.2.2.2.2.2.2.2.1 (chartSwapBar j) j).2.2 (f1ConjPhaseSet U_mid) U_loc W_s2 W_loc hPair2
        (by simpa [W_t1, s33a2_opConjModDom_invol] using s33a2_conj_liftInv hL_t1) (hBaseP.symm ▸ hL_loc)
        (fun _ h => (interior_subset (hUloc_sub h).2).1) hMap_Umid m d' (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj Q))) (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))
        (hC2a.2.1.1 m _ _ hKQ_an) (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 d' _ _ (hF1.2.2.2 d' _ (hTr.1.2.2.1 d' _ _ (hI_loc.2.2.2.1 d' w hw).2)))
      have hSqQ := (hZSpec j).2 U_loc U_loc hUloc_o hUloc_c (fun _ h => hUsSub (hUloc_sub h).1) hUloc_o hUloc_c (fun _ h => (hUloc_sub h).2) Set.Subset.rfl m Q hQ_an
      have hChain1 : opModEqOn W_loc (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv (h4GermStdModAct P w))))))
          (O_p.modAct 0 j (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj Q)))) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w)))))) := by
        have hAnG := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d' P w hP hw
        have h1 := hF1.1 (m + d') _ _ (hTr.1.2.2.1 (m + d') _ _ (hI_loc.2.2.2.1 (m + d') _ hAnG).2)
          (hTr.1.2.2.1 (m + d') _ _ (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (hI_loc.2.2.2.1 d' w hw).2)) (s33a2_opModSecConj_eqOn (hInt hw))
        have h2 : opModEqOn W_t1 (FMod_pbar j (chartSwapBar j) (opModSecConj (O_p.modAct 0 j Q (isoInv w))))
            (O_pbar.modAct 0 (chartSwapBar j) (k_pbar j (chartSwapBar j) (f1ZConj Q)) (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w)))) := by
          have hT := hTr.1.2.2.2 O_p j (f1ZConj Q) (opModSecConj (isoInv w))
          rw [s33a2_f1ZConj_invol, s33a2_opModSecConj_invol] at hT
          simpa [Obar_pbar, J_rev_pbar, hBasePbar, hT] using hSemi1
        have h3 := hF2.1 (m + d') _ _
          (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 (m + d') _ _ (hF1.2.2.2 (m + d') _ (hTr.1.2.2.1 (m + d') _ _ (hI_loc.2.2.2.1 (m + d') _ hAnG).2)))
          (by simpa [W_t1, s33a2_opConjModDom_invol] using hTr.1.2.2.1 (m + d') _ _ (hMod0Pbar.2.2.2.2.2.1 (chartSwapBar j) _ _ m d' _ _ hL_t1 hKQ_an (hF1.2.2.2 d' _ (hTr.1.2.2.1 d' _ _ (hI_loc.2.2.2.1 d' w hw).2))))
          (by simpa [W_t1, s33a2_opConjModDom_invol] using s33a2_opModSecConj_eqOn (s33a2_modEq_trans h1 h2))
        have h4 : opModEqOn W_loc (FMod_p (chartSwapBar j) j (opModSecConj (O_pbar.modAct 0 (chartSwapBar j) (k_pbar j (chartSwapBar j) (f1ZConj Q)) (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))))
            (O_p.modAct 0 j (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj Q)))) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w)))))) := by
          have hT := hTr.1.2.2.2 O_pbar (chartSwapBar j) (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj Q))) (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))
          rw [s33a2_f1ZConj_invol, s33a2_opModSecConj_invol] at hT
          simpa [Obar_p, J_rev_p, hBaseP, hT] using hSemi2
        exact s33a2_modEq_trans h3 h4
      have hAdAn : f1ZIsAnalytic m U_loc (g5Ad (ZOp_p j) m Q) := by
        simpa [g5Ad] using s33a2_f1ZProd_an hB2a m 0 U_loc _ _ (by simpa only [zero_add] using s33a2_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) hZa_loc
      have hKK_an : f1ZIsAnalytic m U_loc (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj Q)))) :=
        ((hQuantP.2.2.2.2.2 (chartSwapBar j) j (f1ConjPhaseSet U_mid) U_loc (s33a2_conjPhaseSet_open hUmid_o) (s33a2_conjPhaseSet_conic hUmid_c) (fun _ h => h.1.1)
          hUloc_o hUloc_c (fun _ h => (interior_subset (hUloc_sub h).2).1) hMap_Umid).2.2.2.2.1 m _ (hC2a.2.1.1 m _ _ hKQ_an)).1
      set u := FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))
      have hu_an : opModIsAnalytic d' W_loc u := hStepAn d' w hw
      have hComm : opModEqOn W_loc (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) (O_p.modAct 0 j (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj Q)))) u))
          (O_p.modAct 0 j Q (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) u)) := by
        have h1 := hMod0P.2.2.2.2.1 j _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
          (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hKK_an hu_an) (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hAdAn hu_an)
          (s33a2_eqOn_refl _) (hMod0P.2.2.2.2.1 j _ _ m d' _ _ _ _ hL_loc hKK_an hAdAn hu_an hu_an hSqQ (s33a2_modEq_refl _))
        have h3 := hMod0P.2.2.2.2.2.2.2.1 j _ _ m 0 d' (f1ZProd 0 m (ZOp_p j) Q) (f1ZAdjoint 0 (ZOp_p j)) u hL_loc
          (by simpa only [zero_add] using s33a2_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) hZa_loc hu_an
        have h4 := hMod0P.2.2.2.2.1 j _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
          (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hAdAn hu_an)
          (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc (by simpa only [zero_add] using s33a2_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
          (s33a2_eqOn_refl _) h3
        have h5 := hMod0P.2.2.2.2.2.2.2.1 j _ _ 0 m d' (ZOp_p j) Q (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) u) hL_loc hZ_loc hQ_an (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an)
        have h6 := s33a2_modEq_trans (s33a2_modEq_symm (hMod0P.2.2.2.2.2.2.2.1 j _ _ 0 0 (m + d') (f1ZAdjoint 0 (ZOp_p j)) (ZOp_p j) (O_p.modAct 0 j Q (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) u)) hL_loc hZa_loc hZ_loc
          (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an))))
          (s33a2_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 (m + d') _ _ _ _ hL_loc (s33a2_f1ZProd_an hB2a 0 0 U_loc _ _ hZa_loc hZ_loc) (s33a2_f1ZOne_an hB2a U_loc hUloc_o hUloc_c).1
            (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
            (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
            (s33a2_eqOn_mono (fun _ h => (hUloc_sub h).2) (hZSpec j).1.2.2.1) (s33a2_modEq_refl _))
            (hMod0P.2.2.2.2.2.2.1 j _ _ (m + d') _ hL_loc (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an))))
        exact s33a2_modEq_trans h1 (s33a2_modEq_trans h4 (s33a2_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
          (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc (by simpa only [zero_add] using s33a2_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
          (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 (m + d') _ _ hL_loc hZ_loc (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d' _ _ hL_loc hZa_loc hu_an)))
          (s33a2_eqOn_refl _) h5) h6))
      have hEnd := s33a2_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
        (hStepAn (m + d') _ ((hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d' P w hP hw))
        (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hKK_an hu_an) (s33a2_eqOn_refl _) hChain1) hComm
      have hAnT : opModIsAnalytic d' W_loc (T_loc w) := (hI_loc.2.2.2.1 d' _ (hZaAn hu_an)).1
      have hRHS_eq : opModEqOn W_loc (iso (O_p.modAct 0 j Q (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) u))) (h4GermStdModAct P (T_loc w)) := by
        have h1 := hI_loc.2.2.2.2.2 U_loc rZ_loc rTh_loc hrZ_loc hrZ_le hrTh_loc hrTh_le hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) hMap_Uloc m d' Q _ hQ_an (hZaAn hu_an)
        have h2 := hB2a.1.2.2 V_loc rZ_loc rTh_loc W_loc m d' (st Q) (T_loc w) Metric.isOpen_ball hrZ_loc hrTh_loc (s33a2_cone_open Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩) hStQ_an hAnT
        have h3 := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).1 m d' (st Q) P (T_loc w) (T_loc w)
          hStQ_an hP hAnT hAnT hStQ (s33a2_modEq_refl _)
        exact s33a2_modEq_trans h1 (s33a2_modEq_trans (s33a2_modEq_symm h2) h3)
      exact s33a2_modEq_trans (hI_loc.1 (m + d') _ _ (hZaAn (hStepAn (m + d') _ ((hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (s33a2_tube_open Metric.isOpen_ball) s33a2_tube_conic (s33a2_cone_open Metric.isOpen_ball) s33a2_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d' P w hP hw)))
        (hMod0P.2.2.2.2.2.1 j _ _ m d' _ _ hL_loc hQ_an (hZaAn hu_an)) hEnd).1 hRHS_eq⟩

/-- Final solution theorem for S3 Helper S3.3a2a. -/
theorem S_h_4c2d_lorentz_family_paired_mod_sq_semi_v1_v1
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1 :=
  fun Cbar_p C_p Cbar_pbar C_pbar hOp hObarP hOpbar hObarPbar hSwap hJp hJpbar hBaseP hBasePbar
      hQuantP hQuantPbar hCompP hCompPbar hZSpec j q0 V' rZ' rTh' U_s φ_st φInv_st st stInv
      iso isoInv hUsSub hStSh hStInvSh hStRI hIso' r_loc rZ_loc rTh_loc hrZ_loc hrTh_loc
      hrZ_le hrTh_le hVloc_V' U_loc hUloc_o hUloc_c hUloc_sub hMap_Uloc hMapInv_Uloc hL_loc
      V_s2 hVs2_o hPair1 hPair2 =>
    s33a2_part1 hTr hC2a hB2a Cbar_p C_p Cbar_pbar C_pbar hOp hObarP hOpbar hObarPbar hSwap
      hJp hJpbar hBaseP hBasePbar hQuantP hQuantPbar hCompP hCompPbar hZSpec j q0 V' rZ' rTh'
      U_s φ_st φInv_st st stInv iso isoInv hUsSub hStSh hStInvSh hStRI hIso' r_loc rZ_loc
      rTh_loc hrZ_loc hrTh_loc hrZ_le hrTh_le hVloc_V' U_loc hUloc_o hUloc_c hUloc_sub
      hMap_Uloc hMapInv_Uloc hL_loc V_s2 hVs2_o hPair1 hPair2

end ProjectiveTwistorEinsteinGerms.Cards

end
