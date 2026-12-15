module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_mod_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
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

section Primitives

private def h4elConjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private abbrev h4elConjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private abbrev h4el_sheaf_comp (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.1
private abbrev h4el_f1Z_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.1
private abbrev h4el_f1ZOne_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev h4el_f1ZProd_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev h4el_f1ZAdj_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev h4el_f1ZProd_congr (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev h4el_opModGen0_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma h4el_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma h4el_conjQ_invol (q : H3ModQ) : h4elConjQ (h4elConjQ q) = q := by funext k; fin_cases k <;> simp [h4elConjQ]
private lemma h4el_conjModPt_invol (pt : (ℂ × ℂ) × ℂ) : h4elConjModPt (h4elConjModPt pt) = pt :=
  Prod.ext (Prod.ext (star_star _) (star_star _)) (star_star _)
private lemma h4el_conjPhase_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (h4el_conjVec_invol q.1) (h4el_conjVec_invol q.2)
private lemma h4el_conjQuad_invol (x : F1QuadricPt) : conjQuadricPt (conjQuadricPt x) = x := by
  rcases x with ⟨a, b, c, d⟩; simp [conjQuadricPt]
private lemma h4el_conjIdx_invol (I : F1ConeCoverIdx) : conjConeCoverIdx (conjConeCoverIdx I) = I := by
  rcases I with ⟨⟨a, b⟩, c⟩; rfl
private lemma h4el_conjQuad_dist (y z : F1QuadricPt) : dist (conjQuadricPt y) (conjQuadricPt z) = dist y z := by
  rcases y with ⟨a1, b1, c1, d1⟩; rcases z with ⟨a2, b2, c2, d2⟩
  simp [conjQuadricPt, Prod.dist_eq, Complex.dist_eq, ← map_sub, max_left_comm]
private lemma h4el_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma h4el_sigma_invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext k; simp [LorentzWavePair.sigma]
private abbrev h4el_castAtlasBase {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x1 x2 : MPt} {r : MPt → ι → H3ModQ → Prop} (hx : x1 = x2)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x1) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x2) r :=
  Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) C hx
private lemma h4el_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d x p; simp [f1ZConj, h4el_conjVec_invol]
private lemma h4el_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by
  funext d q t; simp [opModSecConj, conjAngular]
private lemma h4el_conjPhaseSet_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext q; simp [f1ConjPhaseSet, h4el_conjVec_invol]
private lemma h4el_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) : opConjModDom (opConjModDom W) = W := by
  ext pt; simp [opConjModDom, conjAngular]
private lemma h4el_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
private lemma h4el_cont_conjQ : Continuous h4elConjQ :=
  continuous_pi fun k => by fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _)
private lemma h4el_cont_conjPhase : Continuous g5ConjPhasePt :=
  (h4el_cont_conjVec.comp continuous_fst).prodMk (h4el_cont_conjVec.comp continuous_snd)
private lemma h4el_cont_sigma : Continuous LorentzWavePair.sigma :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k.swap)
private lemma h4el_cont_conjModPt : Continuous h4elConjModPt :=
  ((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk
    (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk
    (Complex.continuous_conj.comp continuous_snd)
private lemma h4el_conjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (f1ConjPhaseSet U) :=
  hU.preimage h4el_cont_conjPhase
private lemma h4el_conjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) :=
  fun q hq c hc => by
    have hEq : conjVec (c • q.2) = star c • conjVec q.2 := funext fun k => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
    simpa [f1ConjPhaseSet, hEq] using hU _ hq (star c) (star_ne_zero.mpr hc)
private lemma h4el_opConjModDom_open {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) : IsOpen (opConjModDom W) :=
  hW.preimage h4el_cont_conjModPt
private lemma h4el_opConjModDom_conic {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    ∀ pt ∈ opConjModDom W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W :=
  fun pt hpt => ⟨star_ne_zero.mp (hW _ hpt).1, fun c hc => by
    simpa [opConjModDom, star_mul'] using (hW _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩
private lemma h4el_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun a => by fin_cases a <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)
private lemma h4el_cone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
private lemma h4el_tube_open {U0 : Set H3ModQ} {r1 r2 : ℝ} (hUo : IsOpen U0) : IsOpen (h3Tube U0 r1 r2) := by
  have heq : h3Tube U0 r1 r2 = {q : F1PhasePt | ‖q.1 0‖ < r1} ∩ {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ U0} ∩
      {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < r2 ∧ ‖q.2 2 / q.2 0‖ < r2} := by
    ext q; simp [h3Tube, h3BaseQ]; tauto
  rw [heq]
  have hf1 : Continuous (fun q : F1PhasePt => q.1) := continuous_fst
  have hf2 : Continuous (fun q : F1PhasePt => q.2) := continuous_snd
  exact ((isOpen_lt (continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp hf1)) continuous_const).inter
    (hUo.preimage (continuous_pi fun k : Fin 2 => by
      fin_cases k
      · exact (continuous_apply (1 : Fin 3)).comp hf1
      · exact (continuous_apply (2 : Fin 3)).comp hf1))).inter
    (isOpen_iff_mem_nhds.mpr fun q ⟨hp0, h1', h2'⟩ => by
      have hc1 := (((continuous_apply (1 : Fin 3)).comp hf2).continuousAt.div ((continuous_apply (0 : Fin 3)).comp hf2).continuousAt hp0).norm
      have hc2 := (((continuous_apply (2 : Fin 3)).comp hf2).continuousAt.div ((continuous_apply (0 : Fin 3)).comp hf2).continuousAt hp0).norm
      filter_upwards [(isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp hf2)).mem_nhds hp0,
        hc1.eventually (Iio_mem_nhds h1'), hc2.eventually (Iio_mem_nhds h2')] with z hz1 hz2 hz3
      exact ⟨hz1, hz2, hz3⟩)
private lemma h4el_tube_conic {U0 : Set H3ModQ} {r1 r2 : ℝ} : f1IsConic (h3Tube U0 r1 r2) :=
  fun _ ⟨hp0, hqV, h0, h1, h2⟩ c hc =>
    ⟨mul_ne_zero hc hp0, hqV, h0, by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩
private lemma h4el_f1ZConj_eqOn {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) := fun d q hq => congrArg star (h d (g5ConjPhasePt q) hq)
private lemma h4el_opModSecConj_eqOn {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn (opConjModDom W) (opModSecConj u) (opModSecConj v) := fun d p hp => congrArg star (h d (h4elConjModPt p) hp)
private lemma h4el_eqOn_refl {U : Set F1PhasePt} (P : F1ZSym) : f1ZEqOn U P P := fun _ _ _ => rfl
private lemma h4el_eqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm
private lemma h4el_eqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) :
    f1ZEqOn U P R := fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma h4el_eqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hs : V ⊆ U) (h : f1ZEqOn U P Q) :
    f1ZEqOn V P Q := fun d q hq => h d q (hs hq)
private lemma h4el_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma h4el_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) : opModEqOn W v u := fun d p hp => (h d p hp).symm
private lemma h4el_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec} (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) :
    opModEqOn W u w := fun d p hp => (h1 d p hp).trans (h2 d p hp)
private lemma h4el_modEq_mono {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (hs : W2 ⊆ W1) (h : opModEqOn W1 u v) :
    opModEqOn W2 u v := fun d p hp => h d p (hs hp)
private lemma h4el_opMod_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW2o : IsOpen W2) (hW2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hs : W2 ⊆ W1) (hv : opModIsAnalytic d W1 v) : opModIsAnalytic d W2 v := by
  have hSub : opModToH3Set W2 ⊆ opModToH3Set W1 := fun _ h => hs h
  have hO2 : IsOpen (opModToH3Set W2) :=
    hW2o.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hs hpt), hO2,
    fun qt hqt c hc => (hW2c _ hqt).2 c hc, fun qt hqt => (hW2c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
    fun K hKc hK => hv.2.2.2.2.2 K hKc (hK.trans hSub)⟩
private lemma h4el_opModAdd_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModAdd u v) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hu.1 k hk pt hpt, hv.1 k hk pt hpt],
    hu.2.1, hu.2.2.1, hu.2.2.2.1, fun r => ⟨fun qt hqt => ((hu.2.2.2.2.1 r).1 qt hqt).add ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        have h1 := (hu.2.2.2.2.1 r).2 qt hqt c hc; have h2 := (hv.2.2.2.2.1 r).2 qt hqt c hc
        simp only [h3ModPiece, opModToH3Form, opModAdd] at h1 h2 ⊢; rw [h1, h2, mul_add]⟩,
    fun K hKc hK => by
      obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hu.2.2.2.2.2 K hKc hK
      obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hv.2.2.2.2.2 K hKc hK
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
private lemma h4el_opModSmul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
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
private lemma h4el_opModZero_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic d W (fun _ _ _ => 0) := by
  have hO : IsOpen (opModToH3Set W) :=
    hWo.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun _ _ _ _ => rfl, hO, fun qt hqt c hc => (hWc _ hqt).2 c hc, fun qt hqt => (hWc _ hqt).1,
    fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, one_pos, fun _ _ _ => by simp [opModToH3Form]⟩⟩
private lemma h4el_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4el_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
private lemma h4el_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (g5ConjPhasePt q) = conjVec (f1PhaseToContact q) := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, g5ConjPhasePt, conjVec, star_div₀]
private lemma h4el_contactToPhase_conj (y : P9Pt) (t : ℂ) :
    f1ContactToPhase (conjVec y) (star t) = g5ConjPhasePt (f1ContactToPhase y t) := by
  refine Prod.ext ?_ ?_ <;> (funext a; fin_cases a <;> simp [f1ContactToPhase, g5ConjPhasePt, conjVec, star_mul'])
private lemma h4el_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, mul_assoc])
private lemma h4el_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma h4el_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma h4el_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun a => by fin_cases a <;> rfl)
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h4el_cont_f1PhaseToContact : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun a => by
    fin_cases a
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h4el_cont_f1ContactToPhase : Continuous (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) :=
  (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop)).prodMk
    (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop))
private abbrev h4el_cont_phaseToContact := h4el_cont_f1PhaseToContact
private abbrev h4el_cont_contactToPhase := h4el_cont_f1ContactToPhase
private lemma h4el_conjQuadric_slit {I : F1ConeCoverIdx} {x : F1QuadricPt} :
    conjQuadricPt x ∈ f1SkyConeSlitDom (conjConeCoverIdx I) ↔ x ∈ f1SkyConeSlitDom I := by
  have hSlot : f1SkyConeSlot (conjConeCoverIdx I).1 (conjQuadricPt x) = star (f1SkyConeSlot I.1 x) := by
    rcases I with ⟨⟨a, b⟩, s⟩; cases a <;> cases b <;> simp [conjConeCoverIdx, f1SkyConeSlot, conjQuadricPt]
  have hSlit : ∀ (s : Bool) (z : ℂ), star z ∈ f1SlitPlane s ↔ z ∈ f1SlitPlane s := fun s z => by cases s <;> simp [f1SlitPlane]
  have hSet : conjQuadricPt x ∈ f1SkyConeSet ↔ x ∈ f1SkyConeSet := by
    rcases x with ⟨a, b, c, d⟩; constructor
    · rintro ⟨hne, heq⟩; refine ⟨fun h => hne (by simp [conjQuadricPt, Prod.ext_iff] at h ⊢; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩), ?_⟩
      simpa [conjQuadricPt, mul_comm] using congrArg star heq
    · rintro ⟨hne, heq⟩
      refine ⟨fun h => hne (by simpa [h4el_conjQuad_invol, conjQuadricPt] using congrArg conjQuadricPt h),
        by simpa [conjQuadricPt, mul_comm] using congrArg star heq⟩
  show conjQuadricPt x ∈ f1SkyConeSet ∧ f1SkyConeSlot (conjConeCoverIdx I).1 (conjQuadricPt x) ∈ f1SlitPlane (conjConeCoverIdx I).2 ↔
    x ∈ f1SkyConeSet ∧ f1SkyConeSlot I.1 x ∈ f1SlitPlane I.2
  rw [hSet, hSlot]; simp only [conjConeCoverIdx, hSlit]

private lemma h4el_h1RootOpMark_conj (I : F1ConeCoverIdx) (z : F1QuadricPt) :
    h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z) = h4elConjModPt (h1RootOpMarkV1 I z) := by
  rcases I with ⟨⟨a, b⟩, s⟩; cases a <;> cases b <;>
    simp [h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, conjConeCoverIdx, conjQuadricPt, h4elConjModPt, conjAngular, star_div₀]

private lemma h4el_conj_lift {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto (conjOpTuple O) x i U W) :
    OpModDomLiftsInto O (LorentzWavePair.sigma x) i (f1ConjPhaseSet U) (opConjModDom W) :=
  ⟨h4el_conjPhaseSet_open hL.1, h4el_conjPhaseSet_conic hL.2.1,
    fun q hq => by simpa [conjOpTuple, f1ConjPhaseSet, h4el_conjVec_invol] using hL.2.2.1 hq,
    h4el_opConjModDom_open hL.2.2.2.1, h4el_opConjModDom_conic hL.2.2.2.2.1,
    fun pt hpt => by simpa [conjOpTuple, opConjModDom, conjAngular] using hL.2.2.2.2.2.1 hpt,
    fun pt hpt => by
      have h := hL.2.2.2.2.2.2 (h4elConjModPt pt) hpt
      have hQ : (conjOpTuple O).Q x ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1) =
          conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAngular]
      rw [hQ] at h
      have hC : atlasCoord (conjOpTuple O).phiY (conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1)) i =
          conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) i) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
      rw [hC] at h
      refine ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using h.1, ?_⟩
      change g5ConjPhasePt (f1ContactToPhase _ pt.2) ∈ U; rw [← h4el_contactToPhase_conj]; exact h.2⟩

private lemma h4el_conj_liftInv {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto O 0 i U W) :
    OpModDomLiftsInto (conjOpTuple O) 0 i (f1ConjPhaseSet U) (opConjModDom W) :=
  ⟨h4el_conjPhaseSet_open hL.1, h4el_conjPhaseSet_conic hL.2.1, fun _ hq => hL.2.2.1 hq,
    h4el_opConjModDom_open hL.2.2.2.1, h4el_opConjModDom_conic hL.2.2.2.2.1,
    fun _ hpt => by simpa [conjOpTuple, opConjModDom, h4el_sigma_zero] using hL.2.2.2.2.2.1 hpt,
    fun pt hpt => by
      have h := hL.2.2.2.2.2.2 (h4elConjModPt pt) hpt
      have hQ : (conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 pt.1 =
          conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero]
      have hC : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 pt.1) i =
          conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i) := by
        rw [hQ]; simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
      refine ⟨by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using h.1, ?_⟩
      change g5ConjPhasePt (f1ContactToPhase _ pt.2) ∈ U; rw [hC, ← star_star pt.2, h4el_contactToPhase_conj, h4el_conjPhase_invol]; exact h.2⟩

private lemma h4el_exists_slit_pt (σ : P1P1Chart) (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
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

end Primitives
section AtlasAndRigidity

private lemma h4el_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h4el_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4el_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma h4el_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩

private lemma h4el_cY_ne_zero {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) {i j : ι} {y : P9Pt} (hy : y ∈ C.O i j) : C.c i j y ≠ 0 := fun h0 => by
  have h1 := hC.1.2.1.1.2.2 i j i y hy (hC.1.1.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hC.1.2.1.1.2.1 i y ((hC.1.1.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm

private lemma h4el_atlasCoord_eq_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} {i : ι} (hs : AtlasSame O phiA p q) (hq : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord phiA p i = atlasCoord phiA q i :=
  let h := h4el_atlasSame_trans hA hs (h4el_atlasSame_chart hq); ⟨h.1, h.2⟩

private lemma h4el_isSky_inj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {a b : Bool} {z1 z2 : ℂ × ℂ}
    (h : AtlasSame O.OY O.phiY (O.Q 0 a b z1) (O.Q 0 a b z2)) : z1 = z2 := by
  have hS := (mem_of_mem_nhds (h4el_calObj hO).1.2.2.2).2.1.1 a b z1 a b z2 h
  exact Prod.ext (by rcases hS.1 with ⟨_, h1⟩ | ⟨h1, _⟩; exact h1; exact (h1 rfl).elim)
    (by rcases hS.2 with ⟨_, h2⟩ | ⟨h2, _⟩; exact h2; exact (h2 rfl).elim)

private lemma h4el_phaseHom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (a : ι) (b : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h a b (q.1, c • q.2) = ((opCompPhaseMap O1 h a b q).1, c • (opCompPhaseMap O1 h a b q).2) := by
  simp only [opCompPhaseMap, h4el_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← h4el_contactToPhase_smul]

private lemma h4el_dtgt_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (a : ι) (b : κ) : f1IsConic (opCompDtgt O1 O2 h a b) := fun q hq c hc =>
  ⟨(hO2.1.1 b).2 q hq.1 c hc, by simpa [h4el_phaseToContact_smul q hc] using hq.2.1,
   by simpa [h4el_phaseToContact_smul q hc] using hq.2.2.1, by rw [h4el_phaseHom O1 h a b q hc]; exact (hO1.1.1 a).2 _ hq.2.2.2 c hc⟩

private lemma h4el_phaseContAt {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {a : ι} {b : κ} {q : F1PhasePt} (hq : q ∈ opCompDtgt O1 O2 h a b)
    (hSrc : atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a ∈ h.Vsrc a) :
    ContinuousAt (opCompPhaseMap O1 h a b) q := by
  have hA1 := (h4el_calObj hO1).1.1; have hA2 := (h4el_calObj hO2).1.1
  obtain ⟨k0, hk0⟩ := hh.2.2.2.2.2.2.1.2 (b, f1PhaseToContact q) hq.2.1
  have hSame := h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 (h4el_atlasSame_chart (phiA := O1.phiY) hk0.1.self_of_nhds)) (h4el_atlasSame_chart hq.2.2.1)
  have hPhiC : ContinuousAt (O1.phiY k0 a) (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) k0) :=
    (hA1.2.2.2.1 k0 a _ hSame.1).continuousWithinAt.continuousAt ((hA1.2.1 k0 a).1.mem_nhds hSame.1)
  have hF0 : ContinuousAt (fun y => atlasCoord O1.phiY (h.fInv (b, y)) k0) (f1PhaseToContact q) := hk0.2.continuousAt
  have hContF : ContinuousAt (fun y => atlasCoord O1.phiY (h.fInv (b, y)) a) (f1PhaseToContact q) :=
    (ContinuousAt.comp (g := O1.phiY k0 a) (f := fun y => atlasCoord O1.phiY (h.fInv (b, y)) k0) hPhiC hF0).congr (by
      filter_upwards [hk0.1, hk0.2.continuousAt.eventually ((hA1.2.1 k0 a).1.mem_nhds hSame.1)] with y hy1 hy2
      exact (h4el_atlasSame_trans hA1 (h4el_atlasSame_chart (phiA := O1.phiY) hy1) (h4el_atlasSame_chart (phiA := O1.phiY) hy2)).2.symm)
  have hInB : AtlasInChart O2.OY (h.f (a, atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a)) b := by
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hh.2.2.2.2.2.2.2.2.1 _ _
      ⟨(b, f1PhaseToContact q), h4el_atlasSame_refl hA2 ((hh.2.2.2.2.1.1 b).2 hq.2.1), hq.2.1, h4el_atlasSame_chart hq.2.2.1⟩
    exact (h4el_atlasSame_trans hA2 (hh.2.2.2.2.2.1.1 _ _ hSrc hp0V hp0S) hp0I).1
  have hUnitOpen : IsOpen {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b} :=
    isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
      obtain ⟨k1, hk1⟩ := hh.2.2.2.2.2.1.2 (a, y) hy1
      have hS1 := h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 (h4el_atlasSame_chart (phiA := O2.phiY) hk1.1.self_of_nhds)) (h4el_atlasSame_chart hy2)
      filter_upwards [(hh.2.2.2.1.1 a).1.mem_nhds hy1, hk1.1,
        hk1.2.continuousAt.eventually ((hA2.2.1 k1 b).1.mem_nhds hS1.1)] with z hz1 hz2 hz3
      exact ⟨hz1, (h4el_atlasSame_trans hA2 (h4el_atlasSame_chart (phiA := O2.phiY) hz2) (h4el_atlasSame_chart (phiA := O2.phiY) hz3)).1⟩
  have hContU : ContinuousAt (h.unit a b) (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a) :=
    ((hh.2.2.2.2.2.2.2.2.2.1 a b).1 _ ⟨hSrc, hInB⟩).continuousWithinAt.continuousAt (hUnitOpen.mem_nhds ⟨hSrc, hInB⟩)
  have h1 : ContinuousAt (fun z => atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) q :=
    hContF.comp (h4el_cont_f1PhaseToContact.continuousAt
      ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds ((hO2.2.2.2.2.1 b).1 hq.1)))
  have hEq : opCompPhaseMap O1 h a b = fun z =>
      f1ContactToPhase (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a)
        (h.unit a b (atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) * z.2 0) := funext fun _ => rfl
  rw [hEq]; exact h4el_cont_f1ContactToPhase.continuousAt.comp (h1.prodMk ((ContinuousAt.comp (g := h.unit a b) (f := fun z => atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact z)) a) hContU h1).mul ((continuous_apply 0).comp continuous_snd).continuousAt))

private lemma h4el_dtgt_open {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {a : ι} {b : κ} (hSrcAll : ∀ q ∈ opCompDtgt O1 O2 h a b, atlasCoord O1.phiY (h.fInv (b, f1PhaseToContact q)) a ∈ h.Vsrc a) :
    IsOpen (opCompDtgt O1 O2 h a b) :=
  isOpen_iff_mem_nhds.mpr fun q hq => by
    have hA1 := (h4el_calObj hO1).1.1
    have hInOpen : IsOpen {y | y ∈ h.Vtgt b ∧ AtlasInChart O1.OY (h.fInv (b, y)) a} :=
      isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
        obtain ⟨k0, hk0⟩ := hh.2.2.2.2.2.2.1.2 (b, y) hy1
        have hSame := h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 (h4el_atlasSame_chart (phiA := O1.phiY) hk0.1.self_of_nhds)) (h4el_atlasSame_chart hy2)
        filter_upwards [(hh.2.2.2.2.1.1 b).1.mem_nhds hy1, hk0.1,
          hk0.2.continuousAt.eventually ((hA1.2.1 k0 a).1.mem_nhds hSame.1)] with z hz1 hz2 hz3
        exact ⟨hz1, (h4el_atlasSame_trans hA1 (h4el_atlasSame_chart (phiA := O1.phiY) hz2) (h4el_atlasSame_chart (phiA := O1.phiY) hz3)).1⟩
    have hPC := h4el_cont_f1PhaseToContact.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds ((hO2.2.2.2.2.1 b).1 hq.1))
    filter_upwards [(hO2.1.1 b).1.mem_nhds hq.1, hPC.eventually (hInOpen.mem_nhds ⟨hq.2.1, hq.2.2.1⟩),
      (h4el_phaseContAt hO1 hO2 hh hq (hSrcAll q hq)).eventually ((hO1.1.1 a).1.mem_nhds hq.2.2.2)] with z hz1 hz2 hz3
    exact ⟨hz1, hz2.1, hz2.2, hz3⟩

end AtlasAndRigidity
section MasterAssembly

private lemma h4el_real_cone_iso {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    {J_aff : CalibratedAffineHom ι ι}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), Obar.coneFrame x ≠ 0 ∧ O.coneFrame (J_rev.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O.coneLocSys (J_rev.base x)) (Obar.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * Obar.coneFrame x = O.coneFrame (J_rev.base x) := by
  intro Obar J_rev
  obtain ⟨W, hWn, _, _, _, _, _, _, _, _, _, _, _, _, _, hCFNe, hTriv, hTrivIso, _, hTrivCal⟩ :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hBar : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ := fun x I z => star (hTriv (LorentzWavePair.sigma x) (conjConeCoverIdx I) (conjQuadricPt z))
  refine ⟨fun x I z => hTriv (J_rev.base x) I z / hBar x I z, ?_⟩
  filter_upwards [h4el_cont_sigma.continuousAt.preimage_mem_nhds (by simpa [h4el_sigma_zero] using hWn),
    hJ.2.1.1.continuousAt.preimage_mem_nhds (by simpa [hJ.2.1.2.1] using hWn)] with x hxS hxJ
  have hBarIso : f1IsConeLocalSystemIso (Obar.coneLocSys x) f1TrivialConeLocalSystem (hBar x) := by
    have hTI := hTrivIso _ hxS
    exact ⟨fun I z hz => let ⟨r, hr, hLoc⟩ := hTI.1 (conjConeCoverIdx I) (conjQuadricPt z) (h4el_conjQuadric_slit.mpr hz)
        ⟨r, hr, fun y hy hd => congrArg star (hLoc _ (h4el_conjQuadric_slit.mpr hy) (by rwa [h4el_conjQuad_dist]))⟩,
      fun _ _ hz => star_ne_zero.mpr (hTI.2.1 _ _ (h4el_conjQuadric_slit.mpr hz)),
      fun _ _ _ hz => by
        simpa [hBar, Obar, conjOpTuple, f1TrivialConeLocalSystem, star_mul', mul_comm] using
          congrArg star (hTI.2.2 _ _ _ ⟨h4el_conjQuadric_slit.mpr hz.1, h4el_conjQuadric_slit.mpr hz.2⟩)⟩
  have hIsoJ := hTrivIso (J_rev.base x) hxJ
  have hCalBar : hBar x ((false, false), false) f1CalibratedConePt = Obar.coneFrame x := by
    have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
    simpa [hBar, Obar, conjOpTuple, conjConeCoverIdx, hCal] using congrArg star (hTrivCal _ hxS)
  refine ⟨star_ne_zero.mpr (hCFNe _ hxS), hCFNe _ hxJ, ⟨fun I z hz => ?_,
      fun I z hz => div_ne_zero (hIsoJ.2.1 I z hz) (hBarIso.2.1 I z hz), fun I J z hz => ?_⟩, ?_⟩
  · obtain ⟨r1, hr1, hL1⟩ := hIsoJ.1 I z hz; obtain ⟨r2, hr2, hL2⟩ := hBarIso.1 I z hz
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hd => by
      simp only [hL1 y hy (lt_of_lt_of_le hd (min_le_left _ _)), hL2 y hy (lt_of_lt_of_le hd (min_le_right _ _))]⟩
  · have h1 := hIsoJ.2.2 I J z hz; have h2 := hBarIso.2.2 I J z hz
    simp only [f1TrivialConeLocalSystem, mul_one] at h1 h2
    have hbI := hBarIso.2.1 I z hz.1; have hbJ := hBarIso.2.1 J z hz.2
    have hLbar_ne : Obar.coneLocSys x I J z ≠ 0 := fun h0 => hbI (by rw [h2, h0, zero_mul])
    change (hTriv (J_rev.base x) I z / hBar x I z) * Obar.coneLocSys x I J z = O.coneLocSys (J_rev.base x) I J z * (hTriv (J_rev.base x) J z / hBar x J z)
    rw [h1, h2]; field_simp [hbJ, hLbar_ne]
  · rw [hCalBar, hTrivCal _ hxJ]
    exact div_mul_cancel₀ _ (star_ne_zero.mpr (hCFNe _ hxS))

private lemma h4el_locDarbouxId {D : Set F1PhasePt} (hDo : IsOpen D) (hDc : f1IsConic D) (hDs : D ⊆ f1ConicSector) :
    ∀ q0 ∈ D, let y0' := f1PhaseToContact q0
      ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
        0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧ AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
        AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧ c_c y0' ≠ 0 ∧
        (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt, p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y0') r0 ⊆ D ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ D ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, id q = f1ContactSymplect Φ_c c_c q := fun q0 hq0 => by
  have hq0_1 : f1ContactToPhase (f1PhaseToContact q0) 1 ∈ D := by
    have hp0 : q0.2 0 ≠ 0 := hDs hq0
    have hEq := h4el_contactToPhase_smul (f1PhaseToContact q0) (q0.2 0) (q0.2 0)⁻¹
    rw [inv_mul_cancel₀ hp0, h4el_contactToPhase_phaseToContact hp0] at hEq
    rw [← hEq]; exact hDc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hp0)
  obtain ⟨r0, hr0, hBall⟩ := Metric.isOpen_iff.mp (hDo.preimage (h4el_cont_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q0) hq0_1
  have hTubeSub : h2ConicTube (p9ToH2Pt (f1PhaseToContact q0)) r0 ⊆ D := fun q ⟨hp0, hDist⟩ => by
    have hDist' : dist (f1PhaseToContact q) (f1PhaseToContact q0) < r0 := by
      rw [dist_eq_norm, pi_norm_lt_iff hr0]
      let dH := p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q0)
      have h0 : ‖dH.1‖ < r0 := lt_of_le_of_lt (norm_fst_le dH) hDist
      have h21 : ‖dH.2.1‖ < r0 := lt_of_le_of_lt ((norm_fst_le dH.2).trans (norm_snd_le dH)) hDist
      have h22 : ‖dH.2.2‖ < r0 := lt_of_le_of_lt ((norm_snd_le dH.2).trans (norm_snd_le dH)) hDist
      intro k; fin_cases k
      · exact h0
      · exact lt_of_le_of_lt (norm_le_pi_norm dH.2.1 0) h21
      · exact lt_of_le_of_lt (norm_le_pi_norm dH.2.2 0) h22
      · exact lt_of_le_of_lt (norm_le_pi_norm dH.2.2 1) h22
      · exact lt_of_le_of_lt (norm_le_pi_norm dH.2.1 1) h21
    have h2 : ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) ∈ D :=
      hDc _ (hBall hDist') (q.2 0) hp0
    rwa [h4el_contactToPhase_smul, mul_one, h4el_contactToPhase_phaseToContact hp0] at h2
  exact ⟨r0, id, id, fun _ => 1, hr0, fun _ _ => analyticAt_id, fun _ _ => analyticAt_id, fun _ _ => analyticAt_const, one_ne_zero,
    fun _ _ _ => by simp [fderiv_id], Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl, hTubeSub, hTubeSub,
    fun q hq => by simp [f1ContactSymplect, h4el_contactToPhase_phaseToContact hq.1]⟩

private lemma h4el_real_dsq_props {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι}
    {J_aff : CalibratedAffineHom ι ι} {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hSwap : ∀ i, chartSwap (chartSwap i) = i)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff) 1 k) (i : ι) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff; let Dsq := opRealDsqV2 O J_aff chartSwap i
    IsOpen Dsq ∧ f1IsConic Dsq ∧ Dsq ⊆ opCompDtgt Obar O J_rev (chartSwap i) i ∧ Dsq ⊆ O.UOp i ∧ Dsq ⊆ f1ConicSector ∧
    Set.MapsTo (opCompPhaseMap Obar J_rev (chartSwap i) i) Dsq (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap (chartSwap i))) := by
  intro Obar J_rev Dsq
  let S : ι → Set F1PhasePt := fun m =>
    {q ∈ opCompDtgt Obar O J_rev (chartSwap m) m |
      let q1 := opCompPhaseMap Obar J_rev (chartSwap m) m q
      q1 ∈ f1ConjPhaseSet (opCompDtgt Obar O J_rev m (chartSwap m)) ∧ opCompPhaseMap Obar J_rev m (chartSwap m) (g5ConjPhasePt q1) = g5ConjPhasePt q}
  have hSConic : ∀ m, f1IsConic (S m) := fun m q ⟨hqD, hq1, hq2⟩ c hc => by
    refine ⟨h4el_dtgt_conic hObar hO J_rev (chartSwap m) m q hqD c hc,
      by rw [h4el_phaseHom Obar J_rev (chartSwap m) m q hc]; exact h4el_conjPhaseSet_conic (h4el_dtgt_conic hObar hO J_rev m (chartSwap m)) _ hq1 c hc, ?_⟩
    rw [h4el_phaseHom Obar J_rev (chartSwap m) m q hc]
    have h1 : g5ConjPhasePt ((opCompPhaseMap Obar J_rev (chartSwap m) m q).1, c • (opCompPhaseMap Obar J_rev (chartSwap m) m q).2) =
        ((g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap m) m q)).1, star c • (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap m) m q)).2) :=
      Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
    rw [h1, h4el_phaseHom Obar J_rev m (chartSwap m) _ (star_ne_zero.mpr hc), hq2]
    exact Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
  have hDsqEq : ∀ m, opRealDsqV2 O J_aff chartSwap m = interior (S m) := fun _ => by
    unfold opRealDsqV2; congr 1
  have hDsqConic : f1IsConic Dsq := fun q hq c hc => by
    let scaleInv : F1PhasePt → F1PhasePt := fun z => (z.1, c⁻¹ • z.2)
    have hCont : Continuous scaleInv := continuous_fst.prodMk (continuous_snd.const_smul c⁻¹)
    change _ ∈ opRealDsqV2 O J_aff chartSwap i
    rw [hDsqEq i]
    have hq' : q ∈ interior (S i) := (hDsqEq i) ▸ hq
    exact interior_maximal (fun z hz => by simpa [scaleInv, smul_smul, mul_inv_cancel₀ hc] using hSConic i (scaleInv z) (interior_subset hz) c hc)
      (isOpen_interior.preimage hCont) (by simpa [scaleInv, smul_smul, inv_mul_cancel₀ hc] using hq')
  have hPhaseInj : ∀ a b (q1 q2 : F1PhasePt), q1 ∈ opCompDtgt Obar O J_rev a b → q2 ∈ opCompDtgt Obar O J_rev a b →
      opCompPhaseMap Obar J_rev a b q1 = opCompPhaseMap Obar J_rev a b q2 → q1 = q2 := fun a b q1 q2 hq1 hq2 hEq => by
    have hp1 : q1.2 0 ≠ 0 := (hO.2.2.2.2.1 b).1 hq1.1; have hp2 : q2.2 0 ≠ 0 := (hO.2.2.2.2.1 b).1 hq2.1
    have hu1_in := hQuant.2.2.2.2.1 a b q1 hq1; have hu2_in := hQuant.2.2.2.2.1 a b q2 hq2
    have hMt1 := hJ.2.1.2.2.2.2.2.2.2.2.1 _ _ ⟨(b, f1PhaseToContact q1), h4el_atlasSame_refl (h4el_calObj hO).1.1 ((hJ.2.1.2.2.2.2.1.1 b).2 hq1.2.1), hq1.2.1, h4el_atlasSame_chart (phiA := Obar.phiY) hq1.2.2.1⟩
    have hMt2 := hJ.2.1.2.2.2.2.2.2.2.2.1 _ _ ⟨(b, f1PhaseToContact q2), h4el_atlasSame_refl (h4el_calObj hO).1.1 ((hJ.2.1.2.2.2.2.1.1 b).2 hq2.2.1), hq2.2.1, h4el_atlasSame_chart (phiA := Obar.phiY) hq2.2.2.1⟩
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := hMt1; obtain ⟨p2, hp2S, hp2V, hp2I⟩ := hMt2
    have hu1_ne := (hJ.2.1.2.2.2.2.2.2.2.2.2.2.1 a _ b hu1_in (h4el_atlasSame_trans (h4el_calObj hO).1.1 (hJ.2.1.2.2.2.2.2.1.1 _ _ hu1_in hp1V hp1S) hp1I).1).1
    have hu2_ne := (hJ.2.1.2.2.2.2.2.2.2.2.2.2.1 a _ b hu2_in (h4el_atlasSame_trans (h4el_calObj hO).1.1 (hJ.2.1.2.2.2.2.2.1.1 _ _ hu2_in hp2V hp2S) hp2I).1).1
    have hYeq : atlasCoord Obar.phiY (J_rev.fInv (b, f1PhaseToContact q1)) a = atlasCoord Obar.phiY (J_rev.fInv (b, f1PhaseToContact q2)) a := by
      have h' := congrArg f1PhaseToContact hEq
      dsimp only [opCompPhaseMap] at h'
      rwa [h4el_phaseToContact_contactToPhase _ (mul_ne_zero hu1_ne hp1),
        h4el_phaseToContact_contactToPhase _ (mul_ne_zero hu2_ne hp2)] at h'
    have hSameTgt := h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 hp1I)
      (h4el_atlasSame_trans (h4el_calObj hO).1.1 (hJ.2.1.2.2.2.2.2.1.1 p1 p2 hp1V hp2V
        (h4el_atlasSame_trans (h4el_calObj hObar).1.1 (h4el_atlasSame_symm (h4el_calObj hObar).1.1 hp1S) (hYeq ▸ hp2S))) hp2I)
    have hCeq : f1PhaseToContact q1 = f1PhaseToContact q2 :=
      (((h4el_calObj hO).1.1.2.2.1 b).2 (f1PhaseToContact q1) ((hJ.2.1.2.2.2.2.1.1 b).2 hq1.2.1)).symm.trans hSameTgt.2
    have hP0eq : q1.2 0 = q2.2 0 := by
      have h := congrArg (fun p : F1PhasePt => p.2 0) hEq; simp only [opCompPhaseMap, f1ContactToPhase, Matrix.cons_val_zero, hYeq] at h
      exact mul_left_cancel₀ hu2_ne h
    rw [← h4el_contactToPhase_phaseToContact hp1, ← h4el_contactToPhase_phaseToContact hp2, hCeq, hP0eq]
  refine ⟨isOpen_interior, hDsqConic, fun _ h => (interior_subset h).1, fun _ h => (interior_subset h).1.1,
    fun _ h => (hO.2.2.2.2.1 i).1 (interior_subset h).1.1, fun q hq => ?_⟩
  let U_mid : Set F1PhasePt := {w ∈ opCompDtgt Obar O J_rev i (chartSwap i) | g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) w) ∈ Dsq}
  have hUmid_o : IsOpen U_mid := isOpen_iff_mem_nhds.mpr fun w ⟨hwD, hwS⟩ => by
    filter_upwards [(h4el_dtgt_open hObar hO hJ.2.1 (hQuant.2.2.2.2.1 i (chartSwap i))).mem_nhds hwD,
      (h4el_cont_conjPhase.continuousAt.comp (h4el_phaseContAt hObar hO hJ.2.1 hwD (hQuant.2.2.2.2.1 i (chartSwap i) w hwD))).eventually (isOpen_interior.mem_nhds hwS)] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hUmid_sub : U_mid ⊆ S (chartSwap i) := fun w ⟨hwD, hwS⟩ => by
    have hwS' := interior_subset hwS
    set q0 := g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) w)
    have hW_eq : g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q0) = w :=
      hPhaseInj i (chartSwap i) _ w hwS'.2.1 hwD (by
        have hEqS := hwS'.2.2; change opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q0)) = g5ConjPhasePt q0 at hEqS
        rw [hEqS, h4el_conjPhase_invol])
    refine ⟨by simpa [hSwap i] using hwD, by change g5ConjPhasePt _ ∈ opCompDtgt Obar O J_rev (chartSwap i) (chartSwap (chartSwap i)); simpa [hSwap i, q0] using hwS'.1, ?_⟩
    have h2 : opCompPhaseMap Obar J_rev (chartSwap i) i q0 = g5ConjPhasePt w := by have := congrArg g5ConjPhasePt hW_eq; rwa [h4el_conjPhase_invol] at this
    simp [hSwap i, q0, h2]
  exact interior_maximal hUmid_sub hUmid_o ⟨(interior_subset hq).2.1, by
    have hEqS := (interior_subset hq).2.2
    change opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q)) = g5ConjPhasePt q at hEqS
    change g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q))) ∈ Dsq
    rw [hEqS, h4el_conjPhase_invol]; exact hq⟩

private lemma h4el_real_ZOp (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hSwap : ∀ i, chartSwap (chartSwap i) = i)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff) 1 k) :
    let JOp : ι → F1ZSym → F1ZSym := fun i => k i (chartSwap i)
    ∃ ZOp : ι → F1ZSym, ∀ i,
      let Dsq := opRealDsqV2 O J_aff chartSwap i
      f1ZIsAnalytic 0 Dsq (ZOp i) ∧ f1FirstUnitClass Dsq (ZOp i) ∧
      f1ZEqOn Dsq (f1ZProd 0 0 (f1ZAdjoint 0 (ZOp i)) (ZOp i)) f1ZOne ∧
      f1ZEqOn Dsq (f1ZProd 0 0 (ZOp i) (f1ZAdjoint 0 (ZOp i))) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P)))) (g5Ad (ZOp i) m P)) ∧
      f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i)) := by
  intro JOp
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hDsq := fun i => h4el_real_dsq_props hO hObar hJ hSwap hQuant i
  have hPsiSqSheaf : ∀ i : ι, f1IsSheafLocalOpMap (opRealDsqV2 O J_aff chartSwap i) (opRealDsqV2 O J_aff chartSwap i)
      (fun P => JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P)))) id := fun i => by
    have hDi := hDsq i; have hDci := hDsq (chartSwap i)
    have hJ1 := hC2a.2.1.2.2.2.2 (Obar.UOp i) (opCompDtgt Obar O J_rev i (chartSwap i)) (JOp i) (opCompPhaseMap Obar J_rev i (chartSwap i)) (hQuant.2.2.2.2.2 i (chartSwap i))
    have hΦ1_cont : ContinuousOn (fun q => g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt q)))
        (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap (chartSwap i))) := fun q hq => by
      have hq' : g5ConjPhasePt q ∈ opCompDtgt Obar O J_rev i (chartSwap i) := by
        simpa [Obar, J_rev, g5ConjPhasePt, hSwap i] using (interior_subset hq).1
      exact (h4el_cont_conjPhase.continuousAt.comp ((h4el_phaseContAt hObar hO hJ.2.1 hq' (hQuant.2.2.2.2.1 i (chartSwap i) _ hq')).comp h4el_cont_conjPhase.continuousAt)).continuousWithinAt
    have hΦ1_hom : ∀ q ∈ f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap (chartSwap i)), ∀ c : ℂ, c ≠ 0 →
        g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (q.1, c • q.2))) =
          ((g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt q))).1, c • (g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt q))).2) := fun q _ c hc => by
      have h1 : g5ConjPhasePt (q.1, c • q.2) = ((g5ConjPhasePt q).1, star c • (g5ConjPhasePt q).2) :=
        Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
      rw [h1, h4el_phaseHom Obar J_rev i (chartSwap i) _ (star_ne_zero.mpr hc)]
      exact Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
    have hCompSh := h4el_sheaf_comp hB2a (opRealDsqV2 O J_aff chartSwap i) (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap (chartSwap i)))
      (opRealDsqV2 O J_aff chartSwap i) (fun P => f1ZConj (JOp i (f1ZConj P))) (JOp (chartSwap i))
      (fun q => g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt q))) (opCompPhaseMap Obar J_rev (chartSwap i) i)
      (h4el_conjPhaseSet_open hDci.1) (h4el_conjPhaseSet_conic hDci.2.1) hΦ1_cont hΦ1_hom hDi.2.2.2.2.2
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hM => hJ1 Vs Vt hVso hVsc (by simpa [Obar, conjOpTuple, h4el_conjPhaseSet_invol] using hVs.trans hDi.2.2.2.1)
        hVto hVtc (fun _ hq => by simpa [Obar, J_rev, f1ConjPhaseSet, g5ConjPhasePt, hSwap i] using (interior_subset (hVt hq)).1) hM)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hM => by
        simpa only [JOp, hSwap i] using hQuant.2.2.2.2.2 (chartSwap i) i Vs Vt hVso hVsc (fun _ hq => hDci.2.2.2.1 (hVs hq)) hVto hVtc (hVt.trans hDi.2.2.1) hM)
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMap
    have hL := hCompSh Vs Vt hVso hVsc hVs hVto hVtc hVt (fun q hq => by
      change g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q))) ∈ Vs
      have hEqS := (interior_subset (hVt hq)).2.2
      change opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q)) = g5ConjPhasePt q at hEqS
      rw [hEqS, h4el_conjPhase_invol]; exact hMap hq)
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1,
      fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1, fun q hq => by
        have hEqS := (interior_subset (hVt hq)).2.2
        change opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q)) = g5ConjPhasePt q at hEqS
        simpa [hEqS, h4el_conjPhase_invol] using (hL.2.2.2.2.1 m P hP).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hZEx : ∀ i : ι, ∃ Z : F1ZSym,
      let Dsq := opRealDsqV2 O J_aff chartSwap i
      g5IsNormalizedUnitary Dsq Z ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ Dsq →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P)))) (g5Ad Z m P) := fun i => by
    have hDi := hDsq i
    have hIdSh : f1IsSheafLocalOpMap (opRealDsqV2 O J_aff chartSwap i) (opRealDsqV2 O J_aff chartSwap i) id id :=
      fun Vs Vt _ _ _ hVto hVtc _ hMap =>
        ⟨fun _ _ h => h4el_eqOn_mono hMap h, h4el_eqOn_refl _, fun _ _ => h4el_eqOn_refl _, fun _ _ => h4el_eqOn_refl _,
         fun m P hP => ⟨h4el_f1Z_mono hB2a m Vs Vt P hVto hVtc hMap hP, fun _ _ => rfl⟩,
         fun _ _ _ _ _ _ => h4el_eqOn_refl _, fun _ _ _ => h4el_eqOn_refl _⟩
    obtain ⟨Z, h1, h2, h3, h4, h5⟩ := hC2a.2.2.2.2.2 _ _ id id (fun P => JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P))))
      hDi.1 hDi.2.1 hDi.2.2.2.2.1 hDi.1 hDi.2.1 hDi.2.2.2.2.1 (h4el_locDarbouxId hDi.1 hDi.2.1 hDi.2.2.2.2.1) hIdSh (hPsiSqSheaf i)
    exact ⟨Z, ⟨h1, h2, h3, h4⟩, h5⟩
  let ZOp : ι → F1ZSym := fun i => (hZEx i).choose
  refine ⟨ZOp, fun i => ?_⟩
  have hDi := hDsq i; have hDci := hDsq (chartSwap i)
  have hZi := (hZEx i).choose_spec; have hZci := (hZEx (chartSwap i)).choose_spec
  refine ⟨hZi.1.1, hZi.1.2.1, hZi.1.2.2.1, hZi.1.2.2.2,
    fun Vs Vt hVso hVsc hVs hVto hVtc hVt hMap m P hP =>
      hZi.2 (Vs ∩ opRealDsqV2 O J_aff chartSwap i) Vt (hVso.inter hDi.1) (fun _ h c hc => ⟨hVsc _ h.1 c hc, hDi.2.1 _ h.2 c hc⟩)
        (fun _ h => h.2) hVto hVtc hVt (fun _ h => ⟨hMap h, hVt h⟩) m P (h4el_f1Z_mono hB2a m Vs _ P (hVso.inter hDi.1) (fun _ h c hc => ⟨hVsc _ h.1 c hc, hDi.2.1 _ h.2 c hc⟩) (fun _ h => h.1) hP), ?_⟩
  -- Coherence `JOp i (conj (ZOp i)) = ZOp (chartSwap i)` via `hC2a` Clause 5 + `hTr.1`
  have hJMap : Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap i)) := by
    simpa [hSwap i] using hDci.2.2.2.2.2
  have hJloc := hQuant.2.2.2.2.2 i (chartSwap i) _ _ (h4el_conjPhaseSet_open hDi.1) (h4el_conjPhaseSet_conic hDi.2.1) (fun _ h => hDi.2.2.2.1 h) hDci.1 hDci.2.1 (by simpa [hSwap i] using hDci.2.2.1) hJMap
  have hZbar := hTr.1.1 _ _ hZi.1
  have hP1_l : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (f1ZProd 0 0 (f1ZAdjoint 0 (JOp i (f1ZConj (ZOp i)))) (JOp i (f1ZConj (ZOp i)))) f1ZOne :=
    h4el_eqOn_trans (h4el_f1ZProd_congr hB2a _ 0 0 _ _ _ _ hDci.1 (h4el_eqOn_symm (hJloc.2.2.2.2.2.2 0 _ hZbar.1)) (h4el_eqOn_refl _))
      (h4el_eqOn_trans (h4el_eqOn_symm (hJloc.2.2.2.2.2.1 0 0 _ _ (h4el_f1ZAdj_an hB2a 0 _ _ hZbar.1) hZbar.1)) (h4el_eqOn_trans (hJloc.1 _ _ hZbar.2.2.1) hJloc.2.1))
  have hP1_r : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (f1ZProd 0 0 (JOp i (f1ZConj (ZOp i))) (f1ZAdjoint 0 (JOp i (f1ZConj (ZOp i))))) f1ZOne :=
    h4el_eqOn_trans (h4el_f1ZProd_congr hB2a _ 0 0 _ _ _ _ hDci.1 (h4el_eqOn_refl _) (h4el_eqOn_symm (hJloc.2.2.2.2.2.2 0 _ hZbar.1)))
      (h4el_eqOn_trans (h4el_eqOn_symm (hJloc.2.2.2.2.2.1 0 0 _ _ hZbar.1 (h4el_f1ZAdj_an hB2a 0 _ _ hZbar.1))) (h4el_eqOn_trans (hJloc.1 _ _ hZbar.2.2.2) hJloc.2.1))
  refine hC2a.2.2.2.2.1 _ _ id (fun P => JOp (chartSwap (chartSwap i)) (f1ZConj (JOp (chartSwap i) (f1ZConj P))))
    (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i)) hDci.1 hDci.2.1 hDci.2.2.2.2.1 hDci.1 hDci.2.1 hDci.2.2.2.2.1
    (h4el_locDarbouxId hDci.1 hDci.2.1 hDci.2.2.2.2.1) (hPsiSqSheaf (chartSwap i)) (hJloc.2.2.2.2.1 0 _ hZbar.1).1
    ⟨(hJloc.2.2.2.2.1 0 _ hZbar.1).1.1, fun q hq => ((hJloc.2.2.2.2.1 0 _ hZbar.1).2 q hq).trans (hZbar.2.1.2 _ (hJMap hq))⟩ hP1_l hP1_r hZci.1.1 hZci.1.2.1 hZci.1.2.2.1 ?_
  intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMap m A hA
  let V_mid : Set F1PhasePt := {q ∈ opRealDsqV2 O J_aff chartSwap i | g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q) ∈ Vt}
  have hVmid_o : IsOpen V_mid := isOpen_iff_mem_nhds.mpr fun q ⟨hqD, hqV⟩ => by
    filter_upwards [hDi.1.mem_nhds hqD,
      (h4el_cont_conjPhase.continuousAt.comp (h4el_phaseContAt hObar hO hJ.2.1 (hDi.2.2.1 hqD) (hQuant.2.2.2.2.1 (chartSwap i) i q (hDi.2.2.1 hqD)))).eventually (hVto.mem_nhds hqV)] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hVmid_c : f1IsConic V_mid := fun q ⟨hqD, hqV⟩ c hc => by
    refine ⟨hDi.2.1 q hqD c hc, ?_⟩
    rw [h4el_phaseHom Obar J_rev (chartSwap i) i q hc]
    have h2 : g5ConjPhasePt ((opCompPhaseMap Obar J_rev (chartSwap i) i q).1, c • (opCompPhaseMap Obar J_rev (chartSwap i) i q).2) =
        ((g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q)).1, star c • (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q)).2) :=
      Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
    rw [h2]; exact hVtc _ hqV (star c) (star_ne_zero.mpr hc)
  have hMapBack : Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) Vt (f1ConjPhaseSet V_mid) := fun q hq => by
    refine ⟨hJMap (hVt hq), ?_⟩
    change g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) q))) ∈ Vt
    have h2 := (interior_subset (hVt hq)).2.2
    simp only [hSwap i] at h2
    change opCompPhaseMap Obar J_rev (chartSwap i) i (g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) q)) = g5ConjPhasePt q at h2
    rw [h2, h4el_conjPhase_invol]; exact hq
  have hJsw : JOp (chartSwap (chartSwap i)) = JOp i := congrArg JOp (hSwap i)
  have hB_an : f1ZIsAnalytic m V_mid (JOp (chartSwap i) (f1ZConj A)) := by
    simpa only [JOp, hSwap i] using ((hQuant.2.2.2.2.2 (chartSwap i) i _ V_mid (h4el_conjPhaseSet_open hVto) (h4el_conjPhaseSet_conic hVtc) (fun _ h => hDci.2.2.2.1 (hVt h))
      hVmid_o hVmid_c (fun _ h => hDi.2.2.1 h.1) (fun _ h => h.2)).2.2.2.2.1 m _ (hC2a.2.1.1 m _ _ (h4el_f1Z_mono hB2a m Vs Vt A hVto hVtc hMap hA))).1
  have hJlocV := hQuant.2.2.2.2.2 i (chartSwap i) (f1ConjPhaseSet V_mid) Vt (h4el_conjPhaseSet_open hVmid_o) (h4el_conjPhaseSet_conic hVmid_c)
    (fun _ h => hDi.2.2.2.1 h.1) hVto hVtc (fun _ h => by simpa [hSwap i] using hDci.2.2.1 (hVt h)) hMapBack
  have hZ_mid := h4el_f1Z_mono hB2a 0 _ V_mid _ hVmid_o hVmid_c (fun _ h => h.1) hZi.1.1
  have hB_bar := hC2a.2.1.1 m _ _ hB_an; have hZ_bar := hC2a.2.1.1 0 _ _ hZ_mid
  have hWay1 : f1ZEqOn Vt (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj A))))))))
      (g5Ad (JOp i (f1ZConj (ZOp i))) m (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj A))))) :=
    h4el_eqOn_trans (hJlocV.1 _ _ (h4el_f1ZConj_eqOn (hZi.2 V_mid V_mid hVmid_o hVmid_c (fun _ h => h.1) hVmid_o hVmid_c (fun _ h => h.1) Set.Subset.rfl m _ hB_an)))
      (h4el_eqOn_trans (hJlocV.1 _ _ (hTr.1.2.1 V_mid m (ZOp i) _ hZ_mid hB_an))
        (h4el_eqOn_trans (hJlocV.2.2.2.2.2.1 m 0 _ _ (by simpa using h4el_f1ZProd_an hB2a 0 m _ _ _ hZ_bar hB_bar) (h4el_f1ZAdj_an hB2a 0 _ _ hZ_bar))
          (h4el_f1ZProd_congr hB2a Vt m 0 _ _ _ _ hVto (hJlocV.2.2.2.2.2.1 0 m _ _ hZ_bar hB_bar) (hJlocV.2.2.2.2.2.2 0 _ hZ_bar))))
  have hWay2 : f1ZEqOn Vt (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj A))))))))
      (g5Ad (ZOp (chartSwap i)) m (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj A))))) := fun d q hq => by
    have hRaw := hZci.2 Vt Vt hVto hVtc hVt hVto hVtc hVt Set.Subset.rfl m _ (hJlocV.2.2.2.2.1 m _ hB_bar).1 d q hq
    change JOp (chartSwap (chartSwap i)) (f1ZConj (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj A))))))) d q.1 q.2 =
      g5Ad (ZOp (chartSwap i)) m (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj A)))) d q.1 q.2 at hRaw
    rwa [hJsw] at hRaw
  have hRes := h4el_eqOn_trans (h4el_eqOn_symm hWay1) hWay2
  intro d q hq; have h' := hRes d q hq
  change g5Ad (JOp i (f1ZConj (ZOp i))) m (JOp (chartSwap (chartSwap i)) (f1ZConj (JOp (chartSwap i) (f1ZConj A)))) d q.1 q.2 =
    g5Ad (ZOp (chartSwap i)) m (JOp (chartSwap (chartSwap i)) (f1ZConj (JOp (chartSwap i) (f1ZConj A)))) d q.1 q.2
  rwa [hJsw]

private abbrev h4elIsStdModIsoOn {ι : Type} (O : IndependentOperatorTuple ι) (i : ι)
    (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt) (φ_st : F1PhasePt → F1PhasePt)
    (st : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec) : Prop :=
  ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V' →
    let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
    (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' m1 m2 → opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧ opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
    (∀ d (c : ℂ) v, opModIsAnalytic d W'' v → opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧ opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
    (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
    (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
    (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
      IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s → Set.MapsTo φ_st (h3Tube V'' rZ'' rTh'') U'' →
      ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v → opModEqOn W'' (iso (O.modAct 0 i P v)) (opStdModAct m d (st P) (iso v)))

/-- Descend `r ↦ opModPrincipal 0 (iso r.rep.val) p.1 p.2` along any inverted local straightening
to `H1RootGermV1 O 0 i p`, with ZERO `h4HasOrder0SymbolLaw` assumption. -/
private lemma h4el_germ_iso_read (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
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
    simpa [h4el_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ hpt, h3BaseQ, Prod.eta] using h1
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
    fun hs => h4el_opMod_mono (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic hW0s hs
  have hLiftFib : ∀ {s1 s2 : H1SymbolSection W}, H1SymbolFiberRel O 0 i U W p s1 s2 →
      opModPrincipal 0 (iso s1.val) p.1 p.2 = opModPrincipal 0 (iso s2.val) p.1 p.2 := fun {s1 s2} hRel => by
    cases hRel with
    | agree h => exact (hI0.1 0 _ _ (hAn0 s1.property) (hAn0 s2.property) (h4el_modEq_mono hW0s h)).1 0 p hpW0
    | lower u hu heq =>
        have h1 := (hI0.1 0 _ _ (hAn0 s1.property) (h4el_opModAdd_an (hAn0 s2.property) (hAn0 u.property)) (h4el_modEq_mono hW0s heq)).1 0 p hpW0
        have h2 := (hI0.2.1 0 _ _ (hAn0 s2.property) (hAn0 u.property)).1 0 p hpW0
        have h3 : (iso u.val) 0 p.1 p.2 = 0 := ((hI0.2.2.2.1 (-1) _ (hAn0 hu)).1).1 0 (by omega) p hpW0
        simpa [opModPrincipal, opModAdd, h3] using h1.trans h2
    | balance P hP u z ha' hb' =>
        have hP0 := h4el_f1Z_mono hB2a 0 U (U ∩ U_s) P (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.1) hP
        have hIsoAct := hI0.2.2.2.2.2 (U ∩ U_s) r1 r2 hr1 (min_le_left _ _) hr2 (min_le_left _ _)
          (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.2) hMap 0 0 P u.val hP0 (hAn0 u.property)
        have hStAn : f1ZIsAnalytic 0 (h3Tube V0 r1 r2) (st P) :=
          ((hStSh (U ∩ U_s) (h3Tube V0 r1 r2) (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.2)
            (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic
            (fun _ ⟨a1, b1, c1, d1, e1⟩ => ⟨a1, hV0s b1, lt_of_lt_of_le c1 (min_le_left _ _), lt_of_lt_of_le d1 (min_le_left _ _), lt_of_lt_of_le e1 (min_le_left _ _)⟩) hMap).2.2.2.2.1 0 P hP0).1
        have hStdAn : opModIsAnalytic 0 W0 (O.modAct 0 i P u.val) := by
          have hEqOn : opModEqOn W0 (O.modAct 0 i P u.val) (opModAdd s1.val (opModSmul (-1) z.val)) := fun d' pt hpt' => by
            have h := ha' d' pt (hW0s hpt'); simp only [opModAdd, opModSmul] at h ⊢; rw [h]; ring
          have hA2 := h4el_opModAdd_an (hAn0 s1.property) (h4el_opModSmul_an (-1) (hAn0 z.property))
          exact ⟨fun k hk pt hpt' => by rw [hEqOn k pt hpt']; exact hA2.1 k hk pt hpt', hA2.2.1, hA2.2.2.1, hA2.2.2.2.1,
            fun r => ⟨fun qt hqt => ((hA2.2.2.2.2.1 r).1 qt hqt).congr (Filter.eventually_of_mem (hA2.2.1.mem_nhds hqt) fun q' hq' => (hEqOn _ _ hq').symm),
              fun qt hqt c hc => by change O.modAct 0 i P u.val (0 - r) _ _ = c ^ (0 - (r : ℤ)) * O.modAct 0 i P u.val (0 - r) _ _; rw [hEqOn _ _ (hA2.2.2.1 qt hqt c hc), hEqOn _ _ hqt]; exact (hA2.2.2.2.2.1 r).2 qt hqt c hc⟩,
            fun K hKc hK => let ⟨M, A, hM, hA, hG⟩ := hA2.2.2.2.2.2 K hKc hK
              ⟨M, A, hM, hA, fun r qt hqt => by change ‖O.modAct 0 i P u.val (0 - r) _ _‖ ≤ _; rw [hEqOn _ _ (hK hqt)]; exact hG r qt hqt⟩⟩
        have hLHS := ((hI0.1 0 _ _ (hAn0 s1.property) (h4el_opModAdd_an (hAn0 z.property) hStdAn) (h4el_modEq_mono hW0s ha')).1 0 p hpW0).trans
          ((hI0.2.1 0 _ _ (hAn0 z.property) hStdAn).1 0 p hpW0)
        have hRHS := ((hI0.1 0 _ _ (hAn0 s2.property) (h4el_opModAdd_an (hAn0 z.property) (h4el_opModSmul_an _ (hAn0 u.property))) (h4el_modEq_mono hW0s hb')).1 0 p hpW0).trans
          ((hI0.2.1 0 _ _ (hAn0 z.property) (h4el_opModSmul_an _ (hAn0 u.property))).1 0 p hpW0)
        have hSm := (hI0.2.2.1 0 (f1Principal 0 P (h1SymbolSkyLift O 0 i p)) u.val (hAn0 u.property)).1 0 p hpW0
        have hEqG := hB2a.1.2.2 V0 r1 r2 W0 0 0 (st P) (iso u.val) Metric.isOpen_ball hr1 hr2 (h4el_cone_open Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩) hStAn (hI0.2.2.2.1 0 _ (hAn0 u.property)).1
        have hPr := (hB2a.2.2.1 (h3Tube V0 r1 r2) W0 (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hr1], by simp [hr2], by simp [hr2]⟩)).2.2.2.2.2.2.2.2
          (st P) (iso u.val) hStAn (hI0.2.2.2.1 0 _ (hAn0 u.property)).1 p hpW0
        have hStPr : f1Principal 0 (st P) (![0, p.1.1, p.1.2], ![p.2, 0, 0]) = f1Principal 0 P (h1SymbolSkyLift O 0 i p) := by
          have hpT : (![0, p.1.1, p.1.2], ![p.2, 0, 0]) ∈ h3Tube V0 r1 r2 := ⟨hpt, by simpa [h3BaseQ] using hpW0.1, by simp [hr1], by simp [hr2], by simp [hr2]⟩
          have h1 := ((hStSh (U ∩ U_s) (h3Tube V0 r1 r2) (hL.1.inter hUso) (fun _ h c hc => ⟨hL.2.1 _ h.1 c hc, hUsc _ h.2 c hc⟩) (fun _ h => h.2)
            (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic
            (fun _ ⟨a1, b1, c1, d1, e1⟩ => ⟨a1, hV0s b1, lt_of_lt_of_le c1 (min_le_left _ _), lt_of_lt_of_le d1 (min_le_left _ _), lt_of_lt_of_le e1 (min_le_left _ _)⟩)
            hMap).2.2.2.2.1 0 P hP0).2 _ hpT
          obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨⟨hpt, hV0s hpT.2.1, lt_of_lt_of_le hpT.2.2.1 (min_le_left _ _), lt_of_lt_of_le hpT.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hpT.2.2.2.2 (min_le_left _ _)⟩, rfl, rfl, rfl, hpt⟩
          rw [h1]; dsimp only; rw [hEq]
          have hBaseEq : (h3BaseQ (![0, p.1.1, p.1.2], ![p.2, 0, 0]) 0, h3BaseQ (![0, p.1.1, p.1.2], ![p.2, 0, 0]) 1) = p.1 := by
            simp [h3BaseQ]
          rw [hBaseEq]
          have hScale : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 p.1) i) t' =
              ((h1SymbolSkyLift O 0 i p).1, (t' * p.2⁻¹) • (h1SymbolSkyLift O 0 i p).2) := by
            unfold h1SymbolSkyLift; rw [h4el_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ hpt, mul_one]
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
  have hA := (hI0.1 0 _ _ (h4el_opMod_mono (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic (hW0s.trans hWa) a.rep.property) (hAn0 v.property) (h4el_modEq_mono hW0s ha)).1 0 p hpW0
  have hB := (hI0.1 0 _ _ (h4el_opMod_mono (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic (hW0s.trans hWb) b.rep.property) (hAn0 w.property) (h4el_modEq_mono hW0s hb)).1 0 p hpW0
  exact hA.trans (hFibEq.trans hB.symm)

/-- Two root-atlas charts over the same operator chart `i` give identical `h1GermAngularReadV1` readings. -/
private lemma h4el_atlas_same_index_read {Lam : ℂ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} (hO : IsIndependentOperatorObjectV2 Lam O)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r)
    {a b : α} (hab : C.index a = C.index b) (hXa : (0 : MPt) ∈ C.X a) (hXb : (0 : MPt) ∈ C.X b)
    {p : (ℂ × ℂ) × ℂ} (ha : p ∈ h1SymbolCone (C.V a)) (hb : p ∈ h1SymbolCone (C.V b))
    (rep : H1RootGermRepV1 O 0 (C.index a) p) :
    h1GermAngularReadV1 (C.line a) 0 hXa p ha (Quot.mk _ rep) =
      h1GermAngularReadV1 (C.line b) 0 hXb p hb (Quot.mk _ (hab ▸ rep)) := by
  have hMod0 := h4el_modAt0 hO
  let W0 := rep.W ∩ h1SymbolCone (C.V a ∩ C.V b)
  have hW0o : IsOpen W0 := rep.lift.2.2.2.1.inter (h4el_cone_open ((C.open_angle a).inter (C.open_angle b)))
  have hW0c : ∀ pt ∈ W0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W0 :=
    fun _ h => ⟨h.2.2, fun _ hc => ⟨(rep.lift.2.2.2.2.1 _ h.1).2 _ hc, h.2.1, mul_ne_zero hc h.2.2⟩⟩
  have hpW0 : p ∈ W0 := ⟨rep.at_point, ⟨ha.1, hb.1⟩, ha.2⟩
  have hL0 : OpModDomLiftsInto O 0 (C.index a) rep.U W0 :=
    ⟨rep.lift.1, rep.lift.2.1, rep.lift.2.2.1, hW0o, hW0c, fun _ h => rep.lift.2.2.2.2.2.1 h.1, fun _ h => rep.lift.2.2.2.2.2.2 _ h.1⟩
  have hDomSelf : ∀ pt ∈ W0, pt ∈ opModDomOv O 0 (C.index a) (C.index a) := fun pt hpt => by
    have hL := hL0.2.2.2.2.2.2 pt hpt
    have hD := hL0.2.2.2.2.2.1 hpt
    have hOOp : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 pt.1) (C.index a)) pt.2 ∈ O.OOp (C.index a) (C.index a) :=
      (hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.1.choose_spec.1)
        (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 pt.1 pt.2 (hW0c _ hpt).1).2.1 _ _ hL.1 hL.1
    refine ⟨hD, fun h => (h rfl).elim, fun h => (h rfl).elim, hL.1, hL.1, hOOp, ?_⟩
    simpa [p1p1Coord, p1FactorCoord] using hD
  have hOvSelf : OpModOvPair O 0 (C.index a) (C.index a) W0 W0 :=
    ⟨hW0o, hW0c, hDomSelf, hW0o, hW0c, hDomSelf, fun pt hpt => by simpa [p1p1Coord, p1FactorCoord] using hpt⟩
  have hRepAn := h4el_opMod_mono hW0o hW0c (fun _ h => h.1) rep.rep.property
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
      ⟨rep.rep.val, hRepAn⟩, ⟨O.tauMod 0 (C.index a) (C.index b) rep.rep.val, hab ▸ hTauAn⟩, h4el_modEq_refl _, h4el_modEq_refl _,
      Quot.sound (H1SymbolFiberRel.agree (h4el_modEq_symm (by simpa [hab] using hTauEq)))⟩
  have hEq2 : ∀ (j : ι) (hj : C.index a = j),
      (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := j) (p := p)) ⟨rep.U, W0, hj ▸ hL0, hpW0, ⟨rep.rep.val, hRepAn⟩⟩ : H1RootGermV1 O 0 j p) =
      Quot.mk _ (hj ▸ rep) := by
    rintro _ rfl
    exact Quot.sound ⟨rep.U, W0, hL0, hpW0, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h.1,
      ⟨rep.rep.val, hRepAn⟩, ⟨rep.rep.val, hRepAn⟩, h4el_modEq_refl _, h4el_modEq_refl _, rfl⟩
  rw [hEq1, hAng, hEq2 (C.index b) hab]

/-- Local semilinearity of `T_loc` on the shrunken tube `(h3Tube V_loc rZ_loc rTh_loc, W_loc, W_loc)`. -/
private lemma h4el_real_mod_square_Tloc_semi
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym} {TOp_full : ι → ι → ι → ι → F1ZSym}
    {ZOp : ι → F1ZSym} {FMod : ι → ι → OpModSec → OpModSec}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hSwap : ∀ i, chartSwap (chartSwap i) = i)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff) 1 k)
    {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i)}
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)}
    (hComp : IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O 1 (fun _ => 1) id id
      ⟨conjCalibratedAffineHom J_aff, 1, k, TOp_full, FMod⟩ Cbar (h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0))
    (hZSpec : ∀ i,
      let Dsq := opRealDsqV2 O J_aff chartSwap i
      g5IsNormalizedUnitary Dsq (ZOp i) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj P)))) (g5Ad (ZOp i) m P))
    (i : ι) (q0 : ℂ × ℂ) (V' : Set H3ModQ) (rZ' rTh' : ℝ)
    (U_s : Set F1PhasePt) (φ_st φInv_st : F1PhasePt → F1PhasePt)
    (st stInv : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec)
    (hUsSub : U_s ⊆ O.UOp i)
    (hStSh : f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st)
    (hStInvSh : f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') U_s stInv φInv_st)
    (hStRI : ∀ W, IsOpen W → f1IsConic W → W ⊆ h3Tube V' rZ' rTh' → ∀ m P, f1ZIsAnalytic m W P → f1ZEqOn W (st (stInv P)) P)
    (hIso' : h4elIsStdModIsoOn O i V' rZ' rTh' U_s φ_st st iso isoInv)
    (r_loc rZ_loc rTh_loc : ℝ) (hrZ_loc : 0 < rZ_loc) (hrTh_loc : 0 < rTh_loc)
    (hrZ_le : rZ_loc ≤ rZ') (hrTh_le : rTh_loc ≤ rTh')
    (hVloc_V' : Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc ⊆ V')
    (U_loc : Set F1PhasePt) (hUloc_o : IsOpen U_loc) (hUloc_c : f1IsConic U_loc)
    (hUloc_sub : U_loc ⊆ U_s ∩ opRealDsqV2 O J_aff chartSwap i)
    (hMap_Uloc : Set.MapsTo φ_st (h3Tube (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc) rZ_loc rTh_loc) U_loc)
    (hMapInv_Uloc : Set.MapsTo φInv_st U_loc (h3Tube (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc) rZ_loc rTh_loc))
    (hL_loc : OpModDomLiftsInto O 0 i U_loc (h1SymbolCone (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc)))
    (V_s2 : Set H3ModQ) (hVs2_o : IsOpen V_s2)
    (hPair1 : OpCompModPair (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)
      (opConjModDom (h1SymbolCone (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc))) (opConjModDom (h1SymbolCone V_s2)))
    (hPair2 : OpCompModPair (conjOpTuple O) O (conjCalibratedAffineHom J_aff) (chartSwap i) i
      (h1SymbolCone V_s2) (h1SymbolCone (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc))) :
    let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
    let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
    h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc h4GermStdModAct h4GermStdModAct id
      (fun w => iso (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (FMod (chartSwap i) i (opModSecConj (FMod i (chartSwap i) (opModSecConj (isoInv w))))))) := by
  intro V_loc W_loc
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hBase0' : (conjCalibratedAffineHom J_aff).base 0 = 0 := hJ.2.1.2.1
  let jMod : ι → OpModSec → OpModSec := fun a => FMod a (chartSwap a)
  have hMod0O := h4el_modAt0 hO; have hDsq := fun a => h4el_real_dsq_props hO hObar hJ hSwap hQuant a
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_s2
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_s2
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_loc
  let T_loc : OpModSec → OpModSec := fun w => iso (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w))))))
  have hI_loc := hIso' V_loc Metric.isOpen_ball hVloc_V'
  have hF1 := (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).1 _ _ hPair1
  have hF2 := (hComp.2.2.2.2.2.2.2.1 (chartSwap i) i).1 _ _ hPair2
  have hZ_loc := h4el_f1Z_mono hB2a 0 _ U_loc _ hUloc_o hUloc_c (fun _ h => (hUloc_sub h).2) (hZSpec i).1.1
  have hZa_loc := h4el_f1ZAdj_an hB2a 0 _ _ hZ_loc
  have hStepAn : ∀ d w, opModIsAnalytic d W_loc w → opModIsAnalytic d W_loc (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w))))) := fun d w hw =>
    hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w hw).2)))
  have hStepEq : ∀ d w1 w2, opModIsAnalytic d W_loc w1 → opModIsAnalytic d W_loc w2 → opModEqOn W_loc w1 w2 →
      opModEqOn W_loc (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w1))))) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w2))))) :=
    fun d w1 w2 hw1 hw2 heq => hF2.1 d _ _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w1 hw1).2)))
      (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w2 hw2).2)))
      (by simpa [W_t1, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w1 hw1).2)
        (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w2 hw2).2) (h4el_opModSecConj_eqOn (hI_loc.1 d w1 w2 hw1 hw2 heq).2)))
  have hZaAn : ∀ {d'' u'}, opModIsAnalytic d'' W_loc u' →
      opModIsAnalytic d'' {pt | ![pt.1.1, pt.1.2] ∈ V_loc ∧ pt.2 ≠ 0} (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) u') := fun {d'' u'} hu' => by
    have h := hMod0O.2.2.2.2.2.1 i U_loc W_loc 0 d'' (f1ZAdjoint 0 (ZOp i)) u' hL_loc hZa_loc hu'
    rwa [zero_add] at h
  refine ⟨fun d w1 w2 hw1 hw2 heq => (hI_loc.1 d _ _ (hZaAn (hStepAn d w1 hw1)) (hZaAn (hStepAn d w2 hw2))
      (hMod0O.2.2.2.2.1 i _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc (hStepAn d w1 hw1) (hStepAn d w2 hw2) (h4el_eqOn_refl _) (hStepEq d w1 w2 hw1 hw2 heq))).1,
    fun d w1 w2 hw1 hw2 => by
      have h1 := hI_loc.2.2.2.1 d w1 hw1 |>.2; have h2 := hI_loc.2.2.2.1 d w2 hw2 |>.2
      have hAddC : ∀ u1 u2, opModSecConj (opModAdd u1 u2) = opModAdd (opModSecConj u1) (opModSecConj u2) := fun _ _ => by funext _ _ _; simp [opModSecConj, opModAdd]
      have hS1 := h4el_modEq_trans (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (h4el_opModAdd_an hw1 hw2)).2) (h4el_opModAdd_an (hTr.1.2.2.1 d _ _ h1) (hTr.1.2.2.1 d _ _ h2))
        (by rw [← hAddC]; exact h4el_opModSecConj_eqOn (hI_loc.2.1 d w1 w2 hw1 hw2).2)) (hF1.2.1 d _ _ (hTr.1.2.2.1 d _ _ h1) (hTr.1.2.2.1 d _ _ h2))
      have hS2 := h4el_modEq_trans (hF2.1 d _ _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (h4el_opModAdd_an hw1 hw2)).2)))
        (h4el_opModAdd_an (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1)))
          (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h2))))
        (by simpa [W_t1, h4el_opConjModDom_invol, hAddC] using h4el_opModSecConj_eqOn hS1))
        (hF2.2.1 d _ _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1)))
          (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h2))))
      have hS3 := h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc (hStepAn d _ (h4el_opModAdd_an hw1 hw2))
        (h4el_opModAdd_an (hStepAn d w1 hw1) (hStepAn d w2 hw2)) (h4el_eqOn_refl _) hS2)
        (hMod0O.2.2.2.2.2.2.2.2.2.2.1 i _ _ 0 d _ _ _ hL_loc hZa_loc (hStepAn d w1 hw1) (hStepAn d w2 hw2))
      exact h4el_modEq_trans (hI_loc.1 d _ _ (hZaAn (hStepAn d _ (h4el_opModAdd_an hw1 hw2)))
        (h4el_opModAdd_an (hZaAn (hStepAn d w1 hw1)) (hZaAn (hStepAn d w2 hw2))) hS3).1
        (hI_loc.2.1 d _ _ (hZaAn (hStepAn d w1 hw1)) (hZaAn (hStepAn d w2 hw2))).1,
    fun d c w hw => by
      have h1 := (hI_loc.2.2.2.1 d w hw).2
      have hSmC : ∀ (a : ℂ) u, opModSecConj (opModSmul a u) = opModSmul (star a) (opModSecConj u) := fun _ _ => by funext _ _ _; simp [opModSecConj, opModSmul]
      have hS1 := h4el_modEq_trans (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (h4el_opModSmul_an c hw)).2) (h4el_opModSmul_an (star c) (hTr.1.2.2.1 d _ _ h1))
        (by rw [← hSmC]; exact h4el_opModSecConj_eqOn (hI_loc.2.2.1 d c w hw).2)) (hF1.2.2.1 d (star c) _ (hTr.1.2.2.1 d _ _ h1))
      have hS2 := h4el_modEq_trans (hF2.1 d _ _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (h4el_opModSmul_an c hw)).2)))
        (h4el_opModSmul_an c (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1))))
        (by simpa [W_t1, h4el_opConjModDom_invol, hSmC] using h4el_opModSecConj_eqOn hS1))
        (hF2.2.2.1 d c _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ h1))))
      have hS3 := h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc (hStepAn d _ (h4el_opModSmul_an c hw))
        (h4el_opModSmul_an c (hStepAn d w hw)) (h4el_eqOn_refl _) hS2) (hMod0O.2.2.2.2.2.2.2.2.2.2.2.1 i _ _ 0 d c _ _ hL_loc hZa_loc (hStepAn d w hw))
      exact h4el_modEq_trans (hI_loc.1 d _ _ (hZaAn (hStepAn d _ (h4el_opModSmul_an c hw)))
        (h4el_opModSmul_an c (hZaAn (hStepAn d w hw))) hS3).1
        (hI_loc.2.2.1 d c _ (hZaAn (hStepAn d w hw))).1,
    fun d w hw => (hI_loc.2.2.2.1 d _ (hZaAn (hStepAn d w hw))).1,
    fun m d' P w hP hw => by
      let Q : F1ZSym := stInv P
      have hTubeSub : h3Tube V_loc rZ_loc rTh_loc ⊆ h3Tube V' rZ' rTh' :=
        fun _ ⟨a1, b1, c1, d1, e1⟩ => ⟨a1, hVloc_V' b1, lt_of_lt_of_le c1 hrZ_le, lt_of_lt_of_le d1 hrTh_le, lt_of_lt_of_le e1 hrTh_le⟩
      have hQ_an : f1ZIsAnalytic m U_loc Q :=
        ((hStInvSh (h3Tube V_loc rZ_loc rTh_loc) U_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic hTubeSub
          hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) hMapInv_Uloc).2.2.2.2.1 m P hP).1
      have hStQ : f1ZEqOn (h3Tube V_loc rZ_loc rTh_loc) (st Q) P :=
        hStRI (h3Tube V_loc rZ_loc rTh_loc) (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic hTubeSub m P hP
      have hStQ_an : f1ZIsAnalytic m (h3Tube V_loc rZ_loc rTh_loc) (st Q) :=
        ((hStSh U_loc (h3Tube V_loc rZ_loc rTh_loc) hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic
          hTubeSub hMap_Uloc).2.2.2.2.1 m Q hQ_an).1
      have hInt : ∀ {d'' u}, opModIsAnalytic d'' W_loc u →
          opModEqOn W_loc (isoInv (h4GermStdModAct P u)) (O.modAct 0 i Q (isoInv u)) := fun {d'' u} hu => by
        have h1 := hI_loc.2.2.2.2.2 U_loc rZ_loc rTh_loc hrZ_loc hrZ_le hrTh_loc hrTh_le hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) hMap_Uloc m d'' Q (isoInv u) hQ_an (hI_loc.2.2.2.1 d'' u hu).2
        have h2 := hB2a.1.2.2 V_loc rZ_loc rTh_loc W_loc m d'' (st Q) (iso (isoInv u)) Metric.isOpen_ball hrZ_loc hrTh_loc (h4el_cone_open Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩) hStQ_an (hI_loc.2.2.2.1 d'' _ (hI_loc.2.2.2.1 d'' u hu).2).1
        have h3 := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).1 m d'' (st Q) P (iso (isoInv u)) u
          hStQ_an hP (hI_loc.2.2.2.1 d'' _ (hI_loc.2.2.2.1 d'' u hu).2).1 hu hStQ (hI_loc.2.2.2.2.1 d'' u hu).2
        have hAnG := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d'' P u hP hu
        exact h4el_modEq_trans (hI_loc.1 (m + d'') _ _ hAnG (hI_loc.2.2.2.1 (m + d'') _ (hMod0O.2.2.2.2.2.1 i _ _ m d'' _ _ hL_loc hQ_an (hI_loc.2.2.2.1 d'' u hu).2)).1
          (h4el_modEq_symm (h4el_modEq_trans h1 (h4el_modEq_trans (h4el_modEq_symm h2) h3)))).2 (hI_loc.2.2.2.2.1 (m + d'') _ (hMod0O.2.2.2.2.2.1 i _ _ m d'' _ _ hL_loc hQ_an (hI_loc.2.2.2.1 d'' u hu).2)).1
      let U_mid : Set F1PhasePt := {q ∈ opRealDsqV2 O J_aff chartSwap (chartSwap i) | g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) q) ∈ U_loc}
      have hUmid_o : IsOpen U_mid := isOpen_iff_mem_nhds.mpr fun q ⟨hqD, hqU⟩ => by
        have hq' : q ∈ opCompDtgt Obar O J_rev i (chartSwap i) := by simpa [hSwap i] using (hDsq (chartSwap i)).2.2.1 hqD
        filter_upwards [(hDsq (chartSwap i)).1.mem_nhds hqD,
          (h4el_cont_conjPhase.continuousAt.comp (h4el_phaseContAt hObar hO hJ.2.1 hq' (hQuant.2.2.2.2.1 i (chartSwap i) q hq'))).eventually (hUloc_o.mem_nhds hqU)] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      have hUmid_c : f1IsConic U_mid := fun q ⟨hqD, hqU⟩ c hc => by
        refine ⟨(hDsq (chartSwap i)).2.1 q hqD c hc, ?_⟩
        rw [h4el_phaseHom Obar J_rev i (chartSwap i) q hc]
        have h2 : g5ConjPhasePt ((opCompPhaseMap Obar J_rev i (chartSwap i) q).1, c • (opCompPhaseMap Obar J_rev i (chartSwap i) q).2) =
            ((g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) q)).1, star c • (g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) q)).2) :=
          Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
        rw [h2]; exact hUloc_c _ hqU (star c) (star_ne_zero.mpr hc)
      have hMap_Umid : Set.MapsTo (opCompPhaseMap Obar J_rev (chartSwap i) i) U_loc (f1ConjPhaseSet U_mid) := fun q hq => by
        refine ⟨(hDsq i).2.2.2.2.2 (hUloc_sub hq).2, ?_⟩
        change g5ConjPhasePt (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q))) ∈ U_loc
        have hInvQ : opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q)) = g5ConjPhasePt q :=
          (interior_subset (hUloc_sub hq).2).2.2
        rw [hInvQ, h4el_conjPhase_invol]; exact hq
      have hL_s1 : OpModDomLiftsInto Obar 0 i (f1ConjPhaseSet U_loc) W_s1 := h4el_conj_liftInv hL_loc
      have hL_t1 : OpModDomLiftsInto O 0 (chartSwap i) U_mid W_t1 := by
        refine ⟨hUmid_o, hUmid_c, fun _ h => (hDsq (chartSwap i)).2.2.2.1 h.1, h4el_opConjModDom_open (h4el_cone_open hVs2_o), h4el_opConjModDom_conic h4el_cone_conic,
          fun pt hpt => hBase0 ▸ (hPair1.2.2.2.2.2.1 hpt).1.1, fun ⟨q, t⟩ hqt => ?_⟩
        have hIn := hBase0 ▸ (hPair1.2.2.2.2.2.1 hqt).1.2.1
        refine ⟨hIn, ?_⟩
        obtain ⟨q1, hq1, hMap1⟩ := hPair1.2.2.2.2.2.2 (q, t) hqt
        have hU1 := (hL_loc.2.2.2.2.2.2 (conjAngular q1, star t) hq1).2
        have h1 : g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) (star t))) ∈ U_mid :=
          hMap_Umid hU1
        have hC_eq : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) (star t)))) =
            atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i) := by
          obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJ.2.1.2.2.2.2.2.2.2.1 _ _ hMap1
          have hD1 := (hUloc_sub hU1).2
          have hQ1 : Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q1 = conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) := by
            simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAngular]
          have hSame0 := h4el_atlasSame_trans (h4el_calObj hObar).1.1
            (hJ.2.1.2.2.2.2.2.2.1.1 (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i)) p0
              (by simpa [Obar, J_rev, hBase0', h4el_phaseToContact_contactToPhase _ (star_ne_zero.mp hqt.2)] using (hPair1.2.2.2.2.2.1 hqt).1.2.2.2.1) hp0V
              (h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 ⟨hIn, rfl⟩) (hBase0' ▸ hp0S))) hp0I
          have hIn_q1 : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q1) i := by
            rw [hQ1]; simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using (hL_loc.2.2.2.2.2.2 _ hq1).1
          have hEq_y := (h4el_atlasCoord_eq_of_same (h4el_calObj hObar).1.1 hSame0 hIn_q1).2
          rw [hQ1] at hEq_y
          have hEq_z : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i))) i =
              conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) := by
            simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol] using hEq_y
          set q_m := g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) (star t)))
          have hInv2 : opCompPhaseMap Obar J_rev i (chartSwap i) q_m =
              g5ConjPhasePt (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) (star t)) :=
            (interior_subset hD1).2.2
          have hpc_ne : (opCompPhaseMap Obar J_rev i (chartSwap i) q_m).2 0 ≠ 0 := by
            rw [hInv2]; simp [g5ConjPhasePt, conjVec, f1ContactToPhase, star_ne_zero.mp hqt.2]
          have hC_back : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q_m)) i =
              conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) := by
            have hL := h4el_phaseToContact_contactToPhase (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q_m)) i) hpc_ne
            change f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) q_m) = _ at hL
            rw [hInv2, h4el_phaseToContact_conj, h4el_phaseToContact_contactToPhase _ (star_ne_zero.mpr (star_ne_zero.mp hqt.2))] at hL; exact hL.symm
          have hIn_qm : q_m ∈ opCompDtgt Obar O J_rev i (chartSwap i) := (interior_subset hD1).2.1
          have hIn_q : AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i))) i := by
            simpa [Obar, J_rev, hBase0', h4el_phaseToContact_contactToPhase _ (star_ne_zero.mp hqt.2)] using (hPair1.2.2.2.2.2.1 hqt).1.2.2.2.2.1
          have hVtgt_q : atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i) ∈ J_rev.Vtgt (chartSwap i) := by
            simpa [Obar, J_rev, hBase0', h4el_phaseToContact_contactToPhase _ (star_ne_zero.mp hqt.2)] using (hPair1.2.2.2.2.2.1 hqt).1.2.2.2.1
          have hM_qm := hJ.2.1.2.2.2.2.2.2.2.2.1 _ _ ⟨(chartSwap i, f1PhaseToContact q_m), h4el_atlasSame_refl (h4el_calObj hO).1.1 ((hJ.2.1.2.2.2.2.1.1 (chartSwap i)).2 hIn_qm.2.1), hIn_qm.2.1, h4el_atlasSame_chart (phiA := Obar.phiY) hIn_qm.2.2.1⟩
          have hM_q := hJ.2.1.2.2.2.2.2.2.2.2.1 _ _ ⟨(chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i)),
            h4el_atlasSame_refl (h4el_calObj hO).1.1 ((hJ.2.1.2.2.2.2.1.1 (chartSwap i)).2 hVtgt_q),
            hVtgt_q, h4el_atlasSame_chart (phiA := Obar.phiY) hIn_q⟩
          obtain ⟨pa, hpaS, hpaV, hpaI⟩ := hM_qm; obtain ⟨pb, hpbS, hpbV, hpbI⟩ := hM_q
          have hSab := h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 hpaI)
            (h4el_atlasSame_trans (h4el_calObj hO).1.1 (hJ.2.1.2.2.2.2.2.1.1 pa pb hpaV hpbV
              (h4el_atlasSame_trans (h4el_calObj hObar).1.1 (h4el_atlasSame_symm (h4el_calObj hObar).1.1 hpaS) ((hC_back.trans hEq_z.symm) ▸ hpbS))) hpbI)
          exact (((h4el_calObj hO).1.1.2.2.1 (chartSwap i)).2 _ ((hJ.2.1.2.2.2.2.1.1 (chartSwap i)).2 hIn_qm.2.1)).symm.trans hSab.2
        set p_im1 := g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) (star t)))
        have hp_ne : p_im1.2 0 ≠ 0 := (hO.2.2.2.2.1 (chartSwap i)).1 ((hDsq (chartSwap i)).2.2.2.1 h1.1)
        have hSc := hUmid_c _ h1 (t * (p_im1.2 0)⁻¹) (mul_ne_zero (star_ne_zero.mp hqt.2) (inv_ne_zero hp_ne))
        have hEqP : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q) (chartSwap i)) t =
            (p_im1.1, (t * (p_im1.2 0)⁻¹) • p_im1.2) := by
          have hEq1 : (p_im1.1, (t * (p_im1.2 0)⁻¹) • p_im1.2) =
              ((f1ContactToPhase (f1PhaseToContact p_im1) (p_im1.2 0)).1, (t * (p_im1.2 0)⁻¹) • (f1ContactToPhase (f1PhaseToContact p_im1) (p_im1.2 0)).2) := by
            rw [h4el_contactToPhase_phaseToContact hp_ne]
          rw [← hC_eq, hEq1, h4el_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
        rwa [hEqP]
      have hSemi1 := (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).2.2 (f1ConjPhaseSet U_loc) U_mid W_s1 W_t1 hPair1 hL_s1 (hBase0.symm ▸ hL_t1)
        (fun _ h => by simpa [hSwap i] using (hDsq (chartSwap i)).2.2.1 h.1) (fun _ h => h.2) m d' (f1ZConj Q) (opModSecConj (isoInv w)) (hC2a.2.1.1 m _ _ hQ_an) (hTr.1.2.2.1 d' _ _ (hI_loc.2.2.2.1 d' w hw).2)
      have hKQ_an : f1ZIsAnalytic m U_mid (k i (chartSwap i) (f1ZConj Q)) :=
        ((hQuant.2.2.2.2.2 i (chartSwap i) (f1ConjPhaseSet U_loc) U_mid (h4el_conjPhaseSet_open hUloc_o) (h4el_conjPhaseSet_conic hUloc_c) (fun _ h => hUsSub (hUloc_sub h).1)
          hUmid_o hUmid_c (fun _ h => by simpa [hSwap i] using (hDsq (chartSwap i)).2.2.1 h.1) (fun _ h => h.2)).2.2.2.2.1 m _ (hC2a.2.1.1 m _ _ hQ_an)).1
      have hSemi2 := (hComp.2.2.2.2.2.2.2.1 (chartSwap i) i).2.2 (f1ConjPhaseSet U_mid) U_loc W_s2 W_loc hPair2
        (by simpa [W_t1, h4el_opConjModDom_invol] using h4el_conj_liftInv hL_t1) (hBase0.symm ▸ hL_loc)
        (fun _ h => (hDsq i).2.2.1 (hUloc_sub h).2) hMap_Umid m d' (f1ZConj (k i (chartSwap i) (f1ZConj Q))) (opModSecConj (jMod i (opModSecConj (isoInv w))))
        (hC2a.2.1.1 m _ _ hKQ_an) (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d' _ _ (hF1.2.2.2 d' _ (hTr.1.2.2.1 d' _ _ (hI_loc.2.2.2.1 d' w hw).2)))
      have hSqQ := (hZSpec i).2 U_loc U_loc hUloc_o hUloc_c (fun _ h => hUsSub (hUloc_sub h).1) hUloc_o hUloc_c (fun _ h => (hUloc_sub h).2) Set.Subset.rfl m Q hQ_an
      have hChain1 : opModEqOn W_loc (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv (h4GermStdModAct P w))))))
          (O.modAct 0 i (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj Q)))) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w)))))) := by
        have hAnG := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d' P w hP hw
        have h1 := hF1.1 (m + d') _ _ (hTr.1.2.2.1 (m + d') _ _ (hI_loc.2.2.2.1 (m + d') _ hAnG).2)
          (hTr.1.2.2.1 (m + d') _ _ (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (hI_loc.2.2.2.1 d' w hw).2)) (h4el_opModSecConj_eqOn (hInt hw))
        have h2 : opModEqOn W_t1 (jMod i (opModSecConj (O.modAct 0 i Q (isoInv w)))) (O.modAct 0 (chartSwap i) (k i (chartSwap i) (f1ZConj Q)) (jMod i (opModSecConj (isoInv w)))) := by
          have hT := hTr.1.2.2.2 O i (f1ZConj Q) (opModSecConj (isoInv w))
          rw [h4el_f1ZConj_invol, h4el_opModSecConj_invol] at hT
          simpa [Obar, J_rev, jMod, hBase0', hT] using hSemi1
        have h3 := hF2.1 (m + d') _ _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 (m + d') _ _ (hF1.2.2.2 (m + d') _ (hTr.1.2.2.1 (m + d') _ _ (hI_loc.2.2.2.1 (m + d') _ hAnG).2)))
          (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 (m + d') _ _ (hMod0O.2.2.2.2.2.1 (chartSwap i) _ _ m d' _ _ hL_t1 hKQ_an (hF1.2.2.2 d' _ (hTr.1.2.2.1 d' _ _ (hI_loc.2.2.2.1 d' w hw).2))))
          (by simpa [W_t1, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (h4el_modEq_trans h1 h2))
        have h4 : opModEqOn W_loc (FMod (chartSwap i) i (opModSecConj (O.modAct 0 (chartSwap i) (k i (chartSwap i) (f1ZConj Q)) (jMod i (opModSecConj (isoInv w))))))
            (O.modAct 0 i (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj Q)))) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w)))))) := by
          have hT := hTr.1.2.2.2 O (chartSwap i) (f1ZConj (k i (chartSwap i) (f1ZConj Q))) (opModSecConj (jMod i (opModSecConj (isoInv w))))
          rw [h4el_f1ZConj_invol, h4el_opModSecConj_invol] at hT
          simpa [Obar, J_rev, hBase0', hT] using hSemi2
        exact h4el_modEq_trans h3 h4
      have hAdAn : f1ZIsAnalytic m U_loc (g5Ad (ZOp i) m Q) := by
        simpa [g5Ad] using h4el_f1ZProd_an hB2a m 0 U_loc _ _ (by simpa only [zero_add] using h4el_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) hZa_loc
      have hKK_an : f1ZIsAnalytic m U_loc (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj Q)))) :=
        ((hQuant.2.2.2.2.2 (chartSwap i) i (f1ConjPhaseSet U_mid) U_loc (h4el_conjPhaseSet_open hUmid_o) (h4el_conjPhaseSet_conic hUmid_c) (fun _ h => (hDsq (chartSwap i)).2.2.2.1 h.1)
          hUloc_o hUloc_c (fun _ h => (hDsq i).2.2.1 (hUloc_sub h).2) hMap_Umid).2.2.2.2.1 m _ (hC2a.2.1.1 m _ _ hKQ_an)).1
      set u := FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w))))
      have hu_an : opModIsAnalytic d' W_loc u := hStepAn d' w hw
      have hComm : opModEqOn W_loc (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (O.modAct 0 i (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj Q)))) u))
          (O.modAct 0 i Q (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) u)) := by
        have h1 := hMod0O.2.2.2.2.1 i _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
          (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hKK_an hu_an) (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hAdAn hu_an)
          (h4el_eqOn_refl _) (hMod0O.2.2.2.2.1 i _ _ m d' _ _ _ _ hL_loc hKK_an hAdAn hu_an hu_an hSqQ (h4el_modEq_refl _))
        have h3 := hMod0O.2.2.2.2.2.2.2.1 i _ _ m 0 d' (f1ZProd 0 m (ZOp i) Q) (f1ZAdjoint 0 (ZOp i)) u hL_loc
          (by simpa only [zero_add] using h4el_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) hZa_loc hu_an
        have h4 := hMod0O.2.2.2.2.1 i _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
          (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hAdAn hu_an)
          (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc (by simpa only [zero_add] using h4el_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
          (h4el_eqOn_refl _) h3
        have h5 := hMod0O.2.2.2.2.2.2.2.1 i _ _ 0 m d' (ZOp i) Q (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) u) hL_loc hZ_loc hQ_an (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an)
        have h6 := h4el_modEq_trans (h4el_modEq_symm (hMod0O.2.2.2.2.2.2.2.1 i _ _ 0 0 (m + d') (f1ZAdjoint 0 (ZOp i)) (ZOp i) (O.modAct 0 i Q (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) u)) hL_loc hZa_loc hZ_loc
          (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an))))
          (h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 (m + d') _ _ _ _ hL_loc (h4el_f1ZProd_an hB2a 0 0 U_loc _ _ hZa_loc hZ_loc) (h4el_f1ZOne_an hB2a U_loc hUloc_o hUloc_c).1
            (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
            (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
            (h4el_eqOn_mono (fun _ h => (hUloc_sub h).2) (hZSpec i).1.2.2.1) (h4el_modEq_refl _))
            (hMod0O.2.2.2.2.2.2.1 i _ _ (m + d') _ hL_loc (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an))))
        exact h4el_modEq_trans h1 (h4el_modEq_trans h4 (h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
          (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc (by simpa only [zero_add] using h4el_f1ZProd_an hB2a 0 m U_loc _ _ hZ_loc hQ_an) (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an))
          (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 (m + d') _ _ hL_loc hZ_loc (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d' _ _ hL_loc hZa_loc hu_an)))
          (h4el_eqOn_refl _) h5) h6))
      have hEnd := h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 (m + d') _ _ _ _ hL_loc hZa_loc hZa_loc
        (hStepAn (m + d') _ ((hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d' P w hP hw))
        (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hKK_an hu_an) (h4el_eqOn_refl _) hChain1) hComm
      have hAnT : opModIsAnalytic d' W_loc (T_loc w) := (hI_loc.2.2.2.1 d' _ (hZaAn hu_an)).1
      have hRHS_eq : opModEqOn W_loc (iso (O.modAct 0 i Q (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) u))) (h4GermStdModAct P (T_loc w)) := by
        have h1 := hI_loc.2.2.2.2.2 U_loc rZ_loc rTh_loc hrZ_loc hrZ_le hrTh_loc hrTh_le hUloc_o hUloc_c (fun _ h => (hUloc_sub h).1) hMap_Uloc m d' Q _ hQ_an (hZaAn hu_an)
        have h2 := hB2a.1.2.2 V_loc rZ_loc rTh_loc W_loc m d' (st Q) (T_loc w) Metric.isOpen_ball hrZ_loc hrTh_loc (h4el_cone_open Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩) hStQ_an hAnT
        have h3 := (hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).1 m d' (st Q) P (T_loc w) (T_loc w)
          hStQ_an hP hAnT hAnT hStQ (h4el_modEq_refl _)
        exact h4el_modEq_trans h1 (h4el_modEq_trans (h4el_modEq_symm h2) h3)
      exact h4el_modEq_trans (hI_loc.1 (m + d') _ _ (hZaAn (hStepAn (m + d') _ ((hB2a.2.2.1 (h3Tube V_loc rZ_loc rTh_loc) W_loc (h4el_tube_open Metric.isOpen_ball) h4el_tube_conic (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
          (fun pt hpt' => ⟨hpt'.2, by simpa [h3BaseQ] using hpt'.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩)).2.1 m d' P w hP hw)))
        (hMod0O.2.2.2.2.2.1 i _ _ m d' _ _ hL_loc hQ_an (hZaAn hu_an)) hEnd).1 hRHS_eq⟩

private lemma h4el_real_mod_square_cancel
    {t1 t2 s0 a1 a2 nu1 nu2 : ℂ}
    (h1 : t1 * star nu2 = a1 * star s0 * nu1)
    (h2 : t2 * star nu1 = a2 * star t1 * nu2)
    (ha : a2 * star a1 = 1) (hs0 : s0 ≠ 0) (hnu1 : nu1 ≠ 0) (hnu2 : nu2 ≠ 0) : t2 = s0 := by
  have ht1 : t1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mp (right_ne_zero_of_mul_eq_one ha)) (star_ne_zero.mpr hs0)) hnu1 h1.symm
  have hMul : t2 * star nu1 * star (t1 * star nu2) = a2 * star t1 * nu2 * star (a1 * star s0 * nu1) := by
    rw [← h1, h2]
  have hL : t2 * star nu1 * star (t1 * star nu2) = t2 * (star t1 * star nu1 * nu2) := by
    simp only [star_mul', star_star]; ring
  have hR : a2 * star t1 * nu2 * star (a1 * star s0 * nu1) = (a2 * star a1) * s0 * (star t1 * star nu1 * nu2) := by
    simp only [star_mul', star_star]; ring
  rw [hL, hR, ha, one_mul] at hMul
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr ht1) (star_ne_zero.mpr hnu1)) hnu2) hMul

/-- Antilinear slit-read conjugation bridge on `(Cbar, C0)`. -/
private lemma h4el_real_mod_square_readConj
    (hTr : T_h_4c2d_real_structure_transport_v1)
    {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (hC_conj_read : ∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (Cbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
      v.W ⊆ h1SymbolCone (Cbar.V a) →
      h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
        star ((C0.line a).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 p)) 1 *
          opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))
    (hC_idx : ∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧ Cbar.V a = h4elConjQ ⁻¹' C0.V a)
    (hNuConj : ∀ I z, h1ProjectiveFlatReadV1 (Cbar.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) = star (h1ProjectiveFlatReadV1 (C0.flat 0) I z))
    (a : γ) (I : F1ConeCoverIdx) (z : F1QuadricPt)
    (hp : h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z) ∈ h1SymbolCone (Cbar.V a))
    (r : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hW : r.W ⊆ h1SymbolCone (Cbar.V a)) :
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) (Cbar.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) hp (Quot.mk _ r) =
    star (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 ((hC_idx a).2.2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I z
      (by rw [← h4el_conjModPt_invol (h1RootOpMarkV1 I z), ← h4el_h1RootOpMark_conj]
          exact ⟨by simpa [(hC_idx a).2.2.2, h4elConjQ, h1ProjectiveAngleV1, h4elConjModPt, conjAngular] using hp.1, star_ne_zero.mpr hp.2⟩)
      (Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, by simpa [h4el_sigma_zero, (hC_idx a).1] using h4el_conj_lift r.lift,
        by simpa [h4el_h1RootOpMark_conj, opConjModDom, h4elConjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)) := by
  unfold h1GermSlitReadV1
  have hMk : h4elConjModPt (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)) = h1RootOpMarkV1 I z := by
    rw [h4el_h1RootOpMark_conj, h4el_conjModPt_invol]
  have h1 := hC_conj_read a 0 ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) _ hp r hW
  have hp0 : h1RootOpMarkV1 I z ∈ h1SymbolCone (C0.V a) := by
    rw [← hMk]; exact ⟨by simpa [(hC_idx a).2.2.2, h4elConjQ, h1ProjectiveAngleV1, h4elConjModPt, conjAngular] using hp.1, star_ne_zero.mpr hp.2⟩
  have h2 := (C0.line a).model_reads 0 ((hC_idx a).2.2.1.symm ▸ Set.mem_univ (0 : MPt)) (h1RootOpMarkV1 I z) hp0
    ⟨f1ConjPhaseSet r.U, opConjModDom r.W, by simpa [h4el_sigma_zero, (hC_idx a).1] using h4el_conj_lift r.lift,
      by simpa [h4el_h1RootOpMark_conj, opConjModDom, h4elConjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩
    (fun _ h => ⟨by simpa [(hC_idx a).2.2.2, h4elConjQ, conjAngular] using (hW h).1, star_ne_zero.mp (hW h).2⟩)
  have hAngEq : h1ProjectiveAngleV1 (h1RootOpMarkV1 I z) = h4elConjQ (h1ProjectiveAngleV1 (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z))) := by
    rw [← hMk]; rfl
  have hLin : ∀ w : ℂ, (C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z)) w =
      (C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z)) 1 * w :=
    fun w => by simpa [smul_eq_mul, mul_comm] using ((C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z))).map_smul w 1
  have hAng1 : h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cbar ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) _ hp (Quot.mk _ r) =
      star (h1GermAngularReadV1 (h4SingleRootSliceLineV1 C0 ((hC_idx a).2.2.1.symm ▸ Set.mem_univ (0 : MPt)) rfl) 0 (Set.mem_singleton _) (h1RootOpMarkV1 I z) hp0
        (Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, by simpa [h4el_sigma_zero, (hC_idx a).1] using h4el_conj_lift r.lift,
          by simpa [h4el_h1RootOpMark_conj, opConjModDom, h4elConjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)) := by
    change h1GermAngularReadV1 (Cbar.line a) 0 ((hC_idx a).2.1.symm ▸ Set.mem_univ (0 : MPt)) _ hp (Quot.mk _ r) = _
    rw [h1]; congr 1
    change _ = (C0.line a).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z)) ((C0.line a).model 0 _ (h1RootOpMarkV1 I z) hp0 _)
    rw [h2, hLin, hAngEq]; congr 1; dsimp only
    have hP1 : (h1RootOpMarkV1 I z).1 = conjAngular (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)).1 := by rw [← hMk]
    have hP2 : (h1RootOpMarkV1 I z).2 = star (h1RootOpMarkV1 (conjConeCoverIdx I) (conjQuadricPt z)).2 := by rw [← hMk]
    rw [hP1, hP2]
  rw [hAng1, hNuConj I z, ← star_mul']

/-- Contact-factor cancellation identity for the two-step antilinear involution on `Dsq`. -/
private lemma h4el_real_mod_square_factor1
    {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i)}
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)}
    (i : ι) (q0 : ℂ × ℂ) (t0 : ℂ)
    (hpt0_dom : (q0, t0) ∈ O.modDom 0 i)
    (hq0_Dsq : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1 ∈ opRealDsqV2 O J_aff chartSwap i)
    (hq0_in_O : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i)
    (R1 R2 : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar
      (h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0))
    (hR1i : R1.P.i = i) (hR1j : R1.P.j = chartSwap i) (hR2i : R2.P.i = chartSwap i) (hR2j : R2.P.j = i)
    (hC_mid : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) (chartSwap i) i
      (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1))) =
      atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))) (chartSwap i))
    (hQ_mid : (conjOpTuple O).Q 0 ((conjOpTuple O).modPatch (chartSwap i)).1 ((conjOpTuple O).modPatch (chartSwap i)).2
        (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1) =
      conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))))
    (hq_mid_tgt : (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1), (1 : ℂ)) ∈
      h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i))
    (r_loc : ℝ) (hr_loc : 0 < r_loc)
    (hR1_angle_back : ∀ u : H3ModQ, u ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc →
      h4elConjQ (R2.P.angle u) ∈ R1.window → R1.P.angle (h4elConjQ (R2.P.angle u)) = h4elConjQ u)
    (hq_mid_in_R1 : (![(conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).1,
      (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).2] : H3ModQ) ∈ R1.window) :
    ((O.coneFrame ((conjCalibratedAffineHom J_aff).base 0) / (conjOpTuple O).coneFrame 0) * R2.contactFactor ![q0.1, q0.2]) *
      star ((O.coneFrame ((conjCalibratedAffineHom J_aff).base 0) / (conjOpTuple O).coneFrame 0) *
        R1.contactFactor ![(conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).1,
          (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1)).2]) = 1 := by
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hBase0' : (conjCalibratedAffineHom J_aff).base 0 = 0 := hJ.2.1.2.1
  have hMod0O := h4el_modAt0 hO
  have hR1spec := R1.P.spec
  set q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
  set q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
  have hUnitProd : J_rev.unit (chartSwap i) i (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1)) (chartSwap i)) *
      star (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i)) = 1 := by
    let q1 : F1PhasePt := f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1
    have hq1_pc : f1PhaseToContact q1 = atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i :=
      h4el_phaseToContact_contactToPhase _ one_ne_zero
    have hq1_p0 : q1.2 0 = 1 := rfl
    have hY1 : atlasCoord Obar.phiY (J_rev.fInv (i, f1PhaseToContact q1)) (chartSwap i) =
        atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1)) (chartSwap i) := by
      have := congrArg conjVec hC_mid
      rw [h4el_phaseToContact_conj, h4el_conjVec_invol] at this
      have hp_ne : (opCompPhaseMap Obar J_rev (chartSwap i) i q1).2 0 ≠ 0 :=
        (hObar.2.2.2.2.1 (chartSwap i)).1 (interior_subset hq0_Dsq).1.2.2.2
      have hPC : f1PhaseToContact (opCompPhaseMap Obar J_rev (chartSwap i) i q1) =
          atlasCoord Obar.phiY (J_rev.fInv (i, f1PhaseToContact q1)) (chartSwap i) :=
        h4el_phaseToContact_contactToPhase _ (by simpa [opCompPhaseMap, f1ContactToPhase] using hp_ne)
      rw [← hPC, this, hQ_mid]; simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
    have hY2 : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q1)))) i =
        atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i := by
      rw [hC_mid]
      have hBack := hR1_angle_back ![q0.1, q0.2] (Metric.mem_ball_self hr_loc)
        (by rw [show h4elConjQ (R2.P.angle ![q0.1, q0.2]) = ![q_mid.1, q_mid.2] from by funext a; fin_cases a <;> rfl]; exact hq_mid_in_R1)
      have hMap1 := (hR1spec.2.2.2.2.2.2.2.1 ![q_mid.1, q_mid.2] (R1.in_parent hq_mid_in_R1)).2.2
      have hA1 : R1.P.angle ![q_mid.1, q_mid.2] = h4elConjQ ![q0.1, q0.2] := by
        rw [show (![q_mid.1, q_mid.2] : H3ModQ) = h4elConjQ q_s2 from by funext a; fin_cases a <;> rfl]; exact hBack
      rw [hR1i, hR1j, hA1] at hMap1
      obtain ⟨p1, hp1S, hp1V, hp1I⟩ := hJ.2.1.2.2.2.2.2.2.2.1 _ _ hMap1
      have hSame1 := h4el_atlasSame_trans (h4el_calObj hObar).1.1
        (hJ.2.1.2.2.2.2.2.2.1.1 (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i)) p1
          (by simpa [hBase0', h4el_phaseToContact_contactToPhase _ one_ne_zero] using hq_mid_tgt.1.2.2.2.1) hp1V
          (h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 ⟨by simpa [hBase0', AtlasInChart, opToCalibratedAffine] using hq_mid_tgt.1.2.1, rfl⟩) (by simpa [hBase0'] using hp1S))) hp1I
      have hQu : Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0) = conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) := by
        simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAngular]
      have hIn_u : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i := by
        rw [hQu]; simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hq0_in_O
      exact (h4el_atlasCoord_eq_of_same (h4el_calObj hObar).1.1 (by simpa [h4elConjQ, conjAngular] using hSame1) hIn_u).2
    have hSq : (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q1))).2 0 = (g5ConjPhasePt q1).2 0 :=
      congrArg (fun p : F1PhasePt => p.2 0) (interior_subset hq0_Dsq).2.2
    have hSq' : J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i) *
        star (J_rev.unit (chartSwap i) i (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1)) (chartSwap i))) = 1 := by
      have hL : (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q1))).2 0 =
          J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i q1)))) i) *
          star (J_rev.unit (chartSwap i) i (atlasCoord Obar.phiY (J_rev.fInv (i, f1PhaseToContact q1)) (chartSwap i)) * q1.2 0) := rfl
      have hR : (g5ConjPhasePt q1).2 0 = star (q1.2 0) := rfl
      rw [hL, hR, hY2, hY1, hq1_p0, mul_one, star_one] at hSq; exact hSq
    simpa [star_mul', mul_comm] using congrArg star hSq'
  obtain ⟨W_cf, hW_cf, _, _, _, _, _, _, _, _, _, _, _, _, _, hCFNe, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hConeNe : O.coneFrame 0 ≠ 0 := hCFNe 0 (mem_of_mem_nhds hW_cf)
  have hSky1 : O.skyFrame 0 i q0 ≠ 0 := (hMod0O.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (q0, t0) hpt0_dom).2
  have hSky2 : O.skyFrame 0 (chartSwap i) q_mid ≠ 0 :=
    (hMod0O.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (chartSwap i) (q_mid, 1) (hBase0 ▸ hq_mid_tgt.1.1)).2
  have hR1a : R1.P.angle ![q_mid.1, q_mid.2] = ![star q0.2, star q0.1] := by
    have hb := hR1_angle_back ![q0.1, q0.2] (Metric.mem_ball_self hr_loc)
      (by rw [show h4elConjQ (R2.P.angle ![q0.1, q0.2]) = ![q_mid.1, q_mid.2] from by funext a; fin_cases a <;> rfl]; exact hq_mid_in_R1)
    have hqm_eq : h4elConjQ q_s2 = ![q_mid.1, q_mid.2] := by funext a; fin_cases a <;> rfl
    rw [← hqm_eq, hb]; rfl
  have hU2_ne : J_rev.unit (chartSwap i) i (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1)) (chartSwap i)) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hUnitProd
  have hU1_inv : star (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i)) =
      (J_rev.unit (chartSwap i) i (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1)) (chartSwap i)))⁻¹ :=
    eq_inv_of_mul_eq_one_right hUnitProd
  simp only [Obar, J_rev, conjOpTuple, q_s2] at hU1_inv hU2_ne
  unfold H4RootedPhysicalSliceWindowV1.contactFactor
  simp only [hR2i, hR2j, hR1i, hR1j, hBase0, hR1a, Matrix.cons_val_zero, Matrix.cons_val_one, J_rev, conjOpTuple, h4el_sigma_zero,
    star_mul', star_div₀, star_inv₀, star_star, show (star q0.2, star q0.1) = conjAngular q0 from rfl]
  rw [hU1_inv, show conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1) = q_mid from rfl,
    show (q_mid.1, q_mid.2) = q_mid from rfl, show (q0.1, q0.2) = q0 from rfl,
    show conjAngular (conjAngular q0) = q0 from by simp [conjAngular]]
  field_simp [hConeNe, star_ne_zero.mpr hConeNe, hSky1, hSky2, star_ne_zero.mpr hSky2, hU2_ne]

/-- Principal symbol equality `opModPrincipal 0 (T_loc opModGen0) q0 t0 = opModPrincipal 0 opModGen0 q0 t0`. -/
private lemma h4el_real_mod_square_princ1
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
    {ZOp : ι → F1ZSym} {FMod : ι → ι → OpModSec → OpModSec}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (hC0_std : h4RootSliceStandardAtV1 C0)
    (hC_conj_flat : ∀ I z, Cbar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hC_conj_read : ∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (Cbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
      v.W ⊆ h1SymbolCone (Cbar.V a) →
      h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
        star ((C0.line a).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 p)) 1 *
          opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))
    (hC_idx : ∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧ Cbar.V a = h4elConjQ ⁻¹' C0.V a)
    (hZSpec : ∀ i,
      let Dsq := opRealDsqV2 O J_aff chartSwap i
      g5IsNormalizedUnitary Dsq (ZOp i) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj P)))) (g5Ad (ZOp i) m P))
    (i : ι) (q0 : ℂ × ℂ) (t0 : ℂ) (ht0 : t0 ≠ 0)
    (hpt0_dom : (q0, t0) ∈ O.modDom 0 i)
    (hq0_Dsq : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1 ∈ opRealDsqV2 O J_aff chartSwap i)
    (hq0_in_O : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i)
    (R1 R2 : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar
      (h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0))
    (hR1i : R1.P.i = i) (hR1j : R1.P.j = chartSwap i) (hR2i : R2.P.i = chartSwap i) (hR2j : R2.P.j = i)
    (hR1c : R1.center = ![star (R2.P.angle ![q0.1, q0.2] 1), star (R2.P.angle ![q0.1, q0.2] 0)])
    (hq0_in_R2 : (![q0.1, q0.2] : H3ModQ) ∈ R2.window)
    (hSlit1 : h4GluedSliceWindowSlitMarkComparisonV1 R1 FMod)
    (hSlit2 : h4GluedSliceWindowSlitMarkComparisonV1 R2 FMod)
    (hC_mid : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) (chartSwap i) i
      (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1))) =
      atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))) (chartSwap i))
    (hQ_mid : (conjOpTuple O).Q 0 ((conjOpTuple O).modPatch (chartSwap i)).1 ((conjOpTuple O).modPatch (chartSwap i)).2
        (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1) =
      conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2
        (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1))))
    (hq_mid_tgt : (conjAngular (R2.P.angle ![q0.1, q0.2] 0, R2.P.angle ![q0.1, q0.2] 1), (1 : ℂ)) ∈
      h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i))
    (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt) (φ_st : F1PhasePt → F1PhasePt)
    (st : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec)
    (hV'o : IsOpen V') (hrZ' : 0 < rZ') (hrTh' : 0 < rTh')
    (hUso : IsOpen U_s) (hUsc : f1IsConic U_s) (hUsSub : U_s ⊆ O.UOp i)
    (hφAn : AnalyticOnNhd ℂ φ_st (h3Tube V' rZ' rTh')) (hφMap : Set.MapsTo φ_st (h3Tube V' rZ' rTh') U_s)
    (hφHom : ∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 → φ_st (q.1, c • q.2) = ((φ_st q).1, c • (φ_st q).2))
    (hφLam : ∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set,
      ∃ t : ℂ, t ≠ 0 ∧ φ_st q = f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (h3BaseQ q 0, h3BaseQ q 1)) i) t)
    (hStSh : f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st)
    (hIso' : h4elIsStdModIsoOn O i V' rZ' rTh' U_s φ_st st iso isoInv)
    (hq0V' : (![q0.1, q0.2] : H3ModQ) ∈ V')
    (r_loc : ℝ) (hr_loc : 0 < r_loc)
    (hR1_angle_back : ∀ u : H3ModQ, u ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc →
      h4elConjQ (R2.P.angle u) ∈ R1.window → R1.P.angle (h4elConjQ (R2.P.angle u)) = h4elConjQ u)
    (U_loc : Set F1PhasePt) (hUloc_o : IsOpen U_loc) (hUloc_c : f1IsConic U_loc)
    (hUloc_sub : U_loc ⊆ U_s ∩ opRealDsqV2 O J_aff chartSwap i)
    (hL_loc : OpModDomLiftsInto O 0 i U_loc (h1SymbolCone (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc)))
    (hVloc_sub : Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc ⊆ V' ∧
      Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc ⊆ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ opRealDmodSqV2 O J_aff chartSwap i} ∧
      Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc ⊆ R2.window ∧
      Set.MapsTo R2.P.angle (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc) (h4elConjQ ⁻¹' R1.window))
    (hVs2_o : IsOpen (R2.P.angle '' Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc))
    (hStepAn0 : opModIsAnalytic 0 (h1SymbolCone (Metric.ball (![q0.1, q0.2] : H3ModQ) r_loc))
      (FMod (chartSwap i) i (opModSecConj (FMod i (chartSwap i) (opModSecConj (isoInv opModGen0)))))) :
    opModPrincipal 0 (iso (O.modAct 0 i (f1ZAdjoint 0 (ZOp i))
      (FMod (chartSwap i) i (opModSecConj (FMod i (chartSwap i) (opModSecConj (isoInv opModGen0))))))) q0 t0 =
      opModPrincipal 0 opModGen0 q0 t0 := by
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hBase0' : (conjCalibratedAffineHom J_aff).base 0 = 0 := hJ.2.1.2.1
  let C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => J_rev.base 0)
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i) := h4el_castAtlasBase hBase0.symm C0
  let jMod : ι → OpModSec → OpModSec := fun a => FMod a (chartSwap a)
  have hMod0O := h4el_modAt0 hO
  have hR1spec := R1.P.spec; have hR2spec := R2.P.spec
  set q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
  set q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
  let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
  let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
  let V_s2 : Set H3ModQ := R2.P.angle '' V_loc
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_s2
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_s2
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_loc
  have hI_loc := hIso' V_loc Metric.isOpen_ball hVloc_sub.1
  have hZ_loc := h4el_f1Z_mono hB2a 0 _ U_loc _ hUloc_o hUloc_c (fun _ h => (hUloc_sub h).2) (hZSpec i).1.1
  have hZa_loc := h4el_f1ZAdj_an hB2a 0 _ _ hZ_loc
  have hGen_an : opModIsAnalytic 0 W_loc opModGen0 := h4el_opModGen0_an hB2a W_loc (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic
  set v0 : OpModSec := isoInv opModGen0
  have hv0_an : opModIsAnalytic 0 W_loc v0 := (hI_loc.2.2.2.1 0 opModGen0 hGen_an).2
  obtain ⟨I2, z2, _, hz2, hMark2⟩ := h4el_exists_slit_pt (O.modPatch i) q0 ht0
  obtain ⟨I1, z1, _, hz1, hMark1⟩ := h4el_exists_slit_pt (O.modPatch (chartSwap i)) q_mid (star_ne_zero.mpr ht0)
  let I2bar := conjConeCoverIdx I2; let z2bar := conjQuadricPt z2
  let I1bar := conjConeCoverIdx I1; let z1bar := conjQuadricPt z1
  have hMark2bar : h1RootOpMarkV1 I2bar z2bar = (conjAngular q0, star t0) := by rw [h4el_h1RootOpMark_conj, hMark2]
  have hMark1bar : h1RootOpMarkV1 I1bar z1bar = ((q_s2 0, q_s2 1), t0) := by
    rw [h4el_h1RootOpMark_conj, hMark1]; simp [h4elConjModPt, q_mid, conjAngular]
  obtain ⟨U_s2, hL_s2_0⟩ := Cbar.lift R2.s 0 (by simp [(hC_idx R2.s).2.1])
  obtain ⟨U_t2, hL_t2_0⟩ := C.lift R2.t (J_rev.base 0) R2.target_base
  obtain ⟨U_s1, hL_s1_0⟩ := Cbar.lift R1.s 0 (by simp [(hC_idx R1.s).2.1])
  obtain ⟨U_t1, hL_t1_0⟩ := C.lift R1.t (J_rev.base 0) R1.target_base
  have hVs2_sub : V_s2 ⊆ R2.P.source ∩ Cbar.V R2.s := fun w ⟨u, hu, huw⟩ => huw ▸ ⟨(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_sub.2.2.1 hu))).1, R2.in_source (hVloc_sub.2.2.1 hu)⟩
  have hL_s2 : OpModDomLiftsInto Obar 0 R2.P.i U_s2 W_s2 := by
    rw [← R2.source_index]; exact ⟨hL_s2_0.1, hL_s2_0.2.1, hL_s2_0.2.2.1, h4el_cone_open hVs2_o, h4el_cone_conic,
      fun _ h => hL_s2_0.2.2.2.2.2.1 ⟨(hVs2_sub h.1).2, h.2⟩, fun _ h => hL_s2_0.2.2.2.2.2.2 _ ⟨(hVs2_sub h.1).2, h.2⟩⟩
  have hL_t2 : OpModDomLiftsInto O (J_rev.base 0) R2.P.j U_t2 W_loc := by
    rw [← R2.target_index]; exact ⟨hL_t2_0.1, hL_t2_0.2.1, hL_t2_0.2.2.1, h4el_cone_open Metric.isOpen_ball, h4el_cone_conic,
      fun _ h => hL_t2_0.2.2.2.2.2.1 ⟨R2.in_target (hVloc_sub.2.2.1 h.1), h.2⟩, fun _ h => hL_t2_0.2.2.2.2.2.2 _ ⟨R2.in_target (hVloc_sub.2.2.1 h.1), h.2⟩⟩
  let V_t1 : Set H3ModQ := h4elConjQ ⁻¹' V_s2
  let V_s1 : Set H3ModQ := h4elConjQ ⁻¹' V_loc
  have hVt1_sub : V_t1 ⊆ R1.window := fun w ⟨u, hu, huw⟩ => by
    have h1 : w = h4elConjQ (R2.P.angle u) := by rw [huw, h4el_conjQ_invol]
    rw [h1]; exact hVloc_sub.2.2.2 hu
  have hVs1_sub : V_s1 ⊆ R1.P.source ∩ Cbar.V R1.s := fun w hw => by
    have h1 : h4elConjQ (R2.P.angle (h4elConjQ w)) ∈ V_t1 := by
      show h4elConjQ (h4elConjQ (R2.P.angle (h4elConjQ w))) ∈ V_s2
      rw [h4el_conjQ_invol]; exact Set.mem_image_of_mem R2.P.angle hw
    have h2 := hR1_angle_back (h4elConjQ w) hw (hVt1_sub h1)
    rw [h4el_conjQ_invol] at h2; rw [← h2]; exact ⟨(hR1spec.2.2.2.2.2.2.2.1 _ (R1.in_parent (hVt1_sub h1))).1, R1.in_source (hVt1_sub h1)⟩
  have hMapR1_a : Set.MapsTo R1.P.angle V_t1 V_s1 := fun w ⟨u, hu, huw⟩ => by
    have h1 : w = h4elConjQ (R2.P.angle u) := by rw [huw, h4el_conjQ_invol]
    rw [h1, hR1_angle_back u hu (h1 ▸ hVt1_sub ⟨u, hu, huw⟩)]; simpa [V_s1, h4el_conjQ_invol] using hu
  have hMapR1_i : Set.MapsTo R1.P.angleInv V_s1 V_t1 := fun w hw => by
    have h1 : h4elConjQ (R2.P.angle (h4elConjQ w)) ∈ V_t1 := by
      show h4elConjQ (h4elConjQ (R2.P.angle (h4elConjQ w))) ∈ V_s2
      rw [h4el_conjQ_invol]; exact Set.mem_image_of_mem R2.P.angle hw
    have h2 := hR1_angle_back (h4elConjQ w) hw (hVt1_sub h1)
    rw [h4el_conjQ_invol] at h2
    have h3 := (hR1spec.2.2.2.2.2.2.2.1 _ (R1.in_parent (hVt1_sub h1))).2.1; rw [h2] at h3; rwa [h3]
  have hL_s1 : OpModDomLiftsInto Obar 0 R1.P.i U_s1 (h1SymbolCone V_s1) := by
    rw [← R1.source_index]; exact ⟨hL_s1_0.1, hL_s1_0.2.1, hL_s1_0.2.2.1, h4el_cone_open (Metric.isOpen_ball.preimage h4el_cont_conjQ), h4el_cone_conic,
      fun _ h => hL_s1_0.2.2.2.2.2.1 ⟨(hVs1_sub h.1).2, h.2⟩, fun _ h => hL_s1_0.2.2.2.2.2.2 _ ⟨(hVs1_sub h.1).2, h.2⟩⟩
  have hL_t1 : OpModDomLiftsInto O (J_rev.base 0) R1.P.j U_t1 (h1SymbolCone V_t1) := by
    rw [← R1.target_index]; exact ⟨hL_t1_0.1, hL_t1_0.2.1, hL_t1_0.2.2.1, h4el_cone_open (hVs2_o.preimage h4el_cont_conjQ), h4el_cone_conic,
      fun _ h => hL_t1_0.2.2.2.2.2.1 ⟨R1.in_target (hVt1_sub h.1), h.2⟩, fun _ h => hL_t1_0.2.2.2.2.2.2 _ ⟨R1.in_target (hVt1_sub h.1), h.2⟩⟩
  have hWs1_eq : h1SymbolCone V_s1 = W_s1 := by ext ⟨q, t⟩; simp [h1SymbolCone, V_s1, W_s1, W_loc, opConjModDom, conjAngular, h4elConjQ]
  have hWt1_eq : h1SymbolCone V_t1 = W_t1 := by ext ⟨q, t⟩; simp [h1SymbolCone, V_t1, W_t1, W_s2, opConjModDom, conjAngular, h4elConjQ]
  have hq_mid_in_R1 : (![q_mid.1, q_mid.2] : H3ModQ) ∈ R1.window := by
    rw [H4RootedPhysicalSliceWindowV1.window, hR1c]; exact Metric.mem_ball_self R1.positive_radius
  have hMark2bar_in_Vs1 : h1RootOpMarkV1 I2bar z2bar ∈ h1SymbolCone V_s1 := by
    rw [hMark2bar]; exact ⟨by show h4elConjQ (h4elConjQ ![q0.1, q0.2]) ∈ V_loc; rw [h4el_conjQ_invol]; exact Metric.mem_ball_self hr_loc, star_ne_zero.mpr ht0⟩
  have hMark1_in_Vt1 : h1RootOpMarkV1 I1 z1 ∈ h1SymbolCone V_t1 := by
    rw [hMark1]; exact ⟨by change h4elConjQ ![q_mid.1, q_mid.2] ∈ V_s2; exact ⟨![q0.1, q0.2], Metric.mem_ball_self hr_loc, by funext a; fin_cases a <;> simp [h4elConjQ, q_mid, q_s2, conjAngular]⟩, star_ne_zero.mpr ht0⟩
  have hMark1bar_in_Ws2 : h1RootOpMarkV1 I1bar z1bar ∈ W_s2 := by
    rw [hMark1bar]; exact ⟨⟨![q0.1, q0.2], Metric.mem_ball_self hr_loc, by funext a; fin_cases a <;> rfl⟩, ht0⟩
  have hS1_eq := (hSlit1.2 ![q_mid.1, q_mid.2] hq_mid_in_R1
    V_s1 V_t1 (Metric.isOpen_ball.preimage h4el_cont_conjQ) hVs1_sub (hVs2_o.preimage h4el_cont_conjQ) hVt1_sub hMapR1_a hMapR1_i
    U_s1 U_t1 hL_s1 hL_t1 I2bar I1 z2bar z1 (h4el_conjQuadric_slit.mpr hz2) hz1
    (by rw [hMark2bar]
        have hb := hR1_angle_back ![q0.1, q0.2] (Metric.mem_ball_self hr_loc) hq_mid_in_R1
        have hqm_eq : h4elConjQ q_s2 = ![q_mid.1, q_mid.2] := by funext a; fin_cases a <;> rfl
        rw [← hqm_eq, hb]; simp [h4elConjQ, conjAngular])
    (by rw [hMark1]; rfl) hMark2bar_in_Vs1 hMark1_in_Vt1
    ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩)
  obtain ⟨hf1, hEqR1, _⟩ := hS1_eq
  have hf1_conj : opModIsAnalytic 0 W_s2 (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))) := by
    have h1 : opModIsAnalytic 0 W_t1 (FMod R1.P.i R1.P.j (opModSecConj v0)) := hWt1_eq ▸ hf1
    simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 0 _ _ h1
  have hS2_eq := (hSlit2.2 ![q0.1, q0.2] hq0_in_R2 V_s2 V_loc hVs2_o hVs2_sub Metric.isOpen_ball hVloc_sub.2.2.1
    (fun _ h => Set.mem_image_of_mem R2.P.angle h)
    (fun _ ⟨u, hu, huw⟩ => by rw [← huw, (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_sub.2.2.1 hu))).2.1]; exact hu)
    U_s2 U_t2 hL_s2 hL_t2 I1bar I2 z1bar z2 (h4el_conjQuadric_slit.mpr hz1) hz2
    (by rw [hMark1bar]) (by rw [hMark2]; rfl) hMark1bar_in_Ws2
    (by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩)
    ⟨opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩)
  obtain ⟨hf2, hEqR2, _⟩ := hS2_eq
  have hNuConj : ∀ I z, h1ProjectiveFlatReadV1 (Cbar.flat 0) (conjConeCoverIdx I) (conjQuadricPt z) = star (h1ProjectiveFlatReadV1 (C0.flat 0) I z) := fun I z => by
    have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
    have hIdx : conjConeCoverIdx ((false, false), false) = ((false, false), false) := rfl
    simp [h1ProjectiveFlatReadV1, hC_conj_flat, h4el_conjIdx_invol, h4el_conjQuad_invol, hCal, hIdx, star_div₀]
  have hCastC_eq : ∀ (x1 : MPt) (hx : (0 : MPt) = x1),
      let C' := h4el_castAtlasBase hx C0
      (∀ a, C'.index a = C0.index a ∧ C'.V a = C0.V a) ∧
      (∀ I z, C'.flat x1 I z = C0.flat 0 I z) := by
    rintro _ rfl; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have hCC_eq := hCastC_eq (J_rev.base 0) hBase0.symm
  have hSingleCbarIdx : ∀ {a : γ} {j0 : ι} (hj : Cbar.index a = j0) (hb : (0 : MPt) ∈ Cbar.X a)
      (I : F1ConeCoverIdx) (z : F1QuadricPt) (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone (Cbar.V a))
      (r : H1RootGermRepV1 Obar 0 (Cbar.index a) (h1RootOpMarkV1 I z)),
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar hb hj) 0 (Set.mem_singleton _) (Cbar.flat 0) I z hp (Quot.mk _ (hj ▸ r)) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar hb rfl) 0 (Set.mem_singleton _) (Cbar.flat 0) I z hp (Quot.mk _ r) := by
    rintro _ _ rfl _ _ _ _ _; rfl
  have hCastC_read : ∀ (x1 : MPt) (hx : (0 : MPt) = x1) (a : γ) (hb : x1 ∈ (h4el_castAtlasBase hx C0).X a)
      (hb0 : (0 : MPt) ∈ C0.X a) (j0 : ι) (hj : (h4el_castAtlasBase hx C0).index a = j0)
      (I : F1ConeCoverIdx) (z : F1QuadricPt)
      (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone ((h4el_castAtlasBase hx C0).V a))
      (hp0 : h1RootOpMarkV1 I z ∈ h1SymbolCone (C0.V a))
      (r : H1RootGermRepV1 O x1 j0 (h1RootOpMarkV1 I z)),
      ∃ r0 : H1RootGermRepV1 O 0 (C0.index a) (h1RootOpMarkV1 I z),
        r0.U = r.U ∧ r0.W = r.W ∧ r0.rep.val = r.rep.val ∧
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h4el_castAtlasBase hx C0) hb hj) x1 (Set.mem_singleton _) ((h4el_castAtlasBase hx C0).flat x1) I z hp (Quot.mk _ r) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 hb0 rfl) 0 (Set.mem_singleton _) (C0.flat 0) I z hp0 (Quot.mk _ r0) := by
    rintro _ rfl _ _ _ _ rfl _ _ _ _ r; exact ⟨r, rfl, rfl, rfl, rfl⟩
  have hReadConj := h4el_real_mod_square_readConj hTr Cbar C0 hC_conj_read hC_idx hNuConj
  have hFactor1 := h4el_real_mod_square_factor1 hO hObar hJ i q0 t0 hpt0_dom hq0_Dsq hq0_in_O R1 R2
    hR1i hR1j hR2i hR2j hC_mid hQ_mid hq_mid_tgt r_loc hr_loc hR1_angle_back hq_mid_in_R1
  obtain ⟨fIso, hfIso⟩ := h4el_germ_iso_read hB2a hV'o hrZ' hrTh' hUso hUsc hφAn hφMap hφHom hφLam hStSh hIso' (p := (q0, t0)) hq0V' ht0
  have hFl_ne2 : C0.flat 0 I2 z2 ≠ 0 := (C0.flat_iso 0 ⟨R2.t, by simp [(hC_idx R2.t).2.2.1]⟩).2.1 I2 z2 hz2
  have hFl_ne1 : C0.flat 0 I1 z1 ≠ 0 := (C0.flat_iso 0 ⟨R1.t, by simp [(hC_idx R1.t).2.2.1]⟩).2.1 I1 z1 hz1
  have hNu1_ne : h1ProjectiveFlatReadV1 (C0.flat 0) I1 z1 ≠ 0 :=
    div_ne_zero hFl_ne1 ((C0.flat_iso 0 ⟨R1.t, by simp [(hC_idx R1.t).2.2.1]⟩).2.1 ((false, false), false) f1CalibratedConePt
      ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
  have hNu2_ne : h1ProjectiveFlatReadV1 (C0.flat 0) I2 z2 ≠ 0 :=
    div_ne_zero hFl_ne2 ((C0.flat_iso 0 ⟨R2.t, by simp [(hC_idx R2.t).2.2.1]⟩).2.1 ((false, false), false) f1CalibratedConePt
      ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
  have hR2t_in : h1RootOpMarkV1 I2 z2 ∈ h1SymbolCone (C0.V R2.t) := by
    rw [hMark2]; exact ⟨(hCC_eq.1 R2.t).2 ▸ R2.in_target hq0_in_R2, ht0⟩
  have hSlitInj : ∀ (g1 g2 : H1RootGermV1 O 0 (C0.index R2.t) (h1RootOpMarkV1 I2 z2)),
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in g1 =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in g2 → g1 = g2 := fun g1 g2 hEq => by
    unfold h1GermSlitReadV1 h1GermAngularReadV1 at hEq
    have h1 := mul_right_cancel₀ hNu2_ne hEq
    have h2 := ((h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I2 z2))).injective h1
    exact ((h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl).model 0 (Set.mem_singleton _) (h1RootOpMarkV1 I2 z2) hR2t_in).injective h2
  have hR2t_idx : C0.index R2.t = i := (hCC_eq.1 R2.t).1.symm.trans (R2.target_index.trans hR2j)
  have hR1s_idx : C0.index R1.s = i := (hC_idx R1.s).1.symm.trans (R1.source_index.trans hR1i)
  have hR1t_idx : C0.index R1.t = chartSwap i := (hCC_eq.1 R1.t).1.symm.trans (R1.target_index.trans hR1j)
  have hR2s_idx : C0.index R2.s = chartSwap i := (hC_idx R2.s).1.symm.trans (R2.source_index.trans hR2i)
  have hL_t2_0' : OpModDomLiftsInto O 0 (C0.index R2.t) U_t2 W_loc := by
    rw [hR2t_idx]; simpa [hBase0, hR2j] using hL_t2
  let repV0 : H1RootGermRepV1 O 0 (C0.index R2.t) (q0, t0) := ⟨U_t2, W_loc, hL_t2_0', ⟨Metric.mem_ball_self hr_loc, ht0⟩, ⟨v0, hv0_an⟩⟩
  let repSq : H1RootGermRepV1 O 0 (C0.index R2.t) (q0, t0) :=
    ⟨U_t2, W_loc, hL_t2_0', ⟨Metric.mem_ball_self hr_loc, ht0⟩, ⟨FMod R2.P.i R2.P.j (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))), hf2⟩⟩
  have hCastGerm : ∀ (j : ι) (hj : j = i) (p' : (ℂ × ℂ) × ℂ) (hp' : p' = (q0, t0)) (a b : H1RootGermRepV1 O 0 j (q0, t0)),
      (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := j) (p := p')) (hp'.symm ▸ a) : H1RootGermV1 O 0 j p') = Quot.mk _ (hp'.symm ▸ b) →
      (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := i) (p := (q0, t0))) (hj ▸ a) : H1RootGermV1 O 0 i (q0, t0)) = Quot.mk _ (hj ▸ b) := by
    rintro _ rfl _ rfl _ _ h; exact h
  have hCastFields : ∀ {j0 j1 : ι} (hj : j0 = j1) {p0 : (ℂ × ℂ) × ℂ} (r : H1RootGermRepV1 O 0 j0 p0),
      (hj ▸ r).U = r.U ∧ (hj ▸ r).W = r.W ∧ (hj ▸ r).rep.val = r.rep.val := by
    rintro _ _ rfl _ _; exact ⟨rfl, rfl, rfl⟩
  have hCastPtFields : ∀ {j0 : ι} {p0 p1 : (ℂ × ℂ) × ℂ} (hp : p0 = p1) (r : H1RootGermRepV1 O 0 j0 p0),
      (hp ▸ r).U = r.U ∧ (hp ▸ r).W = r.W ∧ (hp ▸ r).rep.val = r.rep.val := by
    rintro _ _ _ rfl _; exact ⟨rfl, rfl, rfl⟩
  have hReadV0_ne : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in
      (Quot.mk _ (hMark2.symm ▸ repV0)) ≠ 0 := by
    intro hZ
    let h0rep : H1RootGermRepV1 O 0 (C0.index R2.t) (q0, t0) :=
      ⟨U_t2, W_loc, hL_t2_0', ⟨Metric.mem_ball_self hr_loc, ht0⟩, ⟨fun _ _ _ => 0, h4el_opModZero_an (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic⟩⟩
    have h0r : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in
        (Quot.mk _ (hMark2.symm ▸ h0rep)) = 0 := by
      unfold h1GermSlitReadV1 h1GermAngularReadV1
      have hM := (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl).model_reads 0 (Set.mem_singleton _) (h1RootOpMarkV1 I2 z2) hR2t_in
        (hMark2.symm ▸ h0rep) (fun _ h => by rw [(hCastPtFields hMark2.symm h0rep).2.1] at h; exact ⟨(hCC_eq.1 R2.t).2 ▸ R2.in_target (hVloc_sub.2.2.1 h.1), h.2⟩)
      have hZsm : opModSmul (0 : ℂ) (fun _ _ _ => 0) = (fun _ _ _ => 0) := by funext _ _ _; simp [opModSmul]
      have hS0 := (hC0_std R2.t (by simp [(hC_idx R2.t).2.2.1]) V_loc Metric.isOpen_ball (fun _ h => (hCC_eq.1 R2.t).2 ▸ R2.in_target (hVloc_sub.2.2.1 h))).2 0
        (fun _ _ _ => 0) (h4el_opModZero_an (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic) 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
      rw [hZsm] at hS0; simp only [opModSmul, zero_mul] at hS0
      rw [hM]; simp only [h4SingleRootSliceLineV1, (hCastPtFields hMark2.symm h0rep).2.2, hMark2, h0rep, opModPrincipal, hS0, LinearEquiv.map_zero, zero_mul]
    have hQeq' := hCastGerm (C0.index R2.t) hR2t_idx (h1RootOpMarkV1 I2 z2) hMark2 repV0 h0rep (hSlitInj _ _ (hZ.trans h0r.symm))
    have hF := congrArg fIso hQeq'; rw [hfIso, hfIso, (hCastFields hR2t_idx repV0).2.2, (hCastFields hR2t_idx h0rep).2.2] at hF
    have hIsoV0 : opModPrincipal 0 (iso v0) q0 t0 = 1 := by
      have h := (hI_loc.2.2.2.2.1 0 opModGen0 hGen_an).2 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
      simpa [v0, opModPrincipal, opModGen0] using h
    have hIso0 : opModPrincipal 0 (iso (fun _ _ _ => 0)) q0 t0 = 0 := by
      have hZsm : opModSmul (0 : ℂ) (fun _ _ _ => 0) = (fun _ _ _ => 0) := by funext _ _ _; simp [opModSmul]
      have h := (hI_loc.2.2.1 0 0 (fun _ _ _ => 0) (h4el_opModZero_an (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic)).1 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
      rw [hZsm] at h; simpa [opModPrincipal, opModSmul] using h
    simp [repV0, h0rep, hIsoV0, hIso0] at hF
  have hRead1_s : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R1.source_base R1.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) I2bar z2bar
      ⟨(hVs1_sub hMark2bar_in_Vs1.1).2, hMark2bar_in_Vs1.2⟩
      (Quot.mk _ ⟨U_s1, h1SymbolCone V_s1, hL_s1, hMark2bar_in_Vs1,
        ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩⟩) =
      star (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in
        (Quot.mk _ (hMark2.symm ▸ repV0))) := by
    let r1s : H1RootGermRepV1 Obar 0 (Cbar.index R1.s) (h1RootOpMarkV1 I2bar z2bar) :=
      ⟨U_s1, h1SymbolCone V_s1, R1.source_index.symm ▸ hL_s1, hMark2bar_in_Vs1,
        ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩⟩
    have hR1s_cast : R1.source_index ▸ r1s = ⟨U_s1, h1SymbolCone V_s1, hL_s1, hMark2bar_in_Vs1,
        ⟨opModSecConj v0, hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an⟩⟩ := by
      have : ∀ (j0 : ι) (hj : Cbar.index R1.s = j0) (hL : OpModDomLiftsInto Obar 0 j0 U_s1 (h1SymbolCone V_s1))
          (hat : h1RootOpMarkV1 I2bar z2bar ∈ h1SymbolCone V_s1) (s : H1SymbolSection (h1SymbolCone V_s1)),
          (hj ▸ (⟨U_s1, h1SymbolCone V_s1, hj.symm ▸ hL, hat, s⟩ : H1RootGermRepV1 Obar 0 (Cbar.index R1.s) _)) = ⟨U_s1, h1SymbolCone V_s1, hL, hat, s⟩ := by
        rintro _ rfl _ _ _; rfl
      exact this R1.P.i R1.source_index hL_s1 _ _
    rw [← hR1s_cast]
    refine (hSingleCbarIdx R1.source_index R1.source_base I2bar z2bar _ r1s).trans ?_
    refine (hReadConj R1.s I2 z2 _ r1s (fun _ h => ⟨(hVs1_sub h.1).2, h.2⟩)).trans ?_
    congr 1; unfold h1GermSlitReadV1; congr 1
    let r1c : H1RootGermRepV1 O 0 (C0.index R1.s) (h1RootOpMarkV1 I2 z2) :=
      ⟨f1ConjPhaseSet U_s1, opConjModDom (h1SymbolCone V_s1), by simpa [h4el_sigma_zero, (hC_idx R1.s).1] using h4el_conj_lift r1s.lift,
        by show h4elConjModPt (h1RootOpMarkV1 I2 z2) ∈ h1SymbolCone V_s1; rw [← h4el_h1RootOpMark_conj]; exact r1s.at_point,
        ⟨opModSecConj (opModSecConj v0), hTr.1.2.2.1 0 _ _ (hWs1_eq.symm ▸ hTr.1.2.2.1 0 _ _ hv0_an)⟩⟩
    have h2 := h4el_atlas_same_index_read hO C0 (hR1s_idx.trans hR2t_idx.symm) (by simp [(hC_idx R1.s).2.2.1]) (by simp [(hC_idx R2.t).2.2.1])
      (by rw [hMark2]; refine ⟨?_, ht0⟩
          have h := (hVs1_sub (show h4elConjQ ![q0.1, q0.2] ∈ V_s1 by show h4elConjQ (h4elConjQ ![q0.1, q0.2]) ∈ V_loc; rw [h4el_conjQ_invol]; exact Metric.mem_ball_self hr_loc)).2
          rw [(hC_idx R1.s).2.2.2] at h; simpa [h4el_conjQ_invol] using h)
      hR2t_in r1c
    have hSameRep : (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := C0.index R2.t) (p := h1RootOpMarkV1 I2 z2)) ((hR1s_idx.trans hR2t_idx.symm) ▸ r1c) : H1RootGermV1 O 0 (C0.index R2.t) (h1RootOpMarkV1 I2 z2)) =
        Quot.mk _ (hMark2.symm ▸ repV0) := by
      have hW_eq : opConjModDom (h1SymbolCone V_s1) = W_loc := by rw [hWs1_eq, h4el_opConjModDom_invol]
      have hC1 := hCastFields (hR1s_idx.trans hR2t_idx.symm) r1c
      have hC2 := hCastPtFields hMark2.symm repV0
      refine Quot.sound ⟨f1ConjPhaseSet U_s1 ∩ U_t2, W_loc,
        ⟨(h4el_conjPhaseSet_open hL_s1.1).inter hL_t2_0'.1, fun _ h c hc => ⟨h4el_conjPhaseSet_conic hL_s1.2.1 _ h.1 c hc, hL_t2_0'.2.1 _ h.2 c hc⟩,
          fun _ h => hL_t2_0'.2.2.1 h.2, h4el_cone_open Metric.isOpen_ball, h4el_cone_conic, hL_t2_0'.2.2.2.2.2.1,
          fun pt hpt => ⟨(hL_t2_0'.2.2.2.2.2.2 pt hpt).1,
            by have h1' := (h4el_conj_lift (R1.source_index.symm ▸ hL_s1)).2.2.2.2.2.2 pt (hW_eq.symm ▸ hpt)
               simpa [h4el_sigma_zero, (hC_idx R1.s).1, hR1s_idx, hR2t_idx] using h1'.2,
            (hL_t2_0'.2.2.2.2.2.2 pt hpt).2⟩⟩,
        by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        fun _ h => hC1.1.symm ▸ h.1, fun _ h => hC2.1.symm ▸ h.2, by rw [hC1.2.1]; exact hW_eq.symm.subset, by rw [hC2.2.1],
        ⟨v0, hv0_an⟩, ⟨v0, hv0_an⟩, by rw [hC1.2.2]; simp [r1c, h4el_opModSecConj_invol]; exact h4el_modEq_refl _,
        by rw [hC2.2.2]; exact h4el_modEq_refl _, rfl⟩
    change h1GermAngularReadV1 (C0.line R1.s) 0 _ _ _ (Quot.mk _ r1c) = h1GermAngularReadV1 (C0.line R2.t) 0 _ _ _ (Quot.mk _ (hMark2.symm ▸ repV0))
    rw [h2, hSameRep]
  let rT1_raw : H1RootGermRepV1 O (J_rev.base 0) R1.P.j (h1RootOpMarkV1 I1 z1) :=
    ⟨U_t1, h1SymbolCone V_t1, hL_t1, hMark1_in_Vt1, ⟨FMod R1.P.i R1.P.j (opModSecConj v0), hf1⟩⟩
  have hRead2_s : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R2.source_base R2.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) I1bar z1bar
      ⟨(hVs2_sub hMark1bar_in_Ws2.1).2, hMark1bar_in_Ws2.2⟩
      (Quot.mk _ ⟨U_s2, W_s2, hL_s2, hMark1bar_in_Ws2, ⟨opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩⟩) =
      star (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R1.target_base R1.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) I1 z1
        (by rw [hMark1]; exact ⟨R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩)
        (Quot.mk _ rT1_raw)) := by
    let r2s : H1RootGermRepV1 Obar 0 (Cbar.index R2.s) (h1RootOpMarkV1 I1bar z1bar) :=
      ⟨U_s2, W_s2, R2.source_index.symm ▸ hL_s2, hMark1bar_in_Ws2, ⟨opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩⟩
    have hR2s_cast : R2.source_index ▸ r2s = ⟨U_s2, W_s2, hL_s2, hMark1bar_in_Ws2,
        ⟨opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0)), hf1_conj⟩⟩ := by
      have : ∀ (j0 : ι) (hj : Cbar.index R2.s = j0) (hL : OpModDomLiftsInto Obar 0 j0 U_s2 W_s2)
          (hat : h1RootOpMarkV1 I1bar z1bar ∈ W_s2) (s : H1SymbolSection W_s2),
          (hj ▸ (⟨U_s2, W_s2, hj.symm ▸ hL, hat, s⟩ : H1RootGermRepV1 Obar 0 (Cbar.index R2.s) _)) = ⟨U_s2, W_s2, hL, hat, s⟩ := by
        rintro _ rfl _ _ _; rfl
      exact this R2.P.i R2.source_index hL_s2 _ _
    have hR1t_in0 : h1RootOpMarkV1 I1 z1 ∈ h1SymbolCone (C0.V R1.t) := by
      rw [hMark1]; exact ⟨(hCC_eq.1 R1.t).2 ▸ R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩
    obtain ⟨rT1_0, hrT1_U, hrT1_W, hrT1_rep, hrT1_read⟩ :=
      hCastC_read (J_rev.base 0) hBase0.symm R1.t R1.target_base (by simp [(hC_idx R1.t).2.2.1]) R1.P.j R1.target_index I1 z1
        (by rw [hMark1]; exact ⟨R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩)
        hR1t_in0 rT1_raw
    rw [← hR2s_cast]
    refine (hSingleCbarIdx R2.source_index R2.source_base I1bar z1bar _ r2s).trans ?_
    refine (hReadConj R2.s I1 z1 _ r2s (fun _ h => ⟨(hVs2_sub h.1).2, h.2⟩)).trans ?_
    rw [hrT1_read]
    congr 1; unfold h1GermSlitReadV1; congr 1
    let r2c : H1RootGermRepV1 O 0 (C0.index R2.s) (h1RootOpMarkV1 I1 z1) :=
      ⟨f1ConjPhaseSet U_s2, opConjModDom W_s2, by simpa [h4el_sigma_zero, (hC_idx R2.s).1] using h4el_conj_lift r2s.lift,
        by show h4elConjModPt (h1RootOpMarkV1 I1 z1) ∈ W_s2; rw [← h4el_h1RootOpMark_conj]; exact r2s.at_point,
        ⟨opModSecConj (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))), hTr.1.2.2.1 0 _ _ hf1_conj⟩⟩
    have h2 := h4el_atlas_same_index_read hO C0 (hR2s_idx.trans hR1t_idx.symm) (by simp [(hC_idx R2.s).2.2.1]) (by simp [(hC_idx R1.t).2.2.1])
      (by have h := (hVs2_sub hMark1bar_in_Ws2.1).2; rw [(hC_idx R2.s).2.2.2] at h
          show (h1ProjectiveAngleV1 (h1RootOpMarkV1 I1 z1) ∈ C0.V R2.s) ∧ (h1RootOpMarkV1 I1 z1).2 ≠ 0
          refine ⟨?_, hMark1_in_Vt1.2⟩
          have hA : h4elConjQ (h1ProjectiveAngleV1 (h1RootOpMarkV1 I1 z1)) = h1ProjectiveAngleV1 (h1RootOpMarkV1 I1bar z1bar) := by
            rw [hMark1, hMark1bar]; funext a; fin_cases a <;> simp [h4elConjQ, h1ProjectiveAngleV1, q_mid, q_s2, conjAngular]
          change h4elConjQ (h1ProjectiveAngleV1 (h1RootOpMarkV1 I1bar z1bar)) ∈ C0.V R2.s at h
          rwa [← hA, h4el_conjQ_invol] at h)
      hR1t_in0 r2c
    have hSameRep : (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := C0.index R1.t) (p := h1RootOpMarkV1 I1 z1)) ((hR2s_idx.trans hR1t_idx.symm) ▸ r2c) : H1RootGermV1 O 0 (C0.index R1.t) (h1RootOpMarkV1 I1 z1)) =
        Quot.mk _ rT1_0 := by
      have hC1 := hCastFields (hR2s_idx.trans hR1t_idx.symm) r2c
      have hL_t1_0' : OpModDomLiftsInto O 0 (C0.index R1.t) U_t1 (h1SymbolCone V_t1) := by
        rw [hR1t_idx]; simpa [hBase0, hR1j] using hL_t1
      refine Quot.sound ⟨f1ConjPhaseSet U_s2 ∩ U_t1, h1SymbolCone V_t1,
        ⟨(h4el_conjPhaseSet_open hL_s2.1).inter hL_t1_0'.1, fun _ h c hc => ⟨h4el_conjPhaseSet_conic hL_s2.2.1 _ h.1 c hc, hL_t1_0'.2.1 _ h.2 c hc⟩,
          fun _ h => hL_t1_0'.2.2.1 h.2, h4el_cone_open (hVs2_o.preimage h4el_cont_conjQ), h4el_cone_conic, hL_t1_0'.2.2.2.2.2.1,
          fun pt hpt => ⟨(hL_t1_0'.2.2.2.2.2.2 pt hpt).1,
            by have hpt_W : pt ∈ W_t1 := hWt1_eq ▸ hpt
               have h1' := (h4el_conj_lift (R2.source_index.symm ▸ hL_s2)).2.2.2.2.2.2 pt hpt_W
               simpa [h4el_sigma_zero, (hC_idx R2.s).1, hR2s_idx, hR1t_idx] using h1'.2,
            (hL_t1_0'.2.2.2.2.2.2 pt hpt).2⟩⟩,
        hMark1_in_Vt1,
        fun _ h => hC1.1.symm ▸ h.1, fun _ h => hrT1_U.symm ▸ h.2, by rw [hC1.2.1]; exact hWt1_eq.subset, by rw [hrT1_W],
        ⟨FMod R1.P.i R1.P.j (opModSecConj v0), hf1⟩, ⟨FMod R1.P.i R1.P.j (opModSecConj v0), hf1⟩,
        by rw [hC1.2.2]; simp [r2c, h4el_opModSecConj_invol]; exact h4el_modEq_refl _,
        by rw [hrT1_rep]; exact h4el_modEq_refl _, rfl⟩
    change h1GermAngularReadV1 (C0.line R2.s) 0 _ _ _ (Quot.mk _ r2c) = h1GermAngularReadV1 (C0.line R1.t) 0 _ _ _ _
    rw [h2, hSameRep]
  let t1 : ℂ := h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R1.target_base R1.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) I1 z1
    (by rw [hMark1]; exact ⟨R1.in_target hq_mid_in_R1, star_ne_zero.mpr ht0⟩) (Quot.mk _ rT1_raw)
  let t2 : ℂ := h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in
    (Quot.mk _ (hMark2.symm ▸ repSq))
  let s0 : ℂ := h1GermSlitReadV1 (h4SingleRootSliceLineV1 C0 (by simp [(hC_idx R2.t).2.2.1]) rfl) 0 (Set.mem_singleton _) (C0.flat 0) I2 z2 hR2t_in
    (Quot.mk _ (hMark2.symm ▸ repV0))
  have hT2_eq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R2.target_base R2.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) I2 z2
      (by rw [hMark2]; exact ⟨R2.in_target hq0_in_R2, ht0⟩)
      (Quot.mk _ ⟨U_t2, W_loc, hL_t2, by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        ⟨FMod R2.P.i R2.P.j (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))), hf2⟩⟩) = t2 := by
    let rT2_raw : H1RootGermRepV1 O (J_rev.base 0) R2.P.j (h1RootOpMarkV1 I2 z2) :=
      ⟨U_t2, W_loc, hL_t2, by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        ⟨FMod R2.P.i R2.P.j (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))), hf2⟩⟩
    obtain ⟨rT2_0, hrT2_U, hrT2_W, hrT2_rep, hrT2_read⟩ :=
      hCastC_read (J_rev.base 0) hBase0.symm R2.t R2.target_base (by simp [(hC_idx R2.t).2.2.1]) R2.P.j R2.target_index I2 z2
        (by rw [hMark2]; exact ⟨R2.in_target hq0_in_R2, ht0⟩) hR2t_in rT2_raw
    rw [hrT2_read]; congr 1
    have hC2 := hCastPtFields hMark2.symm repSq
    exact Quot.sound ⟨U_t2, W_loc, hL_t2_0', by rw [hMark2]; exact ⟨Metric.mem_ball_self hr_loc, ht0⟩,
      by rw [hrT2_U], by rw [hC2.1], by rw [hrT2_W], by rw [hC2.2.1],
      ⟨FMod R2.P.i R2.P.j (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))), hf2⟩,
      ⟨FMod R2.P.i R2.P.j (opModSecConj (FMod R1.P.i R1.P.j (opModSecConj v0))), hf2⟩,
      by rw [hrT2_rep]; exact h4el_modEq_refl _, by rw [hC2.2.2]; exact h4el_modEq_refl _, rfl⟩
  have hNuC : ∀ I z, h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) I z = h1ProjectiveFlatReadV1 (C0.flat 0) I z := fun I z => by
    unfold h1ProjectiveFlatReadV1; dsimp only [C]; rw [hCC_eq.2, hCC_eq.2]
  have hEq1' : t1 * star (h1ProjectiveFlatReadV1 (C0.flat 0) I2 z2) =
      ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R1.contactFactor ![q_mid.1, q_mid.2]) * star s0 * h1ProjectiveFlatReadV1 (C0.flat 0) I1 z1 :=
    (congrArg (t1 * ·) (hNuConj I2 z2).symm).trans <|
      hEqR1.trans <|
        congrArg₂ (· * ·) (congrArg (((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R1.contactFactor ![q_mid.1, q_mid.2]) * ·) hRead1_s) (hNuC I1 z1)
  have hEq2' : t2 * star (h1ProjectiveFlatReadV1 (C0.flat 0) I1 z1) =
      ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R2.contactFactor ![q0.1, q0.2]) * star t1 * h1ProjectiveFlatReadV1 (C0.flat 0) I2 z2 :=
    (congrArg₂ (· * ·) hT2_eq.symm (hNuConj I1 z1).symm).trans <|
      hEqR2.trans <|
        congrArg₂ (· * ·) (congrArg (((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R2.contactFactor ![q0.1, q0.2]) * ·) hRead2_s) (hNuC I2 z2)
  have ht2_eq : t2 = s0 := h4el_real_mod_square_cancel hEq1' hEq2' hFactor1 hReadV0_ne hNu1_ne hNu2_ne
  have hQeq' := hCastGerm (C0.index R2.t) hR2t_idx (h1RootOpMarkV1 I2 z2) hMark2 repSq repV0 (hSlitInj _ _ ht2_eq)
  have hZa_princ : f1Principal 0 (f1ZAdjoint 0 (ZOp i)) (h1SymbolSkyLift O 0 i (q0, t0)) = 1 := by
    have hLift := (hL_loc.2.2.2.2.2.2 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩).2
    have hProd := (hZSpec i).1.2.2.1 0 (h1SymbolSkyLift O 0 i (q0, t0)) (hUloc_sub hLift).2
    have hZ1 : f1Principal 0 (ZOp i) (h1SymbolSkyLift O 0 i (q0, t0)) = 1 :=
      (hZSpec i).1.2.1.2 (h1SymbolSkyLift O 0 i (q0, t0)) (hUloc_sub hLift).2
    have hP0 : f1ZProd 0 0 (f1ZAdjoint 0 (ZOp i)) (ZOp i) 0 (h1SymbolSkyLift O 0 i (q0, t0)).1 (h1SymbolSkyLift O 0 i (q0, t0)).2 =
        f1Principal 0 (f1ZAdjoint 0 (ZOp i)) (h1SymbolSkyLift O 0 i (q0, t0)) * f1Principal 0 (ZOp i) (h1SymbolSkyLift O 0 i (q0, t0)) := by
      unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1MultiSum f1MultiFact f1IterP f1IterY f1Piece f1Principal
      simp only [zero_add, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, Nat.cast_zero]
      change ((1 : ℕ) : ℂ)⁻¹ * _ * _ = _
      rw [Nat.cast_one, inv_one, one_mul]; rfl
    rw [hP0, hZ1, mul_one] at hProd; simpa [f1ZOne, f1OfDrop, f1DropOne] using hProd
  have hActFix : (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := i) (p := (q0, t0)))
      ⟨U_loc, W_loc, hL_loc, ⟨Metric.mem_ball_self hr_loc, ht0⟩,
        ⟨O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj v0)))),
          by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 0 _ _ hL_loc hZa_loc hStepAn0⟩⟩ : H1RootGermV1 O 0 i (q0, t0)) =
      Quot.mk _ (hR2t_idx ▸ repSq) := by
    have hCSq := hCastFields hR2t_idx repSq
    refine Quot.sound ⟨U_loc ∩ U_t2, W_loc,
      ⟨hUloc_o.inter hL_t2_0'.1, fun _ h c hc => ⟨hUloc_c _ h.1 c hc, hL_t2_0'.2.1 _ h.2 c hc⟩, fun _ h => hUsSub (hUloc_sub h.1).1,
        h4el_cone_open Metric.isOpen_ball, h4el_cone_conic, hL_loc.2.2.2.2.2.1,
        fun pt hpt => ⟨(hL_loc.2.2.2.2.2.2 pt hpt).1, (hL_loc.2.2.2.2.2.2 pt hpt).2, by simpa [hR2t_idx] using (hL_t2_0'.2.2.2.2.2.2 pt hpt).2⟩⟩,
      ⟨Metric.mem_ball_self hr_loc, ht0⟩, fun _ h => h.1, fun _ h => hCSq.1.symm ▸ h.2, Set.Subset.rfl, by rw [hCSq.2.1],
      ⟨O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj v0)))),
        by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 0 _ _ hL_loc hZa_loc hStepAn0⟩,
      ⟨FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj v0))), hStepAn0⟩,
      h4el_modEq_refl _, by rw [hCSq.2.2]; simpa [repSq, jMod, hR1i, hR1j, hR2i, hR2j] using h4el_modEq_refl _,
      Quot.sound (H1SymbolFiberRel.balance (f1ZAdjoint 0 (ZOp i))
        (h4el_f1Z_mono hB2a 0 U_loc (U_loc ∩ U_t2) _ (hUloc_o.inter hL_t2_0'.1) (fun _ h c hc => ⟨hUloc_c _ h.1 c hc, hL_t2_0'.2.1 _ h.2 c hc⟩) (fun _ h => h.1) hZa_loc)
        ⟨FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj v0))), hStepAn0⟩
        ⟨fun _ _ _ => 0, h4el_opModZero_an (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic⟩
        (fun _ _ _ => by simp [opModAdd]) (fun _ _ _ => by simp [opModAdd, opModSmul, hZa_princ]))⟩
  have hF := congrArg fIso (hActFix.trans hQeq')
  rw [hfIso, hfIso, (hCastFields hR2t_idx repV0).2.2] at hF
  have hIsoV0 : opModPrincipal 0 (iso v0) q0 t0 = opModPrincipal 0 opModGen0 q0 t0 :=
    (hI_loc.2.2.2.2.1 0 opModGen0 hGen_an).2 0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩
  simpa [v0, jMod, repV0, hIsoV0] using hF

/-- All-degree module real square `jMod (c i) (conj (jMod i (conj v))) = O.modAct 0 i (ZOp i) v`
on every open conic `W_sq ⊆ opRealDmodSqV2`, via `hInvSt`, `hSlitProp.1`, `h4el_germ_iso_read`, and `hB2a.2.1`. -/
private lemma h4el_real_mod_square
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hInvSt : T_h_4c2b_invert_chosen_straight_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym} {TOp_full : ι → ι → ι → ι → F1ZSym}
    {ZOp : ι → F1ZSym} {FMod : ι → ι → OpModSec → OpModSec}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hSwap : ∀ i, chartSwap (chartSwap i) = i)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff) 1 k)
    (hLocO : h4HasLocalSkyModuleDataV1 O 0)
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (hC0_std : h4RootSliceStandardAtV1 C0)
    (hC_conj_flat : ∀ I z, Cbar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hC_conj_read : ∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (Cbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
      v.W ⊆ h1SymbolCone (Cbar.V a) →
      h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
        star ((C0.line a).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 p)) 1 *
          opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))
    (hC_idx : ∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧ Cbar.V a = h4elConjQ ⁻¹' C0.V a)
    (hComp : IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O 1 (fun _ => 1) id id
      ⟨conjCalibratedAffineHom J_aff, 1, k, TOp_full, FMod⟩ Cbar (h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0))
    (hProdWin : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar
        (h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hZSpec : ∀ i,
      let Dsq := opRealDsqV2 O J_aff chartSwap i
      g5IsNormalizedUnitary Dsq (ZOp i) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj P)))) (g5Ad (ZOp i) m P)) :
    ∀ (i : ι) (W_sq : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
      W_sq ⊆ opRealDmodSqV2 O J_aff chartSwap i →
      ∀ d v, opModIsAnalytic d W_sq v →
        opModEqOn W_sq (FMod (chartSwap i) i (opModSecConj (FMod i (chartSwap i) (opModSecConj v)))) (O.modAct 0 i (ZOp i) v) := by
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hBase0' : (conjCalibratedAffineHom J_aff).base 0 = 0 := hJ.2.1.2.1
  let C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => J_rev.base 0)
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i) := h4el_castAtlasBase hBase0.symm C0
  let jMod : ι → OpModSec → OpModSec := fun i => FMod i (chartSwap i)
  have hMod0O := h4el_modAt0 hO; have hDsq := fun a => h4el_real_dsq_props hO hObar hJ hSwap hQuant a
  have hSlitAll := (hSlitProp hObar hO (hBase0.symm ▸ hLocO) hComp).1
  intro i W_sq hWsq hWsqSub d v hv k0 ⟨q0, t0⟩ hpt0
  have hpt0_dom : (q0, t0) ∈ O.modDom 0 i := hBase0 ▸ (hWsqSub hpt0).1.1.1
  have ht0 : t0 ≠ 0 := (hWsq.2 _ hpt0).1
  obtain ⟨V, rZ, rTh, φ_st, st, iso, isoInv, hStCh⟩ := hMod0O.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (q0, t0) hpt0_dom
  obtain ⟨V', rZ', rTh', U_s, φInv_st, stInv, _, _, _, hV'o, _, hq0V', hrZ', hrTh', hV'dom,
    hUso, hUsc, hUsSub, _, hφAn, hφInvAn, hφMap, _, hφLI, _, hφHom, hφInvHom, _, hφLam, hStSh, hStInvSh, _, hStRI, hIso'⟩ :=
    hInvSt (fun a => (hO.2.2.2.2.1 a).1) hMod0O i q0 V rZ rTh φ_st st iso isoInv hStCh
  have hpt0_tgt : (q0, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 (chartSwap i) i := by
    obtain ⟨⟨_, hM_in, hM_dt⟩, q_s0, ⟨hS_dom, hS_in, hS_v, hS_f, hS_dt⟩, hS_map⟩ := (hWsqSub hpt0).1
    have hD : (q0, (1 : ℂ)) ∈ O.modDom 0 i := by simpa [inv_mul_cancel₀ ht0] using ((hMod0O.1 i).2 (q0, t0) hpt0_dom).2 t0⁻¹ (inv_ne_zero ht0)
    have hD0 := h4el_dtgt_conic hObar hO J_rev (chartSwap i) i _ hM_dt t0⁻¹ (inv_ne_zero ht0)
    rw [h4el_contactToPhase_smul, inv_mul_cancel₀ ht0] at hD0
    have hS_dom1 : (q_s0, (1 : ℂ)) ∈ Obar.modDom 0 (chartSwap i) := by
      simpa [inv_mul_cancel₀ ht0] using (((h4el_modAt0 hObar).1 (chartSwap i)).2 (q_s0, t0) hS_dom).2 t0⁻¹ (inv_ne_zero ht0)
    have hS_dt1 := h4el_dtgt_conic hObar hO J_rev (chartSwap i) i _ hS_dt t0⁻¹ (inv_ne_zero ht0)
    rw [h4el_contactToPhase_smul, mul_left_comm, inv_mul_cancel₀ ht0] at hS_dt1
    exact ⟨⟨hBase0.symm ▸ hD, hM_in, hD0⟩, q_s0, ⟨hS_dom1, hS_in, hS_v, hS_f, hS_dt1⟩, hS_map⟩
  obtain ⟨R2, hR2i, hR2j, hR2c⟩ := hProdWin (chartSwap i) i q0 hpt0_tgt
  have hR2spec := R2.P.spec
  have hq0_in_R2 : (![q0.1, q0.2] : H3ModQ) ∈ R2.window := by simp [H4RootedPhysicalSliceWindowV1.window, hR2c, R2.positive_radius]
  set q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
  set q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
  have hq0_Dsq : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1 ∈ opRealDsqV2 O J_aff chartSwap i := by
    have hDc := (hDsq i).2.1 _ (hWsqSub hpt0).2.2.2 t0⁻¹ (inv_ne_zero ht0)
    rwa [h4el_contactToPhase_smul, inv_mul_cancel₀ ht0] at hDc
  have hMapR2 := (hR2spec.2.2.2.2.2.2.2.1 _ (R2.in_parent hq0_in_R2)).2.2; rw [hR2i, hR2j] at hMapR2
  have hQ_mid : Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1) =
      conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) := by
    simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, q_mid, conjAngular]
  have hqs2_src : ((q_s2 0, q_s2 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Obar O J_rev 0 (chartSwap i) i := by
    have hqs2_eq : (![q_s2 0, q_s2 1] : H3ModQ) = q_s2 := by funext a; fin_cases a <;> rfl
    have h : ((q_s2 0, q_s2 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Obar O J_rev 0 R2.P.i R2.P.j :=
      hR2spec.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, hqs2_eq] using (hR2spec.2.2.2.2.2.2.2.1 _ (R2.in_parent hq0_in_R2)).1, one_ne_zero⟩
    rwa [hR2i, hR2j] at h
  have hC_mid : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i
      (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1))) =
      atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i) := by
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJ.2.1.2.2.2.2.2.2.2.1 _ _ hMapR2
    have hSame := hJ.2.1.2.2.2.2.2.2.1.1 (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) p0
      (by simpa [h4el_phaseToContact_contactToPhase _ one_ne_zero] using (interior_subset hq0_Dsq).1.2.1) hp0V
      (h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 ⟨(hWsqSub hpt0).2.1, rfl⟩) (hBase0 ▸ hp0S))
    have hEqY : atlasCoord Obar.phiY (J_rev.fInv (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i)) (chartSwap i) =
        atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (q_s2 0, q_s2 1)) (chartSwap i) :=
      (h4el_atlasCoord_eq_of_same (h4el_calObj hObar).1.1 (h4el_atlasSame_trans (h4el_calObj hObar).1.1 hSame hp0I) hqs2_src.1.2.1).2
    have hp_ne : (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1)).2 0 ≠ 0 :=
      (hObar.2.2.2.2.1 (chartSwap i)).1 (interior_subset hq0_Dsq).1.2.2.2
    rw [h4el_phaseToContact_conj]
    have hPC : f1PhaseToContact (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1)) =
        atlasCoord Obar.phiY (J_rev.fInv (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i)) (chartSwap i) := by
      change f1PhaseToContact (f1ContactToPhase _ _) = _
      rw [h4el_phaseToContact_contactToPhase _ one_ne_zero]
      have hp_ne' := hp_ne
      rw [opCompPhaseMap, h4el_phaseToContact_contactToPhase _ one_ne_zero] at hp_ne'
      exact h4el_phaseToContact_contactToPhase _ (by simpa [f1ContactToPhase] using hp_ne')
    rw [hPC, hEqY, hQ_mid]; simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
  have hq_mid_tgt : (q_mid, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 i (chartSwap i) := by
    have hD_mid : (q_mid, (1 : ℂ)) ∈ O.modDom 0 (chartSwap i) := by simpa [Obar, conjOpTuple, h4el_sigma_zero, opConjModDom, q_mid, conjAngular] using hqs2_src.1.1
    set p_im := g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1))
    have hp_im : p_im.2 0 ≠ 0 := (hO.2.2.2.2.1 (chartSwap i)).1 (interior_subset hq0_Dsq).2.1.1
    have h_mid_Dtgt : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i)) 1 ∈ opCompDtgt Obar O J_rev i (chartSwap i) := by
      have hEq : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i)) 1 = (p_im.1, (p_im.2 0)⁻¹ • p_im.2) := by
        have h1 : (p_im.1, (p_im.2 0)⁻¹ • p_im.2) = ((f1ContactToPhase (f1PhaseToContact p_im) (p_im.2 0)).1, (p_im.2 0)⁻¹ • (f1ContactToPhase (f1PhaseToContact p_im) (p_im.2 0)).2) := by
          rw [h4el_contactToPhase_phaseToContact hp_im]
        rw [← hC_mid, h1, h4el_contactToPhase_smul, inv_mul_cancel₀ hp_im]
      rw [hEq]; exact h4el_dtgt_conic hObar hO J_rev i (chartSwap i) p_im (interior_subset hq0_Dsq).2.1 _ (inv_ne_zero hp_im)
    obtain ⟨⟨hS1_dom, hS1_in, hS1_v, hS1_f, hS1_dt⟩, _⟩ := (hWsqSub hpt0).2.2.1
    have hst0 : star t0 ≠ 0 := star_ne_zero.mpr ht0
    have hS1_dom1 : (conjAngular q0, (1 : ℂ)) ∈ Obar.modDom 0 i := by
      have h := (((h4el_modAt0 hObar).1 i).2 (conjAngular q0, star t0) hS1_dom).2 (star t0)⁻¹ (inv_ne_zero hst0)
      rwa [inv_mul_cancel₀ hst0] at h
    have hS1_dt1 := h4el_dtgt_conic hObar hO J_rev i (chartSwap i) _ hS1_dt (star t0)⁻¹ (inv_ne_zero hst0)
    rw [h4el_contactToPhase_smul, mul_left_comm, inv_mul_cancel₀ hst0] at hS1_dt1
    have hIn_mid : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i) :=
      ((hMod0O.2.1 (chartSwap i) q_mid 1).mp hD_mid).2
    have hVtgt_mid : atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i) ∈ J_rev.Vtgt (chartSwap i) := by
      simpa [h4el_phaseToContact_contactToPhase _ one_ne_zero] using h_mid_Dtgt.2.1
    have hInv_in : AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i))) i := by
      simpa [h4el_phaseToContact_contactToPhase _ one_ne_zero] using h_mid_Dtgt.2.2.1
    have hInv2 : opCompPhaseMap Obar J_rev i (chartSwap i) p_im =
        g5ConjPhasePt (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q0) i) 1) :=
      (interior_subset hq0_Dsq).2.2
    have hph_ne2 : (opCompPhaseMap Obar J_rev i (chartSwap i) p_im).2 0 ≠ 0 := by
      rw [hInv2]; simp [g5ConjPhasePt, conjVec, f1ContactToPhase]
    have hInv_coord : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i))) i =
        atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i := by
      have hL : f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) p_im) =
          atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i))) i := by
        change f1PhaseToContact (f1ContactToPhase _ _) = _
        rw [hC_mid]
        exact h4el_phaseToContact_contactToPhase _ (by simpa [opCompPhaseMap, f1ContactToPhase, hC_mid] using hph_ne2)
      rw [← hL, hInv2, h4el_phaseToContact_conj, h4el_phaseToContact_contactToPhase _ one_ne_zero]
      simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, conjAngular, h4el_conjVec_invol]
    have hSame_inv : AtlasSame Obar.OY Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i)))
        (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) :=
      h4el_atlasSame_trans (h4el_calObj hObar).1.1 (h4el_atlasSame_chart (phiA := Obar.phiY) hInv_in)
        (h4el_atlasSame_symm (h4el_calObj hObar).1.1 (by
          have h1 : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0))
              (i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular q0)) i) := ⟨hS1_in, rfl⟩
          rw [← hInv_coord] at h1; exact h1))
    have hMaps_mid := hJ.2.1.2.2.2.2.2.2.2.2.1 _ _
      ⟨(chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q_mid) (chartSwap i)),
        h4el_atlasSame_chart (phiA := O.phiY) hIn_mid, hVtgt_mid, hSame_inv⟩
    exact ⟨⟨hBase0.symm ▸ hD_mid, hBase0.symm ▸ hIn_mid, by rw [hBase0]; exact h_mid_Dtgt⟩,
      conjAngular q0, ⟨hS1_dom1, hS1_in, hS1_v, hS1_f, hS1_dt1⟩, by rw [hBase0]; exact hMaps_mid⟩
  obtain ⟨R1, hR1i, hR1j, hR1c⟩ := hProdWin i (chartSwap i) q_mid hq_mid_tgt
  have hR1spec := R1.P.spec
  -- Helper: for any `u ∈ V_loc`, `R1` maps `h4elConjQ (R2.P.angle u)` back to `h4elConjQ u`!
  have hR1_angle_back : ∀ u : H3ModQ, ((u 0, u 1), (1 : ℂ)) ∈ W_sq → u ∈ R2.window →
      h4elConjQ (R2.P.angle u) ∈ R1.window → R1.P.angle (h4elConjQ (R2.P.angle u)) = h4elConjQ u := by
    intro u huW huR2 huR1
    set qu : ℂ × ℂ := (u 0, u 1); set qm : ℂ × ℂ := conjAngular (R2.P.angle u 0, R2.P.angle u 1)
    have hMap2 := (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent huR2)).2.2; rw [hR2i, hR2j] at hMap2
    have hMap1 := (hR1spec.2.2.2.2.2.2.2.1 (h4elConjQ (R2.P.angle u)) (R1.in_parent huR1)).2.2; rw [hR1i, hR1j] at hMap1
    have huDsq : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1 ∈ opRealDsqV2 O J_aff chartSwap i := (hWsqSub huW).2.2.2
    have huIn : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i := (hWsqSub huW).2.1
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJ.2.1.2.2.2.2.2.2.2.1 _ _ hMap2
    have hSameY := h4el_atlasSame_trans (h4el_calObj hObar).1.1
      (hJ.2.1.2.2.2.2.2.2.1.1 (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) p0
        (by simpa [h4el_phaseToContact_contactToPhase _ one_ne_zero] using (interior_subset huDsq).1.2.1) hp0V
        (h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 ⟨huIn, rfl⟩) (hBase0 ▸ hp0S))) hp0I
    have hQm : Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (conjAngular qm) =
        conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) := by simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAngular]
    have hqm_vec : (![h4elConjQ (R2.P.angle u) 0, h4elConjQ (R2.P.angle u) 1] : H3ModQ) = h4elConjQ (R2.P.angle u) := by
      funext a; fin_cases a <;> rfl
    have hT1 : ((h4elConjQ (R2.P.angle u) 0, h4elConjQ (R2.P.angle u) 1), (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 i (chartSwap i) := by
      have h : ((h4elConjQ (R2.P.angle u) 0, h4elConjQ (R2.P.angle u) 1), (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 R1.P.i R1.P.j :=
        hR1spec.2.2.2.2.1 ⟨by rw [hqm_vec]; exact R1.in_parent huR1, one_ne_zero⟩
      rwa [hR1i, hR1j] at h
    have hIn_ci : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i) := by
      simpa [hBase0, qm, h4elConjQ, conjAngular] using hT1.1.2.1
    have hEq_y1 : atlasCoord Obar.phiY (J_rev.fInv (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i)) (chartSwap i) =
        conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i)) := by
      have hInB : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (conjAngular qm)) (chartSwap i) := by
        rw [hQm]; simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hIn_ci
      have h : atlasCoord Obar.phiY (J_rev.fInv (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i)) (chartSwap i) =
          atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (conjAngular qm)) (chartSwap i) :=
        (h4el_atlasCoord_eq_of_same (h4el_calObj hObar).1.1 (by simpa [qm, conjAngular] using hSameY) hInB).2
      rw [h, hQm]; simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
    have hph_ne1 : (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1)).2 0 ≠ 0 :=
      (hObar.2.2.2.2.1 (chartSwap i)).1 (interior_subset huDsq).1.2.2.2
    have hPC1 : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1))) =
        atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i) := by
      rw [h4el_phaseToContact_conj]
      have hL : f1PhaseToContact (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1)) =
          atlasCoord Obar.phiY (J_rev.fInv (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i)) (chartSwap i) := by
        change f1PhaseToContact (f1ContactToPhase _ _) = _
        rw [h4el_phaseToContact_contactToPhase _ one_ne_zero]
        have h1' := hph_ne1
        rw [opCompPhaseMap, h4el_phaseToContact_contactToPhase _ one_ne_zero] at h1'
        exact h4el_phaseToContact_contactToPhase _ (by simpa [f1ContactToPhase] using h1')
      rw [hL, hEq_y1, h4el_conjVec_invol]
    have hInv_u : opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1))) =
        g5ConjPhasePt (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1) :=
      (interior_subset huDsq).2.2
    have hph_ne2 : (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1)))).2 0 ≠ 0 := by
      rw [hInv_u]; simp [g5ConjPhasePt, conjVec, f1ContactToPhase]
    have hEq_y2 : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i))) i =
        conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) := by
      have hL : f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap i) i (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) 1)))) =
          atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i))) i := by
        change f1PhaseToContact (f1ContactToPhase _ _) = _
        rw [hPC1]
        have h2' := hph_ne2
        rw [opCompPhaseMap, hPC1] at h2'
        exact h4el_phaseToContact_contactToPhase _ (by simpa [f1ContactToPhase] using h2')
      rw [← hL, hInv_u, h4el_phaseToContact_conj, h4el_phaseToContact_contactToPhase _ one_ne_zero]
    have hQu : Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular qu) = conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) := by
      simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAngular]
    have hIn_u_bar : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular qu)) i := by
      rw [hQu]; simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using huIn
    have hCoord_u : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular qu)) i =
        conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 qu) i) := by
      rw [hQu]; simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := hJ.2.1.2.2.2.2.2.2.2.1 _ _ hMap1
    have hSame1 := h4el_atlasSame_trans (h4el_calObj hObar).1.1
      (hJ.2.1.2.2.2.2.2.2.1.1 (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i)) p1
        (by simpa [hBase0, qm, h4elConjQ, conjAngular, h4el_phaseToContact_contactToPhase _ one_ne_zero] using hT1.1.2.2.2.1) hp1V
        (h4el_atlasSame_trans (h4el_calObj hO).1.1 (h4el_atlasSame_symm (h4el_calObj hO).1.1 ⟨hIn_ci, rfl⟩) (by simpa [hBase0', qm, h4elConjQ, conjAngular] using hp1S))) hp1I
    have hIn_t1 : AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i))) i := by
      simpa [hBase0, qm, h4elConjQ, conjAngular, h4el_phaseToContact_contactToPhase _ one_ne_zero] using hT1.1.2.2.2.2.1
    have hSame_u_bar : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular qu))
        (i, atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 qm) (chartSwap i))) i) := by
      simpa [hEq_y2, hCoord_u] using h4el_atlasSame_chart (phiA := Obar.phiY) hIn_u_bar
    have hSameSrc := h4el_atlasSame_trans (h4el_calObj hObar).1.1 (h4el_atlasSame_symm (h4el_calObj hObar).1.1 hSame1)
      (h4el_atlasSame_trans (h4el_calObj hObar).1.1 (h4el_atlasSame_chart (phiA := Obar.phiY) hIn_t1)
        (h4el_atlasSame_symm (h4el_calObj hObar).1.1 hSame_u_bar))
    have hEq2 := h4el_isSky_inj hObar hSameSrc
    funext a; fin_cases a
    · simpa [h4elConjQ, conjAngular, qu] using congrArg Prod.fst hEq2
    · simpa [h4elConjQ, conjAngular, qu] using congrArg Prod.snd hEq2
  -- Shrink `V_loc` around `![q0.1, q0.2]` inside `V' ∩ W_sq1 ∩ R2.window ∩ R2.P.angle ⁻¹' (h4elConjQ ⁻¹' R1.window)` & tube inside `U_s ∩ Dsq i`
  have hCtr : (![0, q0.1, q0.2], ![1, 0, 0]) ∈ h3Tube V' rZ' rTh' :=
    ⟨one_ne_zero, by simpa [h3BaseQ] using hq0V', by simp [hrZ'], by simp [hrTh'], by simp [hrTh']⟩
  have hPhi_Dsq : φ_st (![0, q0.1, q0.2], ![1, 0, 0]) ∈ U_s ∩ opRealDsqV2 O J_aff chartSwap i := by
    obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨hCtr, rfl, rfl, rfl, one_ne_zero⟩
    refine ⟨hφMap hCtr, ?_⟩; rw [hEq]
    simpa [h3BaseQ, h4el_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht0] using (hDsq i).2.1 _ (hWsqSub hpt0).2.2.2 (t' * t0⁻¹) (mul_ne_zero ht' (inv_ne_zero ht0))
  obtain ⟨δ_st, hδ_st, hBall_st⟩ := Metric.eventually_nhds_iff.mp ((hφAn _ hCtr).continuousAt.eventually ((hUso.inter (hDsq i).1).mem_nhds hPhi_Dsq))
  have hV_all_o : IsOpen (V' ∩ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_sq} ∩ {q ∈ R2.window | R2.P.angle q ∈ h4elConjQ ⁻¹' R1.window}) :=
    (hV'o.inter (hWsq.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const))).inter
      (isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ => by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq1,
          (hR2spec.2.2.2.2.2.1 q (R2.in_parent hq1)).continuousAt.eventually ((Metric.isOpen_ball.preimage h4el_cont_conjQ).mem_nhds hq2)] with z hz1 hz2
        exact ⟨hz1, hz2⟩)
  obtain ⟨r_v, hr_v, hBall_v⟩ := Metric.isOpen_iff.mp hV_all_o ![q0.1, q0.2]
    ⟨⟨hq0V', by simpa [inv_mul_cancel₀ ht0] using (hWsq.2 (q0, t0) hpt0).2 t0⁻¹ (inv_ne_zero ht0)⟩,
     ⟨hq0_in_R2, by
       have hqm_eq : h4elConjQ (R2.P.angle ![q0.1, q0.2]) = ![q_mid.1, q_mid.2] := by funext a; fin_cases a <;> rfl
       change h4elConjQ (R2.P.angle ![q0.1, q0.2]) ∈ R1.window
       rw [hqm_eq, H4RootedPhysicalSliceWindowV1.window, hR1c]
       exact Metric.mem_ball_self R1.positive_radius⟩⟩
  let r_loc := min r_v δ_st; let rZ_loc := min rZ' δ_st; let rTh_loc := min rTh' δ_st
  have hr_loc : 0 < r_loc := lt_min hr_v hδ_st; have hrZ_loc : 0 < rZ_loc := lt_min hrZ' hδ_st; have hrTh_loc : 0 < rTh_loc := lt_min hrTh' hδ_st
  let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
  let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
  have hVloc_sub : V_loc ⊆ V' ∧ V_loc ⊆ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_sq} ∧ V_loc ⊆ R2.window ∧ Set.MapsTo R2.P.angle V_loc (h4elConjQ ⁻¹' R1.window) :=
    ⟨fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).1.1,
     fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).1.2,
     fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).2.1,
     fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).2.2⟩
  have hWloc_sub : W_loc ⊆ W_sq := fun ⟨q, t⟩ ⟨hqV, ht⟩ => by simpa [mul_one] using (hWsq.2 _ (hVloc_sub.2.1 hqV)).2 t ht
  have hMap_loc : Set.MapsTo φ_st (h3Tube V_loc rZ_loc rTh_loc) (U_s ∩ opRealDsqV2 O J_aff chartSwap i) := fun q ⟨hp0, hqV, h0, h1, h2⟩ => by
    let qn : F1PhasePt := (q.1, (q.2 0)⁻¹ • q.2)
    have hqn_d : dist qn (![0, q0.1, q0.2], ![1, 0, 0]) < δ_st := by
      have hqV' : dist (![q.1 1, q.1 2] : H3ModQ) ![q0.1, q0.2] < δ_st := lt_of_lt_of_le hqV (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff]; constructor
      · rw [dist_pi_lt_iff hδ_st]; intro a; fin_cases a
        · simpa [qn] using lt_of_lt_of_le h0 (min_le_right _ _)
        · exact lt_of_le_of_lt (dist_le_pi_dist (![q.1 1, q.1 2] : H3ModQ) ![q0.1, q0.2] 0) hqV'
        · exact lt_of_le_of_lt (dist_le_pi_dist (![q.1 1, q.1 2] : H3ModQ) ![q0.1, q0.2] 1) hqV'
      · rw [dist_pi_lt_iff hδ_st]; intro a; fin_cases a
        · simp [qn, inv_mul_cancel₀ hp0, hδ_st]
        · simpa [qn, div_eq_inv_mul] using lt_of_lt_of_le h1 (min_le_right _ _)
        · simpa [qn, div_eq_inv_mul] using lt_of_lt_of_le h2 (min_le_right _ _)
    have hqn_t : qn ∈ h3Tube V' rZ' rTh' :=
      ⟨by simp [qn, inv_mul_cancel₀ hp0], hVloc_sub.1 hqV, lt_of_lt_of_le h0 (min_le_left _ _),
       by simpa [qn, inv_mul_cancel₀ hp0, div_eq_inv_mul] using lt_of_lt_of_le h1 (min_le_left _ _),
       by simpa [qn, inv_mul_cancel₀ hp0, div_eq_inv_mul] using lt_of_lt_of_le h2 (min_le_left _ _)⟩
    have hHom := hφHom qn hqn_t (q.2 0) hp0
    have hq_eq : (qn.1, q.2 0 • qn.2) = q := Prod.ext rfl (by simp [qn, smul_smul, mul_inv_cancel₀ hp0])
    rw [hq_eq] at hHom; rw [hHom]; exact ⟨hUsc _ (hBall_st hqn_d).1 _ hp0, (hDsq i).2.1 _ (hBall_st hqn_d).2 _ hp0⟩
  -- Build lifted phase domain `U_loc` and matched conic module pairs `(W_s1, W_t1)` & `(W_s2, W_loc)`
  let U_loc := φInv_st ⁻¹' h3Tube V_loc rZ_loc rTh_loc ∩ (U_s ∩ opRealDsqV2 O J_aff chartSwap i)
  have hUloc_o : IsOpen U_loc := isOpen_iff_mem_nhds.mpr fun z ⟨hz1, hz2, hz3⟩ => by
    filter_upwards [(hφInvAn z hz2).continuousAt.eventually ((h4el_tube_open Metric.isOpen_ball).mem_nhds hz1), hUso.mem_nhds hz2, (hDsq i).1.mem_nhds hz3] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have hUloc_c : f1IsConic U_loc := fun z ⟨hz1, hz2, hz3⟩ c hc => ⟨by change φInv_st (z.1, c • z.2) ∈ h3Tube V_loc rZ_loc rTh_loc; rw [hφInvHom z hz2 c hc]; exact h4el_tube_conic _ hz1 c hc, hUsc _ hz2 c hc, (hDsq i).2.1 _ hz3 c hc⟩
  have hMap_Uloc : Set.MapsTo φ_st (h3Tube V_loc rZ_loc rTh_loc) U_loc := fun q hq =>
    ⟨by simpa [hφLI q ⟨hq.1, hVloc_sub.1 hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2 (min_le_left _ _)⟩] using hq, hMap_loc hq⟩
  have hL_loc : OpModDomLiftsInto O 0 i U_loc W_loc :=
    ⟨hUloc_o, hUloc_c, fun _ h => hUsSub h.2.1, h4el_cone_open Metric.isOpen_ball, h4el_cone_conic, fun pt hpt => hV'dom _ (hVloc_sub.1 hpt.1) pt.2 hpt.2, fun pt hpt => by
      have hLam : (![0, pt.1.1, pt.1.2], ![1, 0, 0]) ∈ h3Tube V_loc rZ_loc rTh_loc := ⟨one_ne_zero, by simpa [h3BaseQ] using hpt.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩
      obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨⟨one_ne_zero, hVloc_sub.1 hLam.2.1, lt_of_lt_of_le hLam.2.2.1 (min_le_left _ _), lt_of_lt_of_le hLam.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hLam.2.2.2.2 (min_le_left _ _)⟩, rfl, rfl, rfl, one_ne_zero⟩
      have hIn := hMap_Uloc hLam; rw [hEq] at hIn
      exact ⟨(hMod0O.2.1 i pt.1 pt.2).mp (hV'dom _ (hVloc_sub.1 hpt.1) pt.2 hpt.2) |>.2,
        by simpa [h3BaseQ, h4el_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht'] using hUloc_c _ hIn (pt.2 * t'⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht'))⟩⟩
  let V_s2 : Set H3ModQ := R2.P.angle '' V_loc
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_s2
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_s2
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := opConjModDom W_loc
  have hVs2_o : IsOpen V_s2 := by
    have hEq : V_s2 = {w ∈ R2.P.source | R2.P.angleInv w ∈ V_loc} := by
      ext w; exact ⟨fun ⟨u, hu, huw⟩ => ⟨huw ▸ (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_sub.2.2.1 hu))).1,
          by rw [← huw, (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_sub.2.2.1 hu))).2.1]; exact hu⟩,
        fun ⟨hw1, hw2⟩ => ⟨R2.P.angleInv w, hw2, (hR2spec.2.2.2.2.2.2.2.2.1 w hw1).2⟩⟩
    rw [hEq]; exact isOpen_iff_mem_nhds.mpr fun w ⟨hw1, hw2⟩ => by
      filter_upwards [hR2spec.2.1.mem_nhds hw1, (hR2spec.2.2.2.2.2.2.1 w hw1).continuousAt.eventually (Metric.isOpen_ball.mem_nhds hw2)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
  have hPair2 : OpCompModPair Obar O J_rev (chartSwap i) i W_s2 W_loc :=
    ⟨h4el_cone_open hVs2_o, h4el_cone_conic, fun ⟨q, t⟩ ⟨⟨u, hu, hqu⟩, ht⟩ => by
        have hS : (q, t) ∈ h4ModSrcAtV1 Obar O J_rev 0 R2.P.i R2.P.j :=
          hR2spec.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, ← hqu] using (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_sub.2.2.1 hu))).1, ht⟩
        rwa [hR2i, hR2j] at hS,
      h4el_cone_open Metric.isOpen_ball, h4el_cone_conic, fun _ h => (hWsqSub (hWloc_sub h)).1, fun ⟨q, t⟩ ⟨hqV, ht⟩ => by
        have hM := (hR2spec.2.2.2.2.2.2.2.1 ![q.1, q.2] (R2.in_parent (hVloc_sub.2.2.1 hqV))).2.2; rw [hR2i, hR2j] at hM
        exact ⟨(R2.P.angle ![q.1, q.2] 0, R2.P.angle ![q.1, q.2] 1), ⟨⟨![q.1, q.2], hqV, by funext a; fin_cases a <;> rfl⟩, ht⟩, hM⟩⟩
  have hPair1 : OpCompModPair Obar O J_rev i (chartSwap i) W_s1 W_t1 := by
    have hWt1_in_R1 : ∀ pt : (ℂ × ℂ) × ℂ, pt ∈ W_t1 → (![pt.1.1, pt.1.2] : H3ModQ) ∈ R1.window ∧
        ∃ u ∈ V_loc, h4elConjQ (R2.P.angle u) = ![pt.1.1, pt.1.2] := fun ⟨q, t⟩ ⟨⟨u, hu, hqu⟩, _⟩ => by
      have h2 : h4elConjQ (R2.P.angle u) = ![q.1, q.2] := by
        funext a; fin_cases a <;> [simpa [h4elConjQ, conjAngular] using congrArg (fun z : H3ModQ => star (z 1)) hqu;
          simpa [h4elConjQ, conjAngular] using congrArg (fun z : H3ModQ => star (z 0)) hqu]
      exact ⟨h2 ▸ hVloc_sub.2.2.2 hu, u, hu, h2⟩
    refine ⟨h4el_opConjModDom_open (h4el_cone_open Metric.isOpen_ball), h4el_opConjModDom_conic h4el_cone_conic,
      fun pt hpt => by simpa [h4elConjModPt, conjAngular] using (hWsqSub (hWloc_sub ⟨hpt.1, hpt.2⟩)).2.2.1,
      h4el_opConjModDom_open (h4el_cone_open hVs2_o), h4el_opConjModDom_conic h4el_cone_conic,
      fun ⟨q, t⟩ hqt => by
        obtain ⟨hR1w, _⟩ := hWt1_in_R1 (q, t) hqt
        have hT1 : (q, t) ∈ h4ModTgtAtV1 Obar O J_rev 0 R1.P.i R1.P.j :=
          hR1spec.2.2.2.2.1 ⟨R1.in_parent hR1w, star_ne_zero.mp hqt.2⟩
        rwa [hR1i, hR1j] at hT1,
      fun ⟨q, t⟩ hqt => by
        obtain ⟨hR1w, u, hu, hqu⟩ := hWt1_in_R1 (q, t) hqt
        have hBack := hR1_angle_back u (hVloc_sub.2.1 hu) (hVloc_sub.2.2.1 hu) (hqu ▸ hR1w)
        have hM1 := (hR1spec.2.2.2.2.2.2.2.1 ![q.1, q.2] (R1.in_parent hR1w)).2.2
        have hA1 : R1.P.angle ![q.1, q.2] = h4elConjQ u := by rw [← hqu]; exact hBack
        rw [hR1i, hR1j, hA1] at hM1
        have hu_vec : (![u 0, u 1] : H3ModQ) = u := by funext a; fin_cases a <;> rfl
        exact ⟨conjAngular (u 0, u 1), ⟨by simpa [opConjModDom, h1SymbolCone, h1ProjectiveAngleV1, conjAngular, hu_vec] using hu, star_ne_zero.mpr (star_ne_zero.mp hqt.2)⟩,
          by simpa [h4elConjQ, conjAngular] using hM1⟩⟩
  -- Define `T_loc` on `W_loc`, obtain semilinearity & principal-1 via the two split helpers, then apply `hB2a.2.1`!
  let T_loc : OpModSec → OpModSec := fun w => iso (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w))))))
  have hI_loc := hIso' V_loc Metric.isOpen_ball hVloc_sub.1
  have hF1 := (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).1 _ _ hPair1
  have hF2 := (hComp.2.2.2.2.2.2.2.1 (chartSwap i) i).1 _ _ hPair2
  have hZ_loc := h4el_f1Z_mono hB2a 0 _ U_loc _ hUloc_o hUloc_c (fun _ h => h.2.2) (hZSpec i).1.1
  have hZa_loc := h4el_f1ZAdj_an hB2a 0 _ _ hZ_loc
  have hStepAn : ∀ d w, opModIsAnalytic d W_loc w → opModIsAnalytic d W_loc (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv w))))) := fun d w hw =>
    hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w hw).2)))
  have hZaAn : ∀ {d'' u'}, opModIsAnalytic d'' W_loc u' →
      opModIsAnalytic d'' {pt | ![pt.1.1, pt.1.2] ∈ V_loc ∧ pt.2 ≠ 0} (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) u') := fun {d'' u'} hu' => by
    have h := hMod0O.2.2.2.2.2.1 i U_loc W_loc 0 d'' (f1ZAdjoint 0 (ZOp i)) u' hL_loc hZa_loc hu'
    rwa [zero_add] at h
  have hTloc_semi : h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc h4GermStdModAct h4GermStdModAct id T_loc :=
    h4el_real_mod_square_Tloc_semi hTr hC2a hB2a hO hObar hJ hSwap hQuant hComp hZSpec
      i q0 V' rZ' rTh' U_s φ_st φInv_st st stInv iso isoInv hUsSub hStSh hStInvSh hStRI hIso'
      r_loc rZ_loc rTh_loc hrZ_loc hrTh_loc (min_le_left _ _) (min_le_left _ _) hVloc_sub.1
      U_loc hUloc_o hUloc_c (fun _ h => h.2) hMap_Uloc (fun _ h => h.1) hL_loc V_s2 hVs2_o hPair1 hPair2
  have hPrinc1 : opModPrincipal 0 (T_loc opModGen0) q0 t0 = opModPrincipal 0 opModGen0 q0 t0 :=
    h4el_real_mod_square_princ1 hTr hB2a hO hObar hJ Cbar C0 hC0_std hC_conj_flat hC_conj_read hC_idx hZSpec
      i q0 t0 ht0 hpt0_dom hq0_Dsq (hWsqSub hpt0).2.1 R1 R2 hR1i hR1j hR2i hR2j hR1c hq0_in_R2
      (hSlitAll R1) (hSlitAll R2) hC_mid hQ_mid hq_mid_tgt
      V' rZ' rTh' U_s φ_st st iso isoInv hV'o hrZ' hrTh' hUso hUsc hUsSub hφAn hφMap hφHom hφLam hStSh hIso' hq0V'
      r_loc hr_loc (fun u hu hR1w => hR1_angle_back u (hVloc_sub.2.1 hu) (hVloc_sub.2.2.1 hu) hR1w)
      U_loc hUloc_o hUloc_c (fun _ h => h.2) hL_loc
      ⟨hVloc_sub.1, fun _ h => hWsqSub (hVloc_sub.2.1 h), hVloc_sub.2.2.1, hVloc_sub.2.2.2⟩ hVs2_o
      (hStepAn 0 opModGen0 (h4el_opModGen0_an hB2a W_loc (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic))
  -- Deduce `opModEqOn W_loc (T_loc w) w` for all `w` via `hB2a.2.1`, then cancel `ZOp i^*`!
  have hId_semi : h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc h4GermStdModAct h4GermStdModAct id id :=
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ => h4el_modEq_refl _, fun _ _ _ _ => h4el_modEq_refl _, fun _ _ h => h, fun _ _ _ _ _ _ => h4el_modEq_refl _⟩
  have hTloc_id := hB2a.2.1 V_loc V_loc rZ_loc rTh_loc id id T_loc id Metric.isOpen_ball (convex_ball _ _).isPreconnected ⟨![q0.1, q0.2], Metric.mem_ball_self hr_loc⟩
    Metric.isOpen_ball hrZ_loc hrTh_loc hId_semi hTloc_semi (fun _ _ _ => h4el_modEq_refl _) (fun _ _ h => ⟨h, h4el_modEq_refl _⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ => h4el_modEq_refl _)
    ⟨(q0, t0), ⟨Metric.mem_ball_self hr_loc, ht0⟩, by simp [opModPrincipal, opModGen0], hPrinc1⟩ d (iso v)
    ((hI_loc.2.2.2.1 d v (h4el_opMod_mono (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic hWloc_sub hv)).1)
  -- Recover `FMod (c i) i (conj (jMod i (conj v))) = O.modAct 0 i (ZOp i) v` on `W_loc`, evaluated at `(k0, q0, t0)`!
  have hv_loc : opModIsAnalytic d W_loc v := h4el_opMod_mono (h4el_cone_open Metric.isOpen_ball) h4el_cone_conic hWloc_sub hv
  have hInvEq := h4el_modEq_trans (h4el_modEq_symm (hI_loc.2.2.2.2.1 d _ (hZaAn (hStepAn d (iso v) (hI_loc.2.2.2.1 d v hv_loc).1))).1)
    (h4el_modEq_trans (hI_loc.1 d _ _ (hTloc_semi.2.2.2.1 d _ (hI_loc.2.2.2.1 d v hv_loc).1) (hI_loc.2.2.2.1 d v hv_loc).1 hTloc_id).2 (hI_loc.2.2.2.2.1 d v hv_loc).1)
  have hStepIso : opModEqOn W_loc (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj (isoInv (iso v)))))) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj v)))) :=
    hF2.1 d _ _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (hI_loc.2.2.2.1 d v hv_loc).1).2)))
      (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc)))
      (by simpa [W_t1, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (hI_loc.2.2.2.1 d v hv_loc).1).2)
        (hTr.1.2.2.1 d _ _ hv_loc) (h4el_opModSecConj_eqOn (hI_loc.2.2.2.2.1 d v hv_loc).1)))
  have hZaV : opModEqOn W_loc (O.modAct 0 i (f1ZAdjoint 0 (ZOp i)) (FMod (chartSwap i) i (opModSecConj (jMod i (opModSecConj v))))) v :=
    h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc
      (hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))
      (hStepAn d (iso v) (hI_loc.2.2.2.1 d v hv_loc).1) (h4el_eqOn_refl _) (h4el_modEq_symm hStepIso)) hInvEq
  have hActZ := h4el_modEq_trans (h4el_modEq_symm (hMod0O.2.2.2.2.2.2.1 i _ _ d _ hL_loc (hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))))
    (h4el_modEq_trans (hMod0O.2.2.2.2.1 i _ _ 0 d _ _ _ _ hL_loc (h4el_f1ZOne_an hB2a U_loc hUloc_o hUloc_c).1 (h4el_f1ZProd_an hB2a 0 0 U_loc _ _ hZ_loc hZa_loc)
      (hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))
      (hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))
      (h4el_eqOn_symm (h4el_eqOn_mono (fun _ h => h.2.2) (hZSpec i).1.2.2.2)) (h4el_modEq_refl _))
      (h4el_modEq_trans (hMod0O.2.2.2.2.2.2.2.1 i _ _ 0 0 d (ZOp i) (f1ZAdjoint 0 (ZOp i)) _ hL_loc hZ_loc hZa_loc
        (hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc)))))
        (hMod0O.2.2.2.2.1 i _ _ 0 d _ _ _ _ hL_loc hZ_loc hZ_loc
          (by simpa only [zero_add] using hMod0O.2.2.2.2.2.1 i _ _ 0 d _ _ hL_loc hZa_loc
                (hF2.2.2.2 d _ (by simpa [W_t1, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc)))))
          hv_loc (h4el_eqOn_refl _) hZaV)))
  exact hActZ k0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩


end MasterAssembly

theorem S_h_4c2d_real_mod_square_v1_v1
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hInvSt : T_h_4c2b_invert_chosen_straight_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_real_mod_square_v1 := by
  refine ⟨fun hO hJ => h4el_real_cone_iso hO hJ,
    fun hO hObar hJ hSwap hQuant => h4el_real_ZOp hTr hC2a hB2a hO hObar hJ hSwap hQuant, ?_⟩
  intro Λ ι γ _ _ O J_aff chartSwap k TOp_full ZOp FMod Cbar C0 C hO hObar hJ hSwap hQuant hLocO hC0_std hCC0
    hC_conj_flat hC_conj_read hC_idx hComp hProdWin hZSpec
  have hCeq : h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0 = C := hCC0 hJ.2.1.2.1
  subst hCeq
  exact h4el_real_mod_square hTr hSlitProp hInvSt hC2a hB2a hO hObar hJ hSwap hQuant hLocO Cbar C0 hC0_std
    hC_conj_flat hC_conj_read hC_idx hComp hProdWin hZSpec

end ProjectiveTwistorEinsteinGerms.Cards
