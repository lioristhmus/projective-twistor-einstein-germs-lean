module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_mod_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### Section 1: Primitives and Paired Real-Square Domain Helpers -/

private def s33a2c_conjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private abbrev s33a2c_conjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private abbrev s33a2c_f1Z_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2c_f1ZOne_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2c_f1ZProd_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2c_f1ZAdj_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev s33a2c_opModGen0_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma s33a2c_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma s33a2c_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma s33a2c_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) : opConjModDom (opConjModDom W) = W := by ext pt; simp [opConjModDom, conjAngular]
private lemma s33a2c_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) := continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
private lemma s33a2c_cont_conjQ : Continuous s33a2c_conjQ := continuous_pi fun k => by fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _)
private lemma s33a2c_cont_conjModPt : Continuous s33a2c_conjModPt :=
  ((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk
    (Complex.continuous_conj.comp continuous_snd)
private lemma s33a2c_opConjModDom_open {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) : IsOpen (opConjModDom W) := hW.preimage s33a2c_cont_conjModPt
private lemma s33a2c_opConjModDom_conic {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    ∀ pt ∈ opConjModDom W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W :=
  fun pt hpt => ⟨star_ne_zero.mp (hW _ hpt).1, fun c hc => by simpa [opConjModDom, star_mul'] using (hW _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩
private lemma s33a2c_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun a => by fin_cases a <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)
private lemma s33a2c_cone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
private lemma s33a2c_tube_open {U0 : Set H3ModQ} {r1 r2 : ℝ} (hUo : IsOpen U0) : IsOpen (h3Tube U0 r1 r2) := by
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
private lemma s33a2c_tube_conic {U0 : Set H3ModQ} {r1 r2 : ℝ} : f1IsConic (h3Tube U0 r1 r2) :=
  fun _ ⟨hp0, hqV, h0, h1, h2⟩ c hc =>
    ⟨mul_ne_zero hc hp0, hqV, h0, by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩
private lemma s33a2c_conjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) :=
  fun q hq c hc => by
    have hEq : conjVec (c • q.2) = star c • conjVec q.2 := funext fun k => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
    simpa [f1ConjPhaseSet, hEq] using hU _ hq (star c) (star_ne_zero.mpr hc)

private lemma s33a2c_eqOn_refl {U : Set F1PhasePt} (P : F1ZSym) : f1ZEqOn U P P := fun _ _ _ => rfl
private lemma s33a2c_eqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm
private lemma s33a2c_eqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hs : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q := fun d q hq => h d q (hs hq)
private lemma s33a2c_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma s33a2c_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) : opModEqOn W v u := fun d p hp => (h d p hp).symm
private lemma s33a2c_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec} (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d p hp => (h1 d p hp).trans (h2 d p hp)
private lemma s33a2c_opModSecConj_eqOn {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn (opConjModDom W) (opModSecConj u) (opModSecConj v) := fun d p hp => congrArg star (h d (s33a2c_conjModPt p) hp)
private lemma s33a2c_opMod_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW2o : IsOpen W2) (hW2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hs : W2 ⊆ W1) (hv : opModIsAnalytic d W1 v) : opModIsAnalytic d W2 v := by
  have hSub : opModToH3Set W2 ⊆ opModToH3Set W1 := fun _ h => hs h
  have hO2 : IsOpen (opModToH3Set W2) :=
    hW2o.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hs hpt), hO2, fun qt hqt c hc => (hW2c _ hqt).2 c hc, fun qt hqt => (hW2c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
    fun K hKc hK => hv.2.2.2.2.2 K hKc (hK.trans hSub)⟩

private lemma s33a2c_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma s33a2c_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
private lemma s33a2c_isSky_inj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {a b : Bool} {z1 z2 : ℂ × ℂ}
    (h : AtlasSame O.OY O.phiY (O.Q 0 a b z1) (O.Q 0 a b z2)) : z1 = z2 := by
  have hS := (mem_of_mem_nhds (s33a2c_calObj hO).1.2.2.2).2.1.1 a b z1 a b z2 h
  exact Prod.ext (by rcases hS.1 with ⟨_, h1⟩ | ⟨h1, _⟩; exact h1; exact (h1 rfl).elim)
    (by rcases hS.2 with ⟨_, h2⟩ | ⟨h2, _⟩; exact h2; exact (h2 rfl).elim)

private lemma s33a2c_phaseToContact_conj (q : F1PhasePt) : f1PhaseToContact (g5ConjPhasePt q) = conjVec (f1PhaseToContact q) := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, g5ConjPhasePt, conjVec, star_div₀]
private lemma s33a2c_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, mul_assoc])
private lemma s33a2c_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma s33a2c_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma s33a2c_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) : f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun a => by fin_cases a <;> rfl)
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma s33a2c_phaseHom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (a : ι) (b : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h a b (q.1, c • q.2) = ((opCompPhaseMap O1 h a b q).1, c • (opCompPhaseMap O1 h a b q).2) := by
  simp only [opCompPhaseMap, s33a2c_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, s33a2c_contactToPhase_smul]
private lemma s33a2c_dtgt_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (a : ι) (b : κ) : f1IsConic (opCompDtgt O1 O2 h a b) := fun q hq c hc =>
  ⟨(hO2.1.1 b).2 q hq.1 c hc, by simpa [s33a2c_phaseToContact_smul q hc] using hq.2.1,
   by simpa [s33a2c_phaseToContact_smul q hc] using hq.2.2.1, by rw [s33a2c_phaseHom O1 h a b q hc]; exact (hO1.1.1 a).2 _ hq.2.2.2 c hc⟩
private lemma s33a2c_paired_dsq_conic {Lam : ℂ} {ι : Type}
    {O_p O_pbar : IndependentOperatorTuple ι} {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
    {chartSwapBar : ι → ι}
    (hOp : IsIndependentOperatorObjectV2 Lam O_p) (hObarP : IsIndependentOperatorObjectV2 Lam (conjOpTuple O_pbar))
    (hOpbar : IsIndependentOperatorObjectV2 (star Lam) O_pbar) (hObarPbar : IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O_p))
    (j : ι) : f1IsConic (opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j) := by
  let Obar_p := conjOpTuple O_pbar; let Obar_pbar := conjOpTuple O_p
  let J_rev_p := conjCalibratedAffineHom J_aff_pbar; let J_rev_pbar := conjCalibratedAffineHom J_aff_p
  let Dtgt_pbar : ι → Set F1PhasePt := fun r => opCompDtgt Obar_pbar O_pbar J_rev_pbar r (chartSwapBar r)
  let S : Set F1PhasePt := {q : F1PhasePt |
    q ∈ opCompDtgt Obar_p O_p J_rev_p (chartSwapBar j) j ∧
    let q1 : F1PhasePt := opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q
    q1 ∈ f1ConjPhaseSet (Dtgt_pbar j) ∧
    opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (conjVec q1.1, conjVec q1.2) = (conjVec q.1, conjVec q.2)}
  have hSc : ∀ q ∈ S, ∀ c : ℂ, c ≠ 0 → (q.1, c • q.2) ∈ S := fun q ⟨h1, h2, h3⟩ c hc => by
    have hph1 := s33a2c_phaseHom Obar_p J_rev_p (chartSwapBar j) j q hc
    have hsm : ∀ (a : ℂ) (v : Fin 3 → ℂ), conjVec (a • v) = star a • conjVec v := fun a v =>
      funext fun k => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
    refine ⟨s33a2c_dtgt_conic hObarP hOp J_rev_p (chartSwapBar j) j q h1 c hc,
      by rw [hph1]; exact s33a2c_conjPhaseSet_conic (s33a2c_dtgt_conic hObarPbar hOpbar J_rev_pbar j (chartSwapBar j)) _ h2 c hc, ?_⟩
    show opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j)
        (conjVec (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (q.1, c • q.2)).1,
         conjVec (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (q.1, c • q.2)).2) =
      (conjVec q.1, conjVec (c • q.2))
    simp only [hph1, hsm]
    exact (s33a2c_phaseHom Obar_pbar J_rev_pbar j (chartSwapBar j)
      (conjVec (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q).1,
       conjVec (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q).2)
      (star_ne_zero.mpr hc)).trans (by rw [h3])
  intro q hq c hc
  have hCont : Continuous (fun w : F1PhasePt => (w.1, c⁻¹ • w.2)) :=
    continuous_fst.prodMk (continuous_snd.const_smul c⁻¹)
  have hNhds : S ∈ 𝓝 q := mem_interior_iff_mem_nhds.mp hq
  have hPre : (fun w : F1PhasePt => (w.1, c⁻¹ • w.2)) ⁻¹' S ∈ 𝓝 (q.1, c • q.2) :=
    hCont.continuousAt.preimage_mem_nhds (by simpa [smul_smul, inv_mul_cancel₀ hc] using hNhds)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hPre fun w hw =>
    show w ∈ S from by simpa [smul_smul, mul_inv_cancel₀ hc] using hSc _ hw c hc)

private lemma s33a2c_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s33a2c_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33a2c_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩
private lemma s33a2c_atlasCoord_eq_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} {i : ι} (hs : AtlasSame O phiA p q) (hq : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord phiA p i = atlasCoord phiA q i :=
  let h := s33a2c_atlasSame_trans hA hs (s33a2c_atlasSame_chart hq); ⟨h.1, h.2⟩
private lemma s33a2c_exists_slit_pt (σ : P1P1Chart) (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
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

/-! ### Section 2: Part (1) Global Paired Complex All-Degree Module Real Square -/

private lemma s33a2c_part1
    (hSemi : T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1)
    (hPrinc : T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1)
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hInvSt : T_h_4c2b_invert_chosen_straight_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
    {O_p O_pbar : IndependentOperatorTuple ι}
    {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
    {chartSwap chartSwapBar : ι → ι}
    {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
    {TOp_p TOp_pbar : ι → ι → ι → ι → F1ZSym}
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
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hJp : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_pbar)) (opToCalibratedAffine O_p) (conjCalibratedAffineHom J_aff_pbar))
    (hJpbar : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple O_p)) (opToCalibratedAffine O_pbar) (conjCalibratedAffineHom J_aff_p))
    (hBaseP : (conjCalibratedAffineHom J_aff_pbar).base 0 = 0)
    (hBasePbar : (conjCalibratedAffineHom J_aff_p).base 0 = 0)
    (hQuantP : h4c2cIsQuantizedOperatorArrow (conjOpTuple O_pbar) O_p 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff_pbar) 1 k_p)
    (hQuantPbar : h4c2cIsQuantizedOperatorArrow (conjOpTuple O_p) O_pbar 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff_p) 1 k_pbar)
    (hCp0_std : h4RootSliceStandardAtV1 C_p0) (hCpbar0_std : h4RootSliceStandardAtV1 C_pbar0)
    (hCp_eq : ∀ h0 : (conjCalibratedAffineHom J_aff_pbar).base 0 = 0,
      Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p) (fun _ => x) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i)) C_p0 h0.symm = C_p)
    (hCpbar_eq : ∀ h0 : (conjCalibratedAffineHom J_aff_p).base 0 = 0,
      Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar) (fun _ => x) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i)) C_pbar0 h0.symm = C_pbar)
    (hCbarP_flat : ∀ I z, Cbar_p.flat 0 I z = star (C_pbar0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hCbarPbar_flat : ∀ I z, Cbar_pbar.flat 0 I z = star (C_p0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hCbarP_read : ∀ (a : γBar) (s : MPt) (hs : s ∈ Cbar_p.X a) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar_p.V a)) (v : H1RootGermRepV1 (conjOpTuple O_pbar) 0 (Cbar_p.index a) pt),
      v.W ⊆ h1SymbolCone (Cbar_p.V a) →
      h1GermAngularReadV1 (Cbar_p.line a) s hs pt hp (Quot.mk _ v) =
        star ((C_pbar0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (C_pbar0.standard a 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2)))
    (hCbarPbar_read : ∀ (a : γ) (s : MPt) (hs : s ∈ Cbar_pbar.X a) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar_pbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O_p) 0 (Cbar_pbar.index a) pt),
      v.W ⊆ h1SymbolCone (Cbar_pbar.V a) →
      h1GermAngularReadV1 (Cbar_pbar.line a) s hs pt hp (Quot.mk _ v) =
        star ((C_p0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (C_p0.standard a 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2)))
    (hCbarP_idx : ∀ a : γBar, Cbar_p.index a = C_pbar0.index a ∧ Cbar_p.X a = Set.univ ∧ C_pbar0.X a = Set.univ ∧
      Cbar_p.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_pbar0.V a})
    (hCbarPbar_idx : ∀ a : γ, Cbar_pbar.index a = C_p0.index a ∧ Cbar_pbar.X a = Set.univ ∧ C_p0.X a = Set.univ ∧
      Cbar_pbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_p0.V a})
    (hCompP : IsRootedOpPhysicalComparisonV1 (conjOpTuple O_pbar) O_p 1 (fun _ => 1) id id ⟨conjCalibratedAffineHom J_aff_pbar, 1, k_p, TOp_p, FMod_p⟩ Cbar_p C_p)
    (hCompPbar : IsRootedOpPhysicalComparisonV1 (conjOpTuple O_p) O_pbar 1 (fun _ => 1) id id ⟨conjCalibratedAffineHom J_aff_p, 1, k_pbar, TOp_pbar, FMod_pbar⟩ Cbar_pbar C_pbar)
    (hSlitP : ∀ R : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_pbar) (k := k_p) Cbar_p C_p, h4GluedSliceWindowSlitMarkComparisonV1 R FMod_p)
    (hSlitPbar : ∀ R : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_p) (k := k_pbar) Cbar_pbar C_pbar, h4GluedSliceWindowSlitMarkComparisonV1 R FMod_pbar)
    (hProdWinP : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O_pbar) O_p (conjCalibratedAffineHom J_aff_pbar) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_pbar) (k := k_p) Cbar_p C_p, P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hProdWinPbar : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O_p) O_pbar (conjCalibratedAffineHom J_aff_p) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_p) (k := k_pbar) Cbar_pbar C_pbar, P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hZSpec : ∀ j : ι, g5IsNormalizedUnitary (opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j) (ZOp_p j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O_p.UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj P)))) (g5Ad (ZOp_p j) m P))
    (j : ι) (W_sq : Set ((ℂ × ℂ) × ℂ))
    (hWsq : IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq))
    (hWsqSub : W_sq ⊆ opPairedRealDmodSqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j)
    (d : ℤ) (v : OpModSec) (hv : opModIsAnalytic d W_sq v) :
    opModEqOn W_sq (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v)))) (O_p.modAct 0 j (ZOp_p j) v) := by
  let Obar_p := conjOpTuple O_pbar; let Obar_pbar := conjOpTuple O_p
  let J_rev_p := conjCalibratedAffineHom J_aff_pbar; let J_rev_pbar := conjCalibratedAffineHom J_aff_p
  let Dsq_p : ι → Set F1PhasePt := fun a => opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar a
  have hMod0P := s33a2c_modAt0 hOp; have hMod0Pbar := s33a2c_modAt0 hOpbar
  have hDsq_o : IsOpen (Dsq_p j) := isOpen_interior
  have hDsq_c : f1IsConic (Dsq_p j) := s33a2c_paired_dsq_conic hOp hObarP hOpbar hObarPbar j
  intro k0 ⟨q0, t0⟩ hpt0
  have hpt0_dom : (q0, t0) ∈ O_p.modDom 0 j := hBaseP ▸ (hWsqSub hpt0).1.1.1
  have ht0 : t0 ≠ 0 := (hWsq.2 _ hpt0).1
  obtain ⟨V, rZ, rTh, φ_st, st, iso, isoInv, hStCh⟩ := hMod0P.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j (q0, t0) hpt0_dom
  obtain ⟨V', rZ', rTh', U_s, φInv_st, stInv, _, _, _, hV'o, _, hq0V', hrZ', hrTh', hV'dom,
    hUso, hUsc, hUsSub, _, hφAn, hφInvAn, hφMap, _, hφLI, _, hφHom, hφInvHom, _, hφLam, hStSh, hStInvSh, _, hStRI, hIso'⟩ :=
    hInvSt (fun a => (hOp.2.2.2.2.1 a).1) hMod0P j q0 V rZ rTh φ_st st iso isoInv hStCh
  have hpt0_tgt : (q0, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_p O_p J_rev_p 0 (chartSwapBar j) j := by
    obtain ⟨⟨_, hM_in, hM_dt⟩, q_s0, ⟨hS_dom, hS_in, hS_v, hS_f, hS_dt⟩, hS_map⟩ := (hWsqSub hpt0).1
    have hD : (q0, (1 : ℂ)) ∈ O_p.modDom 0 j := by simpa [inv_mul_cancel₀ ht0] using ((hMod0P.1 j).2 (q0, t0) hpt0_dom).2 t0⁻¹ (inv_ne_zero ht0)
    have hD0 := s33a2c_dtgt_conic hObarP hOp J_rev_p (chartSwapBar j) j _ hM_dt t0⁻¹ (inv_ne_zero ht0)
    rw [s33a2c_contactToPhase_smul, inv_mul_cancel₀ ht0] at hD0
    have hS_dom1 : (q_s0, (1 : ℂ)) ∈ Obar_p.modDom 0 (chartSwapBar j) := by
      simpa [inv_mul_cancel₀ ht0] using (((s33a2c_modAt0 hObarP).1 (chartSwapBar j)).2 (q_s0, t0) hS_dom).2 t0⁻¹ (inv_ne_zero ht0)
    have hS_dt1 := s33a2c_dtgt_conic hObarP hOp J_rev_p (chartSwapBar j) j _ hS_dt t0⁻¹ (inv_ne_zero ht0)
    rw [s33a2c_contactToPhase_smul, mul_left_comm, inv_mul_cancel₀ ht0] at hS_dt1
    exact ⟨⟨hBaseP.symm ▸ hD, hM_in, hD0⟩, q_s0, ⟨hS_dom1, hS_in, hS_v, hS_f, hS_dt1⟩, hS_map⟩
  obtain ⟨R2, hR2i, hR2j, hR2c⟩ := hProdWinP (chartSwapBar j) j q0 hpt0_tgt
  have hR2spec := R2.P.spec
  have hq0_in_R2 : (![q0.1, q0.2] : H3ModQ) ∈ R2.window := by simp [H4RootedPhysicalSliceWindowV1.window, hR2c, R2.positive_radius]
  set q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
  set q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
  have hq0_Dsq : f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1 ∈ Dsq_p j := by
    have hDc := hDsq_c _ (hWsqSub hpt0).2.2.2 t0⁻¹ (inv_ne_zero ht0)
    rwa [s33a2c_contactToPhase_smul, inv_mul_cancel₀ ht0] at hDc
  have hMapR2 := (hR2spec.2.2.2.2.2.2.2.1 _ (R2.in_parent hq0_in_R2)).2.2; rw [hR2i, hR2j] at hMapR2
  have hQ_mid : Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1) =
      conjAtlasPt (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) := by
    simp [Obar_p, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2c_sigma_zero, q_mid, conjAngular]
  have hqs2_src : ((q_s2 0, q_s2 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Obar_p O_p J_rev_p 0 (chartSwapBar j) j := by
    have hqs2_eq : (![q_s2 0, q_s2 1] : H3ModQ) = q_s2 := by funext a; fin_cases a <;> rfl
    have h : ((q_s2 0, q_s2 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Obar_p O_p J_rev_p 0 R2.P.i R2.P.j :=
      hR2spec.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, hqs2_eq] using (hR2spec.2.2.2.2.2.2.2.1 _ (R2.in_parent hq0_in_R2)).1, one_ne_zero⟩
    rwa [hR2i, hR2j] at h
  have hC_mid : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j
      (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1))) =
      atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j) := by
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJp.2.2.2.2.2.2.2.1 _ _ hMapR2
    have hSame := hJp.2.2.2.2.2.2.1.1 (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) p0
      (by simpa [s33a2c_phaseToContact_contactToPhase _ one_ne_zero] using (interior_subset hq0_Dsq).1.2.1) hp0V
      (s33a2c_atlasSame_trans (s33a2c_calObj hOp).1.1 (s33a2c_atlasSame_symm (s33a2c_calObj hOp).1.1 ⟨(hWsqSub hpt0).2.1, rfl⟩) (hBaseP ▸ hp0S))
    have hEqY : atlasCoord Obar_p.phiY (J_rev_p.fInv (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j)) (chartSwapBar j) =
        atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1)) (chartSwapBar j) :=
      (s33a2c_atlasCoord_eq_of_same (s33a2c_calObj hObarP).1.1 (s33a2c_atlasSame_trans (s33a2c_calObj hObarP).1.1 hSame hp0I) hqs2_src.1.2.1).2
    have hp_ne : (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1)).2 0 ≠ 0 :=
      (hObarP.2.2.2.2.1 (chartSwapBar j)).1 (interior_subset hq0_Dsq).1.2.2.2
    rw [s33a2c_phaseToContact_conj]
    have hPC : f1PhaseToContact (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1)) =
        atlasCoord Obar_p.phiY (J_rev_p.fInv (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j)) (chartSwapBar j) := by
      change f1PhaseToContact (f1ContactToPhase _ _) = _
      rw [s33a2c_phaseToContact_contactToPhase _ one_ne_zero]
      have hp_ne' := hp_ne
      rw [opCompPhaseMap, s33a2c_phaseToContact_contactToPhase _ one_ne_zero] at hp_ne'
      exact s33a2c_phaseToContact_contactToPhase _ (by simpa [f1ContactToPhase] using hp_ne')
    rw [hPC, hEqY, hQ_mid]; simp [Obar_p, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2c_conjVec_invol]
  have hq_mid_tgt : (q_mid, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_pbar O_pbar J_rev_pbar 0 j (chartSwapBar j) := by
    have hD_mid : (q_mid, (1 : ℂ)) ∈ O_pbar.modDom 0 (chartSwapBar j) := by simpa [Obar_p, conjOpTuple, s33a2c_sigma_zero, opConjModDom, q_mid, conjAngular] using hqs2_src.1.1
    set p_im := g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1))
    have hp_im : p_im.2 0 ≠ 0 := (hOpbar.2.2.2.2.1 (chartSwapBar j)).1 (interior_subset hq0_Dsq).2.1.1
    have h_mid_Dtgt : f1ContactToPhase (atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j)) 1 ∈ opCompDtgt Obar_pbar O_pbar J_rev_pbar j (chartSwapBar j) := by
      have hEq : f1ContactToPhase (atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j)) 1 = (p_im.1, (p_im.2 0)⁻¹ • p_im.2) := by
        have h1 : (p_im.1, (p_im.2 0)⁻¹ • p_im.2) = ((f1ContactToPhase (f1PhaseToContact p_im) (p_im.2 0)).1, (p_im.2 0)⁻¹ • (f1ContactToPhase (f1PhaseToContact p_im) (p_im.2 0)).2) := by
          rw [s33a2c_contactToPhase_phaseToContact hp_im]
        rw [← hC_mid, h1, s33a2c_contactToPhase_smul, inv_mul_cancel₀ hp_im]
      rw [hEq]; exact s33a2c_dtgt_conic hObarPbar hOpbar J_rev_pbar j (chartSwapBar j) p_im (interior_subset hq0_Dsq).2.1 _ (inv_ne_zero hp_im)
    obtain ⟨⟨hS1_dom, hS1_in, hS1_v, hS1_f, hS1_dt⟩, _⟩ := (hWsqSub hpt0).2.2.1
    have hst0 : star t0 ≠ 0 := star_ne_zero.mpr ht0
    have hS1_dom1 : (conjAngular q0, (1 : ℂ)) ∈ Obar_pbar.modDom 0 j := by
      have h := (((s33a2c_modAt0 hObarPbar).1 j).2 (conjAngular q0, star t0) hS1_dom).2 (star t0)⁻¹ (inv_ne_zero hst0)
      rwa [inv_mul_cancel₀ hst0] at h
    have hS1_dt1 := s33a2c_dtgt_conic hObarPbar hOpbar J_rev_pbar j (chartSwapBar j) _ hS1_dt (star t0)⁻¹ (inv_ne_zero hst0)
    rw [s33a2c_contactToPhase_smul, mul_left_comm, inv_mul_cancel₀ hst0] at hS1_dt1
    have hIn_mid : AtlasInChart O_pbar.OY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j) :=
      ((hMod0Pbar.2.1 (chartSwapBar j) q_mid 1).mp hD_mid).2
    have hVtgt_mid : atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j) ∈ J_rev_pbar.Vtgt (chartSwapBar j) := by
      simpa [s33a2c_phaseToContact_contactToPhase _ one_ne_zero] using h_mid_Dtgt.2.1
    have hInv_in : AtlasInChart Obar_pbar.OY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j))) j := by
      simpa [s33a2c_phaseToContact_contactToPhase _ one_ne_zero] using h_mid_Dtgt.2.2.1
    have hInv2 : opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) p_im =
        g5ConjPhasePt (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1) :=
      (interior_subset hq0_Dsq).2.2
    have hph_ne2 : (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) p_im).2 0 ≠ 0 := by
      rw [hInv2]; simp [g5ConjPhasePt, conjVec, f1ContactToPhase]
    have hInv_coord : atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j))) j =
        atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j := by
      have hL : f1PhaseToContact (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) p_im) =
          atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j))) j := by
        change f1PhaseToContact (f1ContactToPhase _ _) = _
        rw [hC_mid]
        exact s33a2c_phaseToContact_contactToPhase _ (by simpa [opCompPhaseMap, f1ContactToPhase, hC_mid] using hph_ne2)
      rw [← hL, hInv2, s33a2c_phaseToContact_conj, s33a2c_phaseToContact_contactToPhase _ one_ne_zero]
      simp [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2c_sigma_zero, atlasCoord, conjAtlasPt, conjAngular, s33a2c_conjVec_invol]
    have hSame_inv : AtlasSame Obar_pbar.OY Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j)))
        (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) :=
      s33a2c_atlasSame_trans (s33a2c_calObj hObarPbar).1.1 (s33a2c_atlasSame_chart (phiA := Obar_pbar.phiY) hInv_in)
        (s33a2c_atlasSame_symm (s33a2c_calObj hObarPbar).1.1 (by
          have h1 : AtlasSame Obar_pbar.OY Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0))
              (j, atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular q0)) j) := ⟨hS1_in, rfl⟩
          rw [← hInv_coord] at h1; exact h1))
    have hMaps_mid := hJpbar.2.2.2.2.2.2.2.2.1 _ _
      ⟨(chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j)),
        s33a2c_atlasSame_chart (phiA := O_pbar.phiY) hIn_mid, hVtgt_mid, hSame_inv⟩
    exact ⟨⟨hBasePbar.symm ▸ hD_mid, hBasePbar.symm ▸ hIn_mid, by rw [hBasePbar]; exact h_mid_Dtgt⟩,
      conjAngular q0, ⟨hS1_dom1, hS1_in, hS1_v, hS1_f, hS1_dt1⟩, by rw [hBasePbar]; exact hMaps_mid⟩
  obtain ⟨R1, hR1i, hR1j, hR1c⟩ := hProdWinPbar j (chartSwapBar j) q_mid hq_mid_tgt
  have hR1spec := R1.P.spec
  have hR1_angle_back : ∀ u : H3ModQ, ((u 0, u 1), (1 : ℂ)) ∈ W_sq → u ∈ R2.window →
      s33a2c_conjQ (R2.P.angle u) ∈ R1.window → R1.P.angle (s33a2c_conjQ (R2.P.angle u)) = s33a2c_conjQ u := by
    intro u huW huR2 huR1
    set qu : ℂ × ℂ := (u 0, u 1); set qm : ℂ × ℂ := conjAngular (R2.P.angle u 0, R2.P.angle u 1)
    have hMap2 := (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent huR2)).2.2; rw [hR2i, hR2j] at hMap2
    have hMap1 := (hR1spec.2.2.2.2.2.2.2.1 (s33a2c_conjQ (R2.P.angle u)) (R1.in_parent huR1)).2.2; rw [hR1i, hR1j] at hMap1
    have huDsq : f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1 ∈ Dsq_p j := (hWsqSub huW).2.2.2
    have huIn : AtlasInChart O_p.OY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j := (hWsqSub huW).2.1
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hJp.2.2.2.2.2.2.2.1 _ _ hMap2
    have hSameY := s33a2c_atlasSame_trans (s33a2c_calObj hObarP).1.1
      (hJp.2.2.2.2.2.2.1.1 (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) p0
        (by simpa [s33a2c_phaseToContact_contactToPhase _ one_ne_zero] using (interior_subset huDsq).1.2.1) hp0V
        (s33a2c_atlasSame_trans (s33a2c_calObj hOp).1.1 (s33a2c_atlasSame_symm (s33a2c_calObj hOp).1.1 ⟨huIn, rfl⟩) (hBaseP ▸ hp0S))) hp0I
    have hQm : Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (conjAngular qm) =
        conjAtlasPt (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) := by
      simp [Obar_p, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2c_sigma_zero, conjAngular]
    have hqm_vec : (![s33a2c_conjQ (R2.P.angle u) 0, s33a2c_conjQ (R2.P.angle u) 1] : H3ModQ) = s33a2c_conjQ (R2.P.angle u) := by
      funext a; fin_cases a <;> rfl
    have hT1 : ((s33a2c_conjQ (R2.P.angle u) 0, s33a2c_conjQ (R2.P.angle u) 1), (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_pbar O_pbar J_rev_pbar 0 j (chartSwapBar j) := by
      have h : ((s33a2c_conjQ (R2.P.angle u) 0, s33a2c_conjQ (R2.P.angle u) 1), (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_pbar O_pbar J_rev_pbar 0 R1.P.i R1.P.j :=
        hR1spec.2.2.2.2.1 ⟨by rw [hqm_vec]; exact R1.in_parent huR1, one_ne_zero⟩
      rwa [hR1i, hR1j] at h
    have hIn_ci : AtlasInChart O_pbar.OY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j) := by
      simpa [J_rev_pbar, hBasePbar, qm, s33a2c_conjQ, conjAngular] using hT1.1.2.1
    have hEq_y1 : atlasCoord Obar_p.phiY (J_rev_p.fInv (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j)) (chartSwapBar j) =
        conjVec (atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j)) := by
      have hInB : AtlasInChart Obar_p.OY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (conjAngular qm)) (chartSwapBar j) := by
        rw [hQm]; simpa [Obar_p, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, s33a2c_conjVec_invol] using hIn_ci
      have h : atlasCoord Obar_p.phiY (J_rev_p.fInv (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j)) (chartSwapBar j) =
          atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (conjAngular qm)) (chartSwapBar j) :=
        (s33a2c_atlasCoord_eq_of_same (s33a2c_calObj hObarP).1.1 (by simpa [qm, conjAngular] using hSameY) hInB).2
      rw [h, hQm]; simp [Obar_p, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2c_conjVec_invol]
    have hph_ne1 : (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1)).2 0 ≠ 0 :=
      (hObarP.2.2.2.2.1 (chartSwapBar j)).1 (interior_subset huDsq).1.2.2.2
    have hPC1 : f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1))) =
        atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j) := by
      rw [s33a2c_phaseToContact_conj]
      have hL : f1PhaseToContact (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1)) =
          atlasCoord Obar_p.phiY (J_rev_p.fInv (j, atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j)) (chartSwapBar j) := by
        change f1PhaseToContact (f1ContactToPhase _ _) = _
        rw [s33a2c_phaseToContact_contactToPhase _ one_ne_zero]
        have h1' := hph_ne1
        rw [opCompPhaseMap, s33a2c_phaseToContact_contactToPhase _ one_ne_zero] at h1'
        exact s33a2c_phaseToContact_contactToPhase _ (by simpa [f1ContactToPhase] using h1')
      rw [hL, hEq_y1, s33a2c_conjVec_invol]
    have hInv_u : opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1))) =
        g5ConjPhasePt (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1) :=
      (interior_subset huDsq).2.2
    have hph_ne2 : (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1)))).2 0 ≠ 0 := by
      rw [hInv_u]; simp [g5ConjPhasePt, conjVec, f1ContactToPhase]
    have hEq_y2 : atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j))) j =
        conjVec (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) := by
      have hL : f1PhaseToContact (opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) 1)))) =
          atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j))) j := by
        change f1PhaseToContact (f1ContactToPhase _ _) = _
        rw [hPC1]
        have h2' := hph_ne2
        rw [opCompPhaseMap, hPC1] at h2'
        exact s33a2c_phaseToContact_contactToPhase _ (by simpa [f1ContactToPhase] using h2')
      rw [← hL, hInv_u, s33a2c_phaseToContact_conj, s33a2c_phaseToContact_contactToPhase _ one_ne_zero]
    have hQu : Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular qu) = conjAtlasPt (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) := by
      simp [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33a2c_sigma_zero, conjAngular]
    have hIn_u_bar : AtlasInChart Obar_pbar.OY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular qu)) j := by
      rw [hQu]; simpa [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, s33a2c_conjVec_invol] using huIn
    have hCoord_u : atlasCoord Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular qu)) j =
        conjVec (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 qu) j) := by
      rw [hQu]; simp [Obar_pbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, s33a2c_conjVec_invol]
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := hJpbar.2.2.2.2.2.2.2.1 _ _ hMap1
    have hSame1 := s33a2c_atlasSame_trans (s33a2c_calObj hObarPbar).1.1
      (hJpbar.2.2.2.2.2.2.1.1 (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j)) p1
        (by simpa [J_rev_pbar, hBasePbar, qm, s33a2c_conjQ, conjAngular, s33a2c_phaseToContact_contactToPhase _ one_ne_zero] using hT1.1.2.2.2.1) hp1V
        (s33a2c_atlasSame_trans (s33a2c_calObj hOpbar).1.1 (s33a2c_atlasSame_symm (s33a2c_calObj hOpbar).1.1 ⟨hIn_ci, rfl⟩) (by simpa [J_rev_pbar, hBasePbar, qm, s33a2c_conjQ, conjAngular] using hp1S))) hp1I
    have hIn_t1 : AtlasInChart Obar_pbar.OY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j))) j := by
      simpa [J_rev_pbar, hBasePbar, qm, s33a2c_conjQ, conjAngular, s33a2c_phaseToContact_contactToPhase _ one_ne_zero] using hT1.1.2.2.2.2.1
    have hSame_u_bar : AtlasSame Obar_pbar.OY Obar_pbar.phiY (Obar_pbar.Q 0 (Obar_pbar.modPatch j).1 (Obar_pbar.modPatch j).2 (conjAngular qu))
        (j, atlasCoord Obar_pbar.phiY (J_rev_pbar.fInv (chartSwapBar j, atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1 (O_pbar.modPatch (chartSwapBar j)).2 qm) (chartSwapBar j))) j) := by
      simpa [hEq_y2, hCoord_u] using s33a2c_atlasSame_chart (phiA := Obar_pbar.phiY) hIn_u_bar
    have hSameSrc := s33a2c_atlasSame_trans (s33a2c_calObj hObarPbar).1.1 (s33a2c_atlasSame_symm (s33a2c_calObj hObarPbar).1.1 hSame1)
      (s33a2c_atlasSame_trans (s33a2c_calObj hObarPbar).1.1 (s33a2c_atlasSame_chart (phiA := Obar_pbar.phiY) hIn_t1)
        (s33a2c_atlasSame_symm (s33a2c_calObj hObarPbar).1.1 hSame_u_bar))
    have hEq2 := s33a2c_isSky_inj hObarPbar hSameSrc
    funext a; fin_cases a
    · simpa [s33a2c_conjQ, conjAngular, qu] using congrArg Prod.fst hEq2
    · simpa [s33a2c_conjQ, conjAngular, qu] using congrArg Prod.snd hEq2
  have hCtr : (![0, q0.1, q0.2], ![1, 0, 0]) ∈ h3Tube V' rZ' rTh' :=
    ⟨one_ne_zero, by simpa [h3BaseQ] using hq0V', by simp [hrZ'], by simp [hrTh'], by simp [hrTh']⟩
  have hPhi_Dsq : φ_st (![0, q0.1, q0.2], ![1, 0, 0]) ∈ U_s ∩ Dsq_p j := by
    obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨hCtr, rfl, rfl, rfl, one_ne_zero⟩
    refine ⟨hφMap hCtr, ?_⟩; rw [hEq]
    simpa [h3BaseQ, s33a2c_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht0] using hDsq_c _ (hWsqSub hpt0).2.2.2 (t' * t0⁻¹) (mul_ne_zero ht' (inv_ne_zero ht0))
  obtain ⟨δ_st, hδ_st, hBall_st⟩ := Metric.eventually_nhds_iff.mp ((hφAn _ hCtr).continuousAt.eventually ((hUso.inter hDsq_o).mem_nhds hPhi_Dsq))
  have hV_all_o : IsOpen (V' ∩ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_sq} ∩ {q ∈ R2.window | R2.P.angle q ∈ s33a2c_conjQ ⁻¹' R1.window}) :=
    (hV'o.inter (hWsq.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const))).inter
      (isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ => by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq1,
          (hR2spec.2.2.2.2.2.1 q (R2.in_parent hq1)).continuousAt.eventually ((Metric.isOpen_ball.preimage s33a2c_cont_conjQ).mem_nhds hq2)] with z hz1 hz2
        exact ⟨hz1, hz2⟩)
  obtain ⟨r_v, hr_v, hBall_v⟩ := Metric.isOpen_iff.mp hV_all_o ![q0.1, q0.2]
    ⟨⟨hq0V', by simpa [inv_mul_cancel₀ ht0] using (hWsq.2 (q0, t0) hpt0).2 t0⁻¹ (inv_ne_zero ht0)⟩,
     ⟨hq0_in_R2, by
       have hqm_eq : s33a2c_conjQ (R2.P.angle ![q0.1, q0.2]) = ![q_mid.1, q_mid.2] := by funext a; fin_cases a <;> rfl
       change s33a2c_conjQ (R2.P.angle ![q0.1, q0.2]) ∈ R1.window
       rw [hqm_eq, H4RootedPhysicalSliceWindowV1.window, hR1c]
       exact Metric.mem_ball_self R1.positive_radius⟩⟩
  let r_loc := min r_v δ_st; let rZ_loc := min rZ' δ_st; let rTh_loc := min rTh' δ_st
  have hr_loc : 0 < r_loc := lt_min hr_v hδ_st; have hrZ_loc : 0 < rZ_loc := lt_min hrZ' hδ_st; have hrTh_loc : 0 < rTh_loc := lt_min hrTh' hδ_st
  let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
  let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
  have hVloc_sub : V_loc ⊆ V' ∧ V_loc ⊆ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_sq} ∧ V_loc ⊆ R2.window ∧ Set.MapsTo R2.P.angle V_loc (s33a2c_conjQ ⁻¹' R1.window) :=
    ⟨fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).1.1,
     fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).1.2,
     fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).2.1,
     fun _ h => (hBall_v (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_left _ _)))).2.2⟩
  have hWloc_sub : W_loc ⊆ W_sq := fun ⟨q, t⟩ ⟨hqV, ht⟩ => by simpa [mul_one] using (hWsq.2 _ (hVloc_sub.2.1 hqV)).2 t ht
  have hMap_loc : Set.MapsTo φ_st (h3Tube V_loc rZ_loc rTh_loc) (U_s ∩ Dsq_p j) := fun q ⟨hp0, hqV, h0, h1, h2⟩ => by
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
    rw [hq_eq] at hHom; rw [hHom]; exact ⟨hUsc _ (hBall_st hqn_d).1 _ hp0, hDsq_c _ (hBall_st hqn_d).2 _ hp0⟩
  let U_loc := φInv_st ⁻¹' h3Tube V_loc rZ_loc rTh_loc ∩ (U_s ∩ Dsq_p j)
  have hUloc_o : IsOpen U_loc := isOpen_iff_mem_nhds.mpr fun z ⟨hz1, hz2, hz3⟩ => by
    filter_upwards [(hφInvAn z hz2).continuousAt.eventually ((s33a2c_tube_open Metric.isOpen_ball).mem_nhds hz1), hUso.mem_nhds hz2, hDsq_o.mem_nhds hz3] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have hUloc_c : f1IsConic U_loc := fun z ⟨hz1, hz2, hz3⟩ c hc => ⟨by change φInv_st (z.1, c • z.2) ∈ h3Tube V_loc rZ_loc rTh_loc; rw [hφInvHom z hz2 c hc]; exact s33a2c_tube_conic _ hz1 c hc, hUsc _ hz2 c hc, hDsq_c _ hz3 c hc⟩
  have hMap_Uloc : Set.MapsTo φ_st (h3Tube V_loc rZ_loc rTh_loc) U_loc := fun q hq =>
    ⟨by simpa [hφLI q ⟨hq.1, hVloc_sub.1 hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2 (min_le_left _ _)⟩] using hq, hMap_loc hq⟩
  have hL_loc : OpModDomLiftsInto O_p 0 j U_loc W_loc :=
    ⟨hUloc_o, hUloc_c, fun _ h => hUsSub h.2.1, s33a2c_cone_open Metric.isOpen_ball, s33a2c_cone_conic, fun pt hpt => hV'dom _ (hVloc_sub.1 hpt.1) pt.2 hpt.2, fun pt hpt => by
      have hLam : (![0, pt.1.1, pt.1.2], ![1, 0, 0]) ∈ h3Tube V_loc rZ_loc rTh_loc := ⟨one_ne_zero, by simpa [h3BaseQ] using hpt.1, by simp [hrZ_loc], by simp [hrTh_loc], by simp [hrTh_loc]⟩
      obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨⟨one_ne_zero, hVloc_sub.1 hLam.2.1, lt_of_lt_of_le hLam.2.2.1 (min_le_left _ _), lt_of_lt_of_le hLam.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hLam.2.2.2.2 (min_le_left _ _)⟩, rfl, rfl, rfl, one_ne_zero⟩
      have hIn := hMap_Uloc hLam; rw [hEq] at hIn
      exact ⟨(hMod0P.2.1 j pt.1 pt.2).mp (hV'dom _ (hVloc_sub.1 hpt.1) pt.2 hpt.2) |>.2,
        by simpa [h3BaseQ, s33a2c_contactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht'] using hUloc_c _ hIn (pt.2 * t'⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht'))⟩⟩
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
  have hPair2 : OpCompModPair Obar_p O_p J_rev_p (chartSwapBar j) j W_s2 W_loc :=
    ⟨s33a2c_cone_open hVs2_o, s33a2c_cone_conic, fun ⟨q, t⟩ ⟨⟨u, hu, hqu⟩, ht⟩ => by
        have hS : (q, t) ∈ h4ModSrcAtV1 Obar_p O_p J_rev_p 0 R2.P.i R2.P.j :=
          hR2spec.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, ← hqu] using (hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVloc_sub.2.2.1 hu))).1, ht⟩
        rwa [hR2i, hR2j] at hS,
      s33a2c_cone_open Metric.isOpen_ball, s33a2c_cone_conic, fun _ h => (hWsqSub (hWloc_sub h)).1, fun ⟨q, t⟩ ⟨hqV, ht⟩ => by
        have hM := (hR2spec.2.2.2.2.2.2.2.1 ![q.1, q.2] (R2.in_parent (hVloc_sub.2.2.1 hqV))).2.2; rw [hR2i, hR2j] at hM
        exact ⟨(R2.P.angle ![q.1, q.2] 0, R2.P.angle ![q.1, q.2] 1), ⟨⟨![q.1, q.2], hqV, by funext a; fin_cases a <;> rfl⟩, ht⟩, hM⟩⟩
  have hPair1 : OpCompModPair Obar_pbar O_pbar J_rev_pbar j (chartSwapBar j) W_s1 W_t1 := by
    have hWt1_in_R1 : ∀ pt : (ℂ × ℂ) × ℂ, pt ∈ W_t1 → (![pt.1.1, pt.1.2] : H3ModQ) ∈ R1.window ∧
        ∃ u ∈ V_loc, s33a2c_conjQ (R2.P.angle u) = ![pt.1.1, pt.1.2] := fun ⟨q, t⟩ ⟨⟨u, hu, hqu⟩, _⟩ => by
      have h2 : s33a2c_conjQ (R2.P.angle u) = ![q.1, q.2] := by
        funext a; fin_cases a <;> [simpa [s33a2c_conjQ, conjAngular] using congrArg (fun z : H3ModQ => star (z 1)) hqu;
          simpa [s33a2c_conjQ, conjAngular] using congrArg (fun z : H3ModQ => star (z 0)) hqu]
      exact ⟨h2 ▸ hVloc_sub.2.2.2 hu, u, hu, h2⟩
    refine ⟨s33a2c_opConjModDom_open (s33a2c_cone_open Metric.isOpen_ball), s33a2c_opConjModDom_conic s33a2c_cone_conic,
      fun pt hpt => by simpa [s33a2c_conjModPt, conjAngular] using (hWsqSub (hWloc_sub ⟨hpt.1, hpt.2⟩)).2.2.1,
      s33a2c_opConjModDom_open (s33a2c_cone_open hVs2_o), s33a2c_opConjModDom_conic s33a2c_cone_conic,
      fun ⟨q, t⟩ hqt => by
        obtain ⟨hR1w, _⟩ := hWt1_in_R1 (q, t) hqt
        have hT1 : (q, t) ∈ h4ModTgtAtV1 Obar_pbar O_pbar J_rev_pbar 0 R1.P.i R1.P.j :=
          hR1spec.2.2.2.2.1 ⟨R1.in_parent hR1w, star_ne_zero.mp hqt.2⟩
        rwa [hR1i, hR1j] at hT1,
      fun ⟨q, t⟩ hqt => by
        obtain ⟨hR1w, u, hu, hqu⟩ := hWt1_in_R1 (q, t) hqt
        have hBack := hR1_angle_back u (hVloc_sub.2.1 hu) (hVloc_sub.2.2.1 hu) (hqu ▸ hR1w)
        have hM1 := (hR1spec.2.2.2.2.2.2.2.1 ![q.1, q.2] (R1.in_parent hR1w)).2.2
        have hA1 : R1.P.angle ![q.1, q.2] = s33a2c_conjQ u := by rw [← hqu]; exact hBack
        rw [hR1i, hR1j, hA1] at hM1
        have hu_vec : (![u 0, u 1] : H3ModQ) = u := by funext a; fin_cases a <;> rfl
        exact ⟨conjAngular (u 0, u 1), ⟨by simpa [opConjModDom, h1SymbolCone, h1ProjectiveAngleV1, conjAngular, hu_vec] using hu, star_ne_zero.mpr (star_ne_zero.mp hqt.2)⟩,
          by simpa [s33a2c_conjQ, conjAngular] using hM1⟩⟩
  let T_loc : OpModSec → OpModSec := fun w => iso (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))))
  have hI_loc := hIso' V_loc Metric.isOpen_ball hVloc_sub.1
  have hF1 := (hCompPbar.2.2.2.2.2.2.2.1 j (chartSwapBar j)).1 _ _ hPair1
  have hF2 := (hCompP.2.2.2.2.2.2.2.1 (chartSwapBar j) j).1 _ _ hPair2
  have hZ_loc := s33a2c_f1Z_mono hB2a 0 _ U_loc _ hUloc_o hUloc_c (fun _ h => h.2.2) (hZSpec j).1.1
  have hZa_loc := s33a2c_f1ZAdj_an hB2a 0 _ _ hZ_loc
  have hStepAn : ∀ d w, opModIsAnalytic d W_loc w → opModIsAnalytic d W_loc (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))) := fun d w hw =>
    hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d w hw).2)))
  have hZaAn : ∀ {d'' u'}, opModIsAnalytic d'' W_loc u' →
      opModIsAnalytic d'' {pt | ![pt.1.1, pt.1.2] ∈ V_loc ∧ pt.2 ≠ 0} (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) u') := fun {d'' u'} hu' => by
    have h := hMod0P.2.2.2.2.2.1 j U_loc W_loc 0 d'' (f1ZAdjoint 0 (ZOp_p j)) u' hL_loc hZa_loc hu'
    rwa [zero_add] at h
  have hTloc_semi : h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc h4GermStdModAct h4GermStdModAct id T_loc :=
    hSemi Cbar_p C_p Cbar_pbar C_pbar hOp hObarP hOpbar hObarPbar hSwap hJp hJpbar hBaseP hBasePbar
      hQuantP hQuantPbar hCompP hCompPbar hZSpec j q0 V' rZ' rTh' U_s φ_st φInv_st st stInv iso isoInv
      hUsSub hStSh hStInvSh hStRI hIso' r_loc rZ_loc rTh_loc hrZ_loc hrTh_loc (min_le_left _ _) (min_le_left _ _)
      hVloc_sub.1 U_loc hUloc_o hUloc_c (fun _ h => h.2) hMap_Uloc (fun _ h => h.1) hL_loc V_s2 hVs2_o hPair1 hPair2
  have hPrinc1 : opModPrincipal 0 (T_loc opModGen0) q0 t0 = opModPrincipal 0 opModGen0 q0 t0 :=
    hPrinc C_p0 C_pbar0 Cbar_p Cbar_pbar C_p C_pbar hOp hObarP hOpbar hObarPbar hSwap hJp hJpbar hBaseP hBasePbar
      hCp0_std hCpbar0_std hCp_eq hCpbar_eq hCbarP_flat hCbarPbar_flat hCbarP_read hCbarPbar_read hCbarP_idx hCbarPbar_idx
      (fun a => (hZSpec a).1) j q0 t0 ht0 hpt0_dom hq0_Dsq (hWsqSub hpt0).2.1 R1 R2 hR1i hR1j hR2i hR2j
      (by rw [hR1c]; funext a; fin_cases a <;> rfl) hq0_in_R2 (hSlitPbar R1) (hSlitP R2) hC_mid hQ_mid hq_mid_tgt
      V' rZ' rTh' U_s φ_st st iso isoInv hV'o hrZ' hrTh' hUso hUsc hUsSub hφAn hφMap hφHom hφLam hStSh hIso' hq0V'
      r_loc hr_loc (fun u hu hR1w => hR1_angle_back u (hVloc_sub.2.1 hu) (hVloc_sub.2.2.1 hu) hR1w)
      U_loc hUloc_o hUloc_c (fun _ h => h.2) hL_loc hVloc_sub.1 (fun _ h => hWsqSub (hVloc_sub.2.1 h))
      hVloc_sub.2.2.1 hVloc_sub.2.2.2 hVs2_o
      (hStepAn 0 opModGen0 (s33a2c_opModGen0_an hB2a W_loc (s33a2c_cone_open Metric.isOpen_ball) s33a2c_cone_conic))
  have hId_semi : h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc h4GermStdModAct h4GermStdModAct id id :=
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ => s33a2c_modEq_refl _, fun _ _ _ _ => s33a2c_modEq_refl _, fun _ _ h => h, fun _ _ _ _ _ _ => s33a2c_modEq_refl _⟩
  have hTloc_id := hB2a.2.1 V_loc V_loc rZ_loc rTh_loc id id T_loc id Metric.isOpen_ball (convex_ball _ _).isPreconnected ⟨![q0.1, q0.2], Metric.mem_ball_self hr_loc⟩
    Metric.isOpen_ball hrZ_loc hrTh_loc hId_semi hTloc_semi (fun _ _ _ => s33a2c_modEq_refl _) (fun _ _ h => ⟨h, s33a2c_modEq_refl _⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ => s33a2c_modEq_refl _)
    ⟨(q0, t0), ⟨Metric.mem_ball_self hr_loc, ht0⟩, by simp [opModPrincipal, opModGen0], hPrinc1⟩ d (iso v)
    ((hI_loc.2.2.2.1 d v (s33a2c_opMod_mono (s33a2c_cone_open Metric.isOpen_ball) s33a2c_cone_conic hWloc_sub hv)).1)
  have hv_loc : opModIsAnalytic d W_loc v := s33a2c_opMod_mono (s33a2c_cone_open Metric.isOpen_ball) s33a2c_cone_conic hWloc_sub hv
  have hInvEq := s33a2c_modEq_trans (s33a2c_modEq_symm (hI_loc.2.2.2.2.1 d _ (hZaAn (hStepAn d (iso v) (hI_loc.2.2.2.1 d v hv_loc).1))).1)
    (s33a2c_modEq_trans (hI_loc.1 d _ _ (hTloc_semi.2.2.2.1 d _ (hI_loc.2.2.2.1 d v hv_loc).1) (hI_loc.2.2.2.1 d v hv_loc).1 hTloc_id).2 (hI_loc.2.2.2.2.1 d v hv_loc).1)
  have hStepIso : opModEqOn W_loc (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv (iso v)))))) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v)))) :=
    hF2.1 d _ _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (hI_loc.2.2.2.1 d v hv_loc).1).2)))
      (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc)))
      (by simpa [W_t1, s33a2c_opConjModDom_invol] using s33a2c_opModSecConj_eqOn (hF1.1 d _ _ (hTr.1.2.2.1 d _ _ (hI_loc.2.2.2.1 d _ (hI_loc.2.2.2.1 d v hv_loc).1).2)
        (hTr.1.2.2.1 d _ _ hv_loc) (s33a2c_opModSecConj_eqOn (hI_loc.2.2.2.2.1 d v hv_loc).1)))
  have hZaV : opModEqOn W_loc (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j)) (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v))))) v :=
    s33a2c_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 d _ _ _ _ hL_loc hZa_loc hZa_loc
      (hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))
      (hStepAn d (iso v) (hI_loc.2.2.2.1 d v hv_loc).1) (s33a2c_eqOn_refl _) (s33a2c_modEq_symm hStepIso)) hInvEq
  have hActZ := s33a2c_modEq_trans (s33a2c_modEq_symm (hMod0P.2.2.2.2.2.2.1 j _ _ d _ hL_loc (hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))))
    (s33a2c_modEq_trans (hMod0P.2.2.2.2.1 j _ _ 0 d _ _ _ _ hL_loc (s33a2c_f1ZOne_an hB2a U_loc hUloc_o hUloc_c).1 (s33a2c_f1ZProd_an hB2a 0 0 U_loc _ _ hZ_loc hZa_loc)
      (hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))
      (hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc))))
      (s33a2c_eqOn_symm (s33a2c_eqOn_mono (fun _ h => h.2.2) (hZSpec j).1.2.2.2)) (s33a2c_modEq_refl _))
      (s33a2c_modEq_trans (hMod0P.2.2.2.2.2.2.2.1 j _ _ 0 0 d (ZOp_p j) (f1ZAdjoint 0 (ZOp_p j)) _ hL_loc hZ_loc hZa_loc
        (hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc)))))
        (hMod0P.2.2.2.2.1 j _ _ 0 d _ _ _ _ hL_loc hZ_loc hZ_loc
          (by simpa only [zero_add] using hMod0P.2.2.2.2.2.1 j _ _ 0 d _ _ hL_loc hZa_loc
                (hF2.2.2.2 d _ (by simpa [W_t1, s33a2c_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (hF1.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv_loc)))))
          hv_loc (s33a2c_eqOn_refl _) hZaV)))
  exact hActZ k0 (q0, t0) ⟨Metric.mem_ball_self hr_loc, ht0⟩

/-! ### Section 3: Part (2) Real-Slice `IsRootedOpRealStructureV1` and Strict `s ≠ 1` Rigidity -/

private def s33a2c_retag_window {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k k' : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (hk : k R.P.i R.P.j = k' R.P.i R.P.j) :
    H4RootedPhysicalSliceWindowV1 (h := h) (k := k') Cs Ct :=
  { P :=
      { i := R.P.i, j := R.P.j, center := R.P.center, center_dom := R.P.center_dom, radius := R.P.radius,
        source := R.P.source, forward := R.P.forward, reverse := R.P.reverse, angle := R.P.angle, angleInv := R.P.angleInv,
        lam := R.P.lam, J := R.P.J, phi1 := R.P.phi1, phi1Inv := R.P.phi1Inv, phi2 := R.P.phi2, phi2Inv := R.P.phi2Inv,
        phase := R.P.phase, iso1 := R.P.iso1, iso1Inv := R.P.iso1Inv, iso2 := R.P.iso2, iso2Inv := R.P.iso2Inv,
        transport := R.P.transport, transportInv := R.P.transportInv,
        spec := by simpa only [hk] using R.P.spec }
    s := R.s, t := R.t, source_index := R.source_index, target_index := R.target_index,
    source_base := R.source_base, target_base := R.target_base, center := R.center, radius := R.radius,
    positive_radius := R.positive_radius, in_parent := R.in_parent, in_target := R.in_target, in_source := R.in_source }

private lemma s33a2c_real_paired_cover {ι γ γBar : Type} [Fintype γ] [Fintype γBar]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
    {rbar r : MPt → ι → H3ModQ → Prop}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r)
    (hProdWin : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar C, P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hPairCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : ι,
      let σ := O.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i)) :
    ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := fun i _ => k i (chartSwap i)) Cbar C),
      (∀ R ∈ cover, R.P.j = chartSwap R.P.i) ∧
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (O.modPatch R.P.j).1 (O.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window) := by
  let J_rev := conjCalibratedAffineHom J_aff
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hChartCov : ∀ a b : Bool, ∃ s : Finset (H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => k i (chartSwap i)) Cbar C),
      (∀ R ∈ s, R.P.j = chartSwap R.P.i) ∧
      ∀ z ∈ K, ∃ R ∈ s, ∃ w : ℂ × ℂ, P1P1Same a b z (O.modPatch R.P.j).1 (O.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window := by
    intro a b
    let pick : ℂ × ℂ → H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => k i (chartSwap i)) Cbar C := fun z =>
      let i := (hPairCov a b z).choose
      let hi := (hPairCov a b z).choose_spec
      let R0 := (hProdWin i (chartSwap i) (p1p1Coord (a, b) (O.modPatch (chartSwap i)) z) hi.2.2).choose
      let hR0 := (hProdWin i (chartSwap i) (p1p1Coord (a, b) (O.modPatch (chartSwap i)) z) hi.2.2).choose_spec
      s33a2c_retag_window R0 (by rw [hR0.1, hR0.2.1])
    let U : ℂ × ℂ → Set (ℂ × ℂ) := fun z0 =>
      let R := pick z0; let σ := O.modPatch R.P.j
      {z : ℂ × ℂ | (a ≠ σ.1 → z.1 ≠ 0) ∧ (b ≠ σ.2 → z.2 ≠ 0) ∧ (![(p1p1Coord (a, b) σ z).1, (p1p1Coord (a, b) σ z).2] : H3ModQ) ∈ R.window}
    have hUo : ∀ z0, IsOpen (U z0) := fun z0 => isOpen_iff_mem_nhds.mpr fun z ⟨h1, h2, h3⟩ => by
      let σ := O.modPatch (pick z0).P.j
      have hc1 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord a σ.1 w.1) z := by
        by_cases h : a = σ.1
        · simp [p1FactorCoord, h]; exact continuous_fst.continuousAt
        · simp [p1FactorCoord, h]; exact continuous_fst.continuousAt.inv₀ (h1 h)
      have hc2 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord b σ.2 w.2) z := by
        by_cases h : b = σ.2
        · simp [p1FactorCoord, h]; exact continuous_snd.continuousAt
        · simp [p1FactorCoord, h]; exact continuous_snd.continuousAt.inv₀ (h2 h)
      have hCont : ContinuousAt (fun w : ℂ × ℂ => (![(p1p1Coord (a, b) σ w).1, (p1p1Coord (a, b) σ w).2] : H3ModQ)) z :=
        continuousAt_pi.mpr fun k' => by fin_cases k' <;> [exact hc1; exact hc2]
      have hN1 : ∀ᶠ w in 𝓝 z, a ≠ σ.1 → w.1 ≠ 0 := by
        by_cases h : a = σ.1
        · exact Filter.Eventually.of_forall fun _ hc => (hc h).elim
        · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (h1 h)] with w hw _; exact hw
      have hN2 : ∀ᶠ w in 𝓝 z, b ≠ σ.2 → w.2 ≠ 0 := by
        by_cases h : b = σ.2
        · exact Filter.Eventually.of_forall fun _ hc => (hc h).elim
        · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds (h2 h)] with w hw _; exact hw
      filter_upwards [hN1, hN2, hCont.eventually (Metric.isOpen_ball.mem_nhds h3)] with w hw1 hw2 hw3; exact ⟨hw1, hw2, hw3⟩
    have hMem : ∀ z0, z0 ∈ U z0 := fun z0 => by
      have hi := (hPairCov a b z0).choose_spec
      have hR0 := (hProdWin _ _ _ hi.2.2).choose_spec
      refine ⟨by simpa [pick, s33a2c_retag_window, hR0.2.1] using hi.1, by simpa [pick, s33a2c_retag_window, hR0.2.1] using hi.2.1, ?_⟩
      change (![_, _] : H3ModQ) ∈ Metric.ball (pick z0).center (pick z0).radius
      have hSelf : (pick z0).center ∈ Metric.ball (pick z0).center (pick z0).radius := Metric.mem_ball_self (pick z0).positive_radius
      simpa [pick, s33a2c_retag_window, hR0.2.1, hR0.2.2] using hSelf
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo fun z _ => Set.mem_iUnion.mpr ⟨z, hMem z⟩
    refine ⟨t.image pick, fun R hR => by
        obtain ⟨z0, _, rfl⟩ := Finset.mem_image.mp hR
        have hR0 := (hProdWin _ _ _ (hPairCov a b z0).choose_spec.2.2).choose_spec
        simp [pick, s33a2c_retag_window, hR0.1, hR0.2.1],
      fun z hz => by
        obtain ⟨z0, hz0, hzu⟩ := Set.mem_iUnion₂.mp (ht hz)
        refine ⟨pick z0, Finset.mem_image_of_mem pick hz0, p1p1Coord (a, b) (O.modPatch (pick z0).P.j) z, ?_, hzu.2.2⟩
        exact ⟨by by_cases h : a = (O.modPatch (pick z0).P.j).1 <;> [exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩;
              exact Or.inr ⟨h, hzu.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩],
          by by_cases h : b = (O.modPatch (pick z0).P.j).2 <;> [exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩;
              exact Or.inr ⟨h, hzu.2.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩]⟩⟩
  refine ⟨Finset.univ.biUnion (fun ab : Bool × Bool => (hChartCov ab.1 ab.2).choose),
    fun R hR => by obtain ⟨ab, _, hRab⟩ := Finset.mem_biUnion.mp hR; exact (hChartCov ab.1 ab.2).choose_spec.1 R hRab,
    fun a b z => ?_⟩
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let z1' : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let z2' : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  have hz1K : z1' ∈ Metric.closedBall (0 : ℂ) 1 := by
    by_cases h : ‖z.1‖ ≤ 1
    · simp [z1', h]
    · simp only [z1', h, ↓reduceIte, Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hz2K : z2' ∈ Metric.closedBall (0 : ℂ) 1 := by
    by_cases h : ‖z.2‖ ≤ 1
    · simp [z2', h]
    · simp only [z2', h, ↓reduceIte, Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  obtain ⟨R, hRs, w, hSame, hw⟩ := (hChartCov a' b').choose_spec.2 (z1', z2') ⟨hz1K, hz2K⟩
  refine ⟨R, Finset.mem_biUnion.mpr ⟨(a', b'), Finset.mem_univ _, hRs⟩, w, ?_, hw⟩
  have hP1 : ∀ (c1 c2 c3 : Bool) (u1 u2 u3 : ℂ), P1Same c1 u1 c2 u2 → P1Same c2 u2 c3 u3 → P1Same c1 u1 c3 u3 := by
    intro c1 c2 c3 u1 u2 u3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨h12, hu1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨h23, _, rfl⟩
      · exact Or.inr ⟨h12, hu1, rfl⟩
      · exact Or.inl ⟨by cases c1 <;> cases c2 <;> cases c3 <;> simp_all, (inv_inv u1).symm⟩
  have hS1 : P1Same a z.1 a' z1' := by
    by_cases h : ‖z.1‖ ≤ 1
    · exact Or.inl ⟨by simp [a', h], by simp [z1', h]⟩
    · exact Or.inr ⟨by cases a <;> simp [a', h], fun h0 => h (by simp [h0]), by simp [z1', h]⟩
  have hS2 : P1Same b z.2 b' z2' := by
    by_cases h : ‖z.2‖ ≤ 1
    · exact Or.inl ⟨by simp [b', h], by simp [z2', h]⟩
    · exact Or.inr ⟨by cases b <;> simp [b', h], fun h0 => h (by simp [h0]), by simp [z2', h]⟩
  exact ⟨hP1 _ _ _ _ _ _ hS1 hSame.1, hP1 _ _ _ _ _ _ hS2 hSame.2⟩

private lemma s33a2c_part2
    {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
    {O : IndependentOperatorTuple ι}
    {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι}
    {k : ι → ι → F1ZSym → F1ZSym}
    {TOp_full : ι → ι → ι → ι → F1ZSym}
    {ZOp : ι → F1ZSym}
    {FMod : ι → ι → OpModSec → OpModSec}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (hO : IsIndependentOperatorObjectV2 Lam O) (hObar : IsIndependentOperatorObjectV2 Lam (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hSwap : ∀ i, chartSwap (chartSwap i) = i)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff) 1 k)
    (hOv : h4c2cHasOperatorOverlapUnits (conjOpTuple O) O (conjCalibratedAffineHom J_aff) k TOp_full)
    (hC_std : h4RootSliceStandardAtV1 C)
    (hDsqCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∃ i : ι, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧ f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ opRealDsqV2 O J_aff chartSwap i)
    (hPairCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : ι,
      let σ := O.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i))
    (hZOp : ∀ i : ι, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (ZOp i) ∧
      (∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opRealDsqV2 O J_aff chartSwap i → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj P)))) (g5Ad (ZOp i) m P)) ∧
      f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (k i (chartSwap i) (f1ZConj (ZOp i))) (ZOp (chartSwap i)))
    (hComp : IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O 1 (fun _ => 1) id id ⟨conjCalibratedAffineHom J_aff, 1, k, TOp_full, FMod⟩ Cbar C)
    (hSlitAll : ∀ R : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar C, h4GluedSliceWindowSlitMarkComparisonV1 R FMod)
    (hProdWin : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar C, P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hhF : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ x in 𝓝 (0 : MPt),
      (conjOpTuple O).coneFrame x ≠ 0 ∧ O.coneFrame ((conjCalibratedAffineHom J_aff).base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O.coneLocSys ((conjCalibratedAffineHom J_aff).base x)) ((conjOpTuple O).coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * (conjOpTuple O).coneFrame x = O.coneFrame ((conjCalibratedAffineHom J_aff).base x))
    (hModSq : ∀ i W_sq, IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
      W_sq ⊆ opRealDmodSqV2 O J_aff chartSwap i → ∀ d v, opModIsAnalytic d W_sq v →
      opModEqOn W_sq (FMod (chartSwap i) (chartSwap (chartSwap i)) (opModSecConj (FMod i (chartSwap i) (opModSecConj v)))) (O.modAct 0 i (ZOp i) v)) :
    let jMod : ι → OpModSec → OpModSec := fun i => FMod i (chartSwap i)
    IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
      (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp jMod Cbar C ∧
    ∀ s : ℂ, s ≠ 1 →
      ¬ IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
        (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp (fun i v => opModSmul s (jMod i v)) Cbar C := by
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hBase0' : (conjCalibratedAffineHom J_aff).base 0 = 0 := hJ.2.1.2.1
  let comp : OpPhysicalComparison ι ι := ⟨J_rev, 1, k, TOp_full, FMod⟩
  obtain ⟨cover_p, hPair_p, hCov_p⟩ := s33a2c_real_paired_cover Cbar C hProdWin hPairCov
  refine ⟨?_, ?_⟩
  · refine ⟨hJ, hSwap, hQuant.2.1, fun a b z j hj => hBase0 ▸ hQuant.2.2.1 a b z j (hBase0.symm ▸ hj), hDsqCov,
      fun i => ⟨hQuant.2.2.2.2.2 i (chartSwap i), (hZOp i).1.1, (hZOp i).1.2.1, (hZOp i).1.2.2.1, (hZOp i).1.2.2.2,
        fun Vs Vt h1 h2 h3 h4 h5 h6 h7 m P hP => by simpa only [hSwap i, g5Ad] using (hZOp i).2.1 Vs Vt h1 h2 h3 h4 h5 h6 h7 m P hP,
        (hZOp i).2.2⟩,
      fun i j => hOv.1 i j (chartSwap i) (chartSwap j),
      fun i j k' => hOv.2 i j k' (chartSwap i) (chartSwap j) (chartSwap k'),
      fun i => ⟨(hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).1, (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).2.1,
        by simpa only [comp, hBase0'] using (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).2.2, hModSq i⟩,
      fun i j W_s W_ov hWs hWss hWo hWos hMap d v hv => by
        simpa only [comp, hBase0'] using hComp.2.2.2.2.2.2.2.2.1 i j (chartSwap i) (chartSwap j) W_s W_ov hWs hWss hWo hWos
          (fun pt hpt q1 hM1 => hMap pt hpt q1 (by simpa only [comp, hBase0'] using hM1)) d v hv,
      hhF, ⟨cover_p, hPair_p, hCov_p, fun R hR => ?_⟩⟩
    have hEq := hPair_p R hR
    have hS := hSlitAll (s33a2c_retag_window R (by simp only [hEq]))
    refine ⟨hS.1, fun q hq Vs Vt hVso hVs hVto hVt hMa hMi Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
    have h := hS.2 q hq Vs Vt hVso hVs hVto hVt hMa hMi Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v
    have hF : (fun i _ => FMod i (chartSwap i)) R.P.i R.P.j = FMod R.P.i R.P.j := by simp only [hEq]
    change ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) ((fun i _ => FMod i (chartSwap i)) R.P.i R.P.j v.val), _
    rw [hF]; exact h
  · intro s hs hRealS
    obtain ⟨cover_s, hPair_s, hCov_s, hSlit_s⟩ := hRealS.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨R', hR'in, w, _, hw⟩ := hCov_s false false (0, 0)
    have hEq := hPair_s R' hR'in
    let R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := k) Cbar C := s33a2c_retag_window R' (by simp only [hEq])
    have hS_orig := hSlitAll R
    have hS_sc := hSlit_s R' hR'in
    obtain ⟨Vs, Vt, Us, Ut, hVso, hVto, hqa, hqw, hVs_sub, hVt_sub, hMapA, hMapI, hLs, hLt⟩ := hS_sc.1 ![w.1, w.2] hw
    obtain ⟨Is, zs, _, hzs, hMs⟩ := s33a2c_exists_slit_pt (Obar.modPatch R'.P.i) (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1) one_ne_zero
    obtain ⟨It, zt, _, hzt, hMt⟩ := s33a2c_exists_slit_pt (O.modPatch R'.P.j) w one_ne_zero
    have hqa_vec : (![R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1] : H3ModQ) = R'.P.angle ![w.1, w.2] := by funext a; fin_cases a <;> rfl
    have hps_in : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cbar.V R'.s) := by
      rw [hMs]; exact ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using (hVs_sub hqa).2, one_ne_zero⟩
    obtain ⟨rep, hRep⟩ := Quot.exists_rep (((Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in).symm 1)
    have hRep1 : (Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in (Quot.mk _ rep) = 1 := by
      rw [hRep]; exact ((Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in).apply_symm_apply 1
    have hRepW1_o : IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ rep.W} :=
      rep.lift.2.2.2.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    let Vs' : Set H3ModQ := Vs ∩ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ rep.W}
    let Vt' : Set H3ModQ := {q ∈ Vt | R'.P.angle q ∈ Vs'}
    have hVs'o : IsOpen Vs' := hVso.inter hRepW1_o
    have hVt'o : IsOpen Vt' := isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ => by
      filter_upwards [hVto.mem_nhds hq1, (R'.P.spec.2.2.2.2.2.1 q (R'.in_parent (hVt_sub hq1))).continuousAt.eventually (hVs'o.mem_nhds hq2)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    have hqa' : R'.P.angle ![w.1, w.2] ∈ Vs' := ⟨hqa, by simpa [hMs] using rep.at_point⟩
    have hqw' : ![w.1, w.2] ∈ Vt' := ⟨hqw, hqa'⟩
    have hps_Vs' : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs' := by rw [hMs]; exact ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using hqa', one_ne_zero⟩
    have hpt_Vt' : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt' := by rw [hMt]; exact ⟨hqw', one_ne_zero⟩
    have hpt_Ct : h1RootOpMarkV1 It zt ∈ h1SymbolCone (C.V R'.t) := by rw [hMt]; exact ⟨R'.in_target (hVt_sub hqw'.1), one_ne_zero⟩
    have hMapA' : Set.MapsTo R'.P.angle Vt' Vs' := fun _ h => h.2
    have hMapI' : Set.MapsTo R'.P.angleInv Vs' Vt' := fun q hq => ⟨hMapI hq.1, by rwa [(R'.P.spec.2.2.2.2.2.2.2.2.1 q (hVs_sub hq.1).1).2]⟩
    have hLs' : OpModDomLiftsInto Obar 0 R'.P.i (Us ∩ rep.U) (h1SymbolCone Vs') :=
      ⟨hLs.1.inter rep.lift.1, fun _ h c hc => ⟨hLs.2.1 _ h.1 c hc, rep.lift.2.1 _ h.2 c hc⟩, fun _ h => hLs.2.2.1 h.1,
        s33a2c_cone_open hVs'o, s33a2c_cone_conic, fun _ h => hLs.2.2.2.2.2.1 ⟨h.1.1, h.2⟩,
        fun pt hpt => ⟨(hLs.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩).1, (hLs.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩).2,
          by have h1 := (rep.lift.2.2.2.2.2.2 pt (by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hpt.1.2).2 pt.2 hpt.2)).2
             simpa [R'.source_index] using h1⟩⟩
    have hLt' : OpModDomLiftsInto O (J_rev.base 0) R'.P.j Ut (h1SymbolCone Vt') :=
      ⟨hLt.1, hLt.2.1, hLt.2.2.1, s33a2c_cone_open hVt'o, s33a2c_cone_conic, fun _ h => hLt.2.2.2.2.2.1 ⟨h.1.1, h.2⟩, fun _ h => hLt.2.2.2.2.2.2 _ ⟨h.1.1, h.2⟩⟩
    have hv_an : opModIsAnalytic 0 (h1SymbolCone Vs') rep.rep.val :=
      s33a2c_opMod_mono (s33a2c_cone_open hVs'o) s33a2c_cone_conic (fun ⟨q, t⟩ ⟨hq, ht⟩ => by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hq.2).2 t ht) rep.rep.property
    obtain ⟨hf_orig, hEq_orig, _⟩ := hS_orig.2 ![w.1, w.2] hw Vs' Vt' hVs'o (fun _ h => hVs_sub h.1) hVt'o (fun _ h => hVt_sub h.1)
      hMapA' hMapI' (Us ∩ rep.U) Ut hLs' hLt' Is It zs zt hzs hzt (by rw [hMs]; rfl) (by rw [hMt]; rfl) hps_Vs' hpt_Vt' ⟨rep.rep.val, hv_an⟩
    obtain ⟨hf_sc, hEq_sc, _⟩ := hS_sc.2 ![w.1, w.2] hw Vs' Vt' hVs'o (fun _ h => hVs_sub h.1) hVt'o (fun _ h => hVt_sub h.1)
      hMapA' hMapI' (Us ∩ rep.U) Ut hLs' hLt' Is It zs zt hzs hzt (by rw [hMs]) (by rw [hMt]; rfl) hps_Vs' hpt_Vt' ⟨rep.rep.val, hv_an⟩
    have hTargetSc : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), by simpa [hEq] using hf_sc⟩⟩) =
        s * h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
          hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) := by
      unfold h1GermSlitReadV1 h1GermAngularReadV1
      have hM1 := (h4SingleRootSliceLineV1 C R'.target_base R'.target_index).model_reads (J_rev.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 It zt)
        hpt_Ct ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), by simpa [hEq] using hf_sc⟩⟩
        (fun _ h => ⟨R'.in_target (hVt_sub h.1.1), h.2⟩)
      have hM2 := (h4SingleRootSliceLineV1 C R'.target_base R'.target_index).model_reads (J_rev.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 It zt)
        hpt_Ct ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩
        (fun _ h => ⟨R'.in_target (hVt_sub h.1.1), h.2⟩)
      have hSm := (hC_std R'.t R'.target_base Vt' hVt'o (fun _ h => R'.in_target (hVt_sub h.1))).2 s (FMod R'.P.i R'.P.j rep.rep.val) hf_orig 0 (w, 1) ⟨hqw', one_ne_zero⟩
      rw [hM1, hM2]; simp only [h4SingleRootSliceLineV1, hMt, opModPrincipal]
      rw [hSm]; simp only [opModSmul, ← smul_eq_mul, LinearEquiv.map_smul]; ring
    have hSourceNe : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
        (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) ≠ 0 := by
      have hCast : ∀ {j0 : ι} (hj : j0 = R'.P.i) (r : H1RootGermRepV1 Obar 0 j0 (h1RootOpMarkV1 Is zs)),
          (hj ▸ r).U = r.U ∧ (hj ▸ r).W = r.W ∧ (hj ▸ r).rep.val = r.rep.val := by rintro _ rfl _; exact ⟨rfl, rfl, rfl⟩
      have hC_rep := hCast R'.source_index rep
      have hQ_same : (Quot.mk (H1RootGermRelV1 (O := Obar) (x := 0) (i := R'.P.i) (p := h1RootOpMarkV1 Is zs))
          ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩ : H1RootGermV1 Obar 0 R'.P.i (h1RootOpMarkV1 Is zs)) =
          Quot.mk _ (R'.source_index ▸ rep) :=
        Quot.sound ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', Set.Subset.rfl, fun _ h => hC_rep.1.symm ▸ h.2,
          Set.Subset.rfl, fun ⟨q, t⟩ ⟨hq, ht⟩ => hC_rep.2.1.symm ▸ (by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hq.2).2 t ht),
          ⟨rep.rep.val, hv_an⟩, ⟨rep.rep.val, hv_an⟩, s33a2c_modEq_refl _, by rw [hC_rep.2.2]; exact s33a2c_modEq_refl _, rfl⟩
      rw [hQ_same]; unfold h1GermSlitReadV1 h1GermAngularReadV1
      have hFl : h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs ≠ 0 :=
        div_ne_zero ((Cbar.flat_iso 0 ⟨R'.s, R'.source_base⟩).2.1 Is zs hzs)
          ((Cbar.flat_iso 0 ⟨R'.s, R'.source_base⟩).2.1 ((false, false), false) f1CalibratedConePt
            ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
      have hMod1Aux : ∀ (j0 : ι) (hj : Cbar.index R'.s = j0),
          (h4SingleRootSliceLineV1 Cbar R'.source_base hj).model 0 (Set.mem_singleton _) (h1RootOpMarkV1 Is zs) hps_in (Quot.mk _ (hj ▸ rep)) = 1 := by
        rintro _ rfl; exact hRep1
      rw [hMod1Aux R'.P.i R'.source_index]
      exact mul_ne_zero (((h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index).frame.line _).map_ne_zero_iff.mpr one_ne_zero) hFl
    have hRHS_ne : ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R'.contactFactor ![w.1, w.2]) *
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
          (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) *
        h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt ≠ 0 := by
      have hConeO : O.coneFrame (J_rev.base 0) ≠ 0 := (mem_of_mem_nhds hhF.choose_spec).2.1
      have hConeB : Obar.coneFrame 0 ≠ 0 := (mem_of_mem_nhds hhF.choose_spec).1
      have hCF_ne : R'.contactFactor ![w.1, w.2] ≠ 0 := by
        unfold H4RootedPhysicalSliceWindowV1.contactFactor
        have hT : (w, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 R'.P.i R'.P.j := R'.P.spec.2.2.2.2.1 ⟨R'.in_parent hw, one_ne_zero⟩
        have hS : ((R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Obar O J_rev 0 R'.P.i R'.P.j :=
          R'.P.spec.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using (R'.P.spec.2.2.2.2.2.2.2.1 _ (R'.in_parent hw)).1, one_ne_zero⟩
        have hM := (R'.P.spec.2.2.2.2.2.2.2.1 _ (R'.in_parent hw)).2.2
        have hu_in : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch R'.P.i).1 (Obar.modPatch R'.P.i).2 (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1)) R'.P.i ∈ J_rev.Vsrc R'.P.i := hS.1.2.2.1
        obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hM
        have hInJ : AtlasInChart O.OY (J_rev.f (R'.P.i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch R'.P.i).1 (Obar.modPatch R'.P.i).2 (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1)) R'.P.i)) R'.P.j :=
          (s33a2c_atlasSame_trans (s33a2c_calObj hO).1.1 (hJ.2.1.2.2.2.2.2.1.1 _ p0 hu_in hp0V (s33a2c_atlasSame_trans (s33a2c_calObj hObar).1.1 (s33a2c_atlasSame_symm (s33a2c_calObj hObar).1.1 (s33a2c_atlasSame_chart (phiA := Obar.phiY) hS.1.2.1)) hp0S))
            (s33a2c_atlasSame_trans (s33a2c_calObj hO).1.1 hp0I (s33a2c_atlasSame_chart (phiA := O.phiY) hT.1.2.1))).1
        exact div_ne_zero (mul_ne_zero (inv_ne_zero (hJ.2.1.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hu_in hInJ).1)
          (by rw [hBase0]; exact ((s33a2c_modAt0 hO).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R'.P.j (w, 1) (by have h := hT.1.1; rwa [hBase0] at h)).2))
          (((s33a2c_modAt0 hObar).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R'.P.i _ hS.1.1).2)
      have hNut_ne : h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt ≠ 0 :=
        div_ne_zero ((C.flat_iso (J_rev.base 0) ⟨R'.t, R'.target_base⟩).2.1 It zt hzt)
          ((C.flat_iso (J_rev.base 0) ⟨R'.t, R'.target_base⟩).2.1 ((false, false), false) f1CalibratedConePt
            ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hConeO hConeB) hCF_ne) hSourceNe) hNut_ne
    have hEq_both : s * (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
        h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs) =
        1 * (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
        h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs) := by
      rw [← mul_assoc, ← hTargetSc, one_mul]
      have hSc' : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
          hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), by simpa [hEq] using hf_sc⟩⟩) *
          h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs =
          ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R'.contactFactor ![w.1, w.2]) *
          h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
            (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) *
          h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt := by simpa only [hEq] using hEq_sc
      exact hSc'.trans hEq_orig.symm
    have hTgt_ne : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
        h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs ≠ 0 := hEq_orig.symm ▸ hRHS_ne
    exact hs (mul_right_cancel₀ hTgt_ne hEq_both)

/-- Final solution theorem for S3 Helper S3.3a2c. -/
theorem S_h_4c2d_lorentz_family_paired_mod_square_v1_v1
    (hSemi : T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1)
    (hPrinc : T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1)
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hInvSt : T_h_4c2b_invert_chosen_straight_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_paired_mod_square_v1 :=
  ⟨fun C_p0 C_pbar0 Cbar_p Cbar_pbar C_p C_pbar hOp hObarP hOpbar hObarPbar hSwap hJp hJpbar
       hBaseP hBasePbar hQuantP hQuantPbar hCp0_std hCpbar0_std hCp_eq hCpbar_eq hCbarP_flat
       hCbarPbar_flat hCbarP_read hCbarPbar_read hCbarP_idx hCbarPbar_idx hCompP hCompPbar
       hSlitP hSlitPbar hProdWinP hProdWinPbar hZSpec j W_sq hWsq hWsqSub d v hv =>
     s33a2c_part1 hSemi hPrinc hTr hInvSt hB2a C_p0 C_pbar0 Cbar_p Cbar_pbar C_p C_pbar hOp
       hObarP hOpbar hObarPbar hSwap hJp hJpbar hBaseP hBasePbar hQuantP hQuantPbar hCp0_std
       hCpbar0_std hCp_eq hCpbar_eq hCbarP_flat hCbarPbar_flat hCbarP_read hCbarPbar_read
       hCbarP_idx hCbarPbar_idx hCompP hCompPbar hSlitP hSlitPbar hProdWinP hProdWinPbar hZSpec
       j W_sq hWsq hWsqSub d v hv,
   fun Cbar C hO hObar hJ hSwap hQuant hOv hC_std hDsqCov hPairCov hZOp hComp hSlitAll hProdWin
       hhF hModSq =>
     s33a2c_part2 Cbar C hO hObar hJ hSwap hQuant hOv hC_std hDsqCov hPairCov hZOp hComp
       hSlitAll hProdWin hhF (fun i W_sq hW hSub d v hv => by simpa [hSwap i] using hModSq i W_sq hW hSub d v hv)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
