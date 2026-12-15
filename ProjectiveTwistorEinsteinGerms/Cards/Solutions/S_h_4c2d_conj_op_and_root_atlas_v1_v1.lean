module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Compact Primitives, Accessors, Schwarz Reflection, and `opStdModAct` Conjugation -/

section Primitives

private def h4elSwapA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
private def h4elSwapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
private def h4elConjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private def h4elConjNoSwapPt (qt : H3ModPt) : H3ModPt := (![star (qt.1 0), star (qt.1 1)], star qt.2)
private def h4elConjNoSwapForm (f : H3ModForm) : H3ModForm := fun r q t => star (f r ![star (q 0), star (q 1)] (star t))
private abbrev h4elConjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private def h4elConjSwapPhase (q : F1PhasePt) : F1PhasePt := g5ConjPhasePt (h4LinearBasePhase h4elSwapM q)

-- Clean 1-line accessors into `T_h_4b2a_linear_and_sheaf_mod_v1` Clause 5 (prevents `.2` drift):
private abbrev h4el_sheaf_comp (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.1
private abbrev h4el_f1Z_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.1
private abbrev h4el_f1ZProd_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4el_swapA_det : h4elSwapA.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [h4elSwapA]
private lemma h4el_swapM_mul : h4elSwapM * h4elSwapM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h4elSwapM, Matrix.mul_apply, Fin.sum_univ_three]
private lemma h4el_swapM_inv : h4elSwapM⁻¹ = h4elSwapM := Matrix.inv_eq_right_inv h4el_swapM_mul
private lemma h4el_swapM_trans : h4elSwapM.transpose = h4elSwapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h4elSwapM]
private lemma h4el_swapM_block :
    (Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, h4elSwapA 0 0, h4elSwapA 0 1], ![0, h4elSwapA 1 0, h4elSwapA 1 1]]) = h4elSwapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h4elSwapA, h4elSwapM]
private lemma h4el_swapPhase_apply (q : F1PhasePt) :
    h4LinearBasePhase h4elSwapM q = (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := by
  rw [h4LinearBasePhase, h4el_swapM_inv, h4el_swapM_trans]
  refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;>
    simp [h4elSwapM, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
private lemma h4el_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma h4el_conjQ_invol (q : H3ModQ) : h4elConjQ (h4elConjQ q) = q := by funext k; fin_cases k <;> simp [h4elConjQ]
private lemma h4el_conjModPt_invol (pt : (ℂ × ℂ) × ℂ) : h4elConjModPt (h4elConjModPt pt) = pt :=
  Prod.ext (Prod.ext (star_star _) (star_star _)) (star_star _)
private lemma h4el_conjPhase_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (h4el_conjVec_invol q.1) (h4el_conjVec_invol q.2)
private lemma h4el_conjSwapPhase_invol (q : F1PhasePt) : h4elConjSwapPhase (h4elConjSwapPhase q) = q := by
  refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec])
private lemma h4el_conjQuad_invol (x : F1QuadricPt) : conjQuadricPt (conjQuadricPt x) = x := by
  rcases x with ⟨a, b, c, d⟩; simp [conjQuadricPt]
private lemma h4el_conjQuad_dist (y z : F1QuadricPt) : dist (conjQuadricPt y) (conjQuadricPt z) = dist y z := by
  rcases y with ⟨a1, b1, c1, d1⟩; rcases z with ⟨a2, b2, c2, d2⟩
  simp [conjQuadricPt, Prod.dist_eq, Complex.dist_eq, ← map_sub, max_left_comm]
private lemma h4el_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma h4el_sigma_invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext k; simp [LorentzWavePair.sigma]
private lemma h4el_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by funext d y p; simp [f1ZConj, h4el_conjVec_invol]
private lemma h4el_f1ZConj_one : f1ZConj f1ZOne = f1ZOne := by funext d y p; simp [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
private lemma h4el_f1ZConj_add (P Q : F1ZSym) : f1ZConj (f1ZAdd P Q) = f1ZAdd (f1ZConj P) (f1ZConj Q) := by funext d y p; simp [f1ZConj, f1ZAdd]
private lemma h4el_f1ZConj_smul (c : ℂ) (P : F1ZSym) : f1ZConj (f1ZSmul c P) = f1ZSmul (star c) (f1ZConj P) := by funext d y p; simp [f1ZConj, f1ZSmul]
private lemma h4el_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by
  funext d q t; simp [opModSecConj, conjAngular]
private lemma h4el_opModSecConj_add (u v : OpModSec) : opModSecConj (opModAdd u v) = opModAdd (opModSecConj u) (opModSecConj v) := by
  funext d q t; simp [opModSecConj, opModAdd]
private lemma h4el_opModSecConj_smul (c : ℂ) (v : OpModSec) : opModSecConj (opModSmul c v) = opModSmul (star c) (opModSecConj v) := by
  funext d q t; simp [opModSecConj, opModSmul]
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
private lemma h4el_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma h4el_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec} (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) :
    opModEqOn W u w := fun d p hp => (h1 d p hp).trans (h2 d p hp)
private lemma h4el_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4el_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (g5ConjPhasePt q) = conjVec (f1PhaseToContact q) := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, g5ConjPhasePt, conjVec, star_div₀]
private lemma h4el_contactToPhase_conj (y : P9Pt) (t : ℂ) :
    f1ContactToPhase (conjVec y) (star t) = g5ConjPhasePt (f1ContactToPhase y t) := by
  refine Prod.ext ?_ ?_ <;> (funext a; fin_cases a <;> simp [f1ContactToPhase, g5ConjPhasePt, conjVec, star_mul'])
private lemma h4el_contactSymplect_conj (Phi : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) :
    f1ContactSymplect (fun y => conjVec (Phi (conjVec y))) (fun y => star (c (conjVec y))) q =
      g5ConjPhasePt (f1ContactSymplect Phi c (g5ConjPhasePt q)) := by
  simp only [f1ContactSymplect, h4el_phaseToContact_conj]
  have h1 : (star (c (conjVec (f1PhaseToContact q))))⁻¹ * q.2 0 =
      star ((c (conjVec (f1PhaseToContact q)))⁻¹ * (g5ConjPhasePt q).2 0) := by
    simp [g5ConjPhasePt, conjVec, star_mul', star_inv₀]
  rw [h1, h4el_contactToPhase_conj]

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

private lemma h4el_p1p1Coord_conj (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord (σ.2, σ.1) (τ.2, τ.1) q = conjAngular (p1p1Coord σ τ (conjAngular q)) := by
  rcases σ with ⟨a, b⟩; rcases τ with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [p1p1Coord, p1FactorCoord, conjAngular, star_inv₀]

private lemma h4el_conj_domOv {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {a b : ι} {pt : (ℂ × ℂ) × ℂ}
    (hpt : pt ∈ opModDomOv (conjOpTuple O) x a b) :
    h4elConjModPt pt ∈ opModDomOv O (LorentzWavePair.sigma x) a b := by
  have hQ : (conjOpTuple O).Q x ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1 =
      conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) := by
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
  have hC : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q x ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1) a =
      conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) a) := by
    rw [hQ]; simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
  refine ⟨hpt.1, fun h => star_ne_zero.mpr (hpt.2.2.1 h), fun h => star_ne_zero.mpr (hpt.2.1 h),
    by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hpt.2.2.2.1,
    by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hpt.2.2.2.2.1,
    by have h2 := hpt.2.2.2.2.2.1; rw [hC, ← star_star pt.2, h4el_contactToPhase_conj] at h2
       simpa [conjOpTuple, f1ConjPhaseSet, g5ConjPhasePt, h4el_conjVec_invol] using h2,
    by simpa [conjOpTuple, opConjModDom, h4el_p1p1Coord_conj, conjAngular] using hpt.2.2.2.2.2.2⟩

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

private lemma h4el_conj_ovPair {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {W_s W_t : Set ((ℂ × ℂ) × ℂ)} (hOv : OpModOvPair (conjOpTuple O) x i j W_s W_t) :
    OpModOvPair O (LorentzWavePair.sigma x) i j (opConjModDom W_s) (opConjModDom W_t) :=
  ⟨h4el_opConjModDom_open hOv.1, h4el_opConjModDom_conic hOv.2.1,
    fun pt hpt => by simpa [h4elConjModPt, conjAngular] using h4el_conj_domOv (hOv.2.2.1 hpt),
   h4el_opConjModDom_open hOv.2.2.2.1, h4el_opConjModDom_conic hOv.2.2.2.2.1,
    fun pt hpt => by simpa [h4elConjModPt, conjAngular] using h4el_conj_domOv (hOv.2.2.2.2.2.1 hpt),
   fun pt hpt => by simpa [opConjModDom, conjOpTuple, h4el_p1p1Coord_conj, conjAngular] using hOv.2.2.2.2.2.2 (h4elConjModPt pt) hpt⟩

private lemma h4el_antilin_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    (B : F → F) (hB_add : ∀ x y, B (x + y) = B x + B y) (hB_sm : ∀ (c : ℂ) x, B (c • x) = star c • B x) (hB_norm : ∀ x, ‖B x‖ = ‖x‖)
    {f : E → F} {x : E} (hf : DifferentiableAt ℂ f (A x)) :
    ∃ L : E →L[ℂ] F, (∀ v, L v = B (fderiv ℂ f (A x) (A v))) ∧ HasFDerivAt (fun z => B (f (A z))) L x := by
  have hB_sub : ∀ u v, B (u - v) = B u - B v := fun u v => by rw [sub_eq_add_neg, hB_add, ← neg_one_smul ℂ v, hB_sm]; simp [sub_eq_add_neg]
  let Llin : E →ₗ[ℂ] F :=
    { toFun := fun v => B (fderiv ℂ f (A x) (A v)), map_add' := fun u v => by rw [hA_add, map_add, hB_add]
      map_smul' := fun c v => by rw [hA_sm, map_smul, hB_sm, star_star]; rfl }
  let L : E →L[ℂ] F := Llin.mkContinuous ‖fderiv ℂ f (A x)‖ fun v => by
    change ‖B (fderiv ℂ f (A x) (A v))‖ ≤ _; rw [hB_norm]; simpa [hA_norm] using (fderiv ℂ f (A x)).le_opNorm (A v)
  refine ⟨L, fun _ => rfl, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt)) hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  have heq : B (f (A (x + y))) - B (f (A x)) - L y = B (f (A x + A y) - f (A x) - fderiv ℂ f (A x) (A y)) := by
    rw [hB_sub, hB_sub, hA_add]; rfl
  rw [heq, hB_norm]; simpa [hA_norm] using hball (by simpa [dist_zero_right, hA_norm] using hy : dist (A y) 0 < δ)

private lemma h4el_antilin_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    (B : F → F) (hB_add : ∀ x y, B (x + y) = B x + B y) (hB_sm : ∀ (c : ℂ) x, B (c • x) = star c • B x) (hB_norm : ∀ x, ‖B x‖ = ‖x‖)
    {f : E → F} {x : E} (hf : DifferentiableAt ℂ f (A x)) (v : E) :
    fderiv ℂ (fun z => B (f (A z))) x v = B (fderiv ℂ f (A x) (A v)) := by
  obtain ⟨L, hL, hfd⟩ := h4el_antilin_hasFDerivAt A hA_add hA_sm hA_norm B hB_add hB_sm hB_norm hf; rw [hfd.fderiv, hL]

private lemma h4el_schwarz_an_C (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x)
    (hA_norm : ∀ x, ‖A x‖ = ‖x‖) (hA_cont : Continuous A)
    {U : Set E} (hUo : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z => star (f (A z))) (A ⁻¹' U) :=
  hC2a.1.1 E (A ⁻¹' U) (fun z => star (f (A z))) (hUo.preimage hA_cont) fun x hx =>
    let ⟨_, _, hfd⟩ := h4el_antilin_hasFDerivAt A hA_add hA_sm hA_norm star star_add
      (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star (hf (A x) hx).differentiableAt
    hfd.differentiableAt.differentiableWithinAt

private lemma h4el_schwarz_an_pi (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x)
    (hA_norm : ∀ x, ‖A x‖ = ‖x‖) (hA_cont : Continuous A)
    {k : ℕ} {U : Set E} (hUo : IsOpen U) {f : E → Fin k → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z => conjVec (f (A z))) (A ⁻¹' U) :=
  hC2a.1.2.1 E k (A ⁻¹' U) (fun z => conjVec (f (A z))) (hUo.preimage hA_cont) fun x hx =>
    let ⟨_, _, hfd⟩ := h4el_antilin_hasFDerivAt A hA_add hA_sm hA_norm conjVec
      (fun _ _ => by funext i; simp [conjVec]) (fun _ _ => by funext i; simp [conjVec, Pi.smul_apply, smul_eq_mul])
      (fun _ => by simp [Pi.norm_def, conjVec]) (hf (A x) hx).differentiableAt
    hfd.differentiableAt.differentiableWithinAt

private lemma h4el_dirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hOU : IsOpen U) (v : E) :
    ∀ (k : ℕ) {f g : E → ℂ}, Set.EqOn f g U → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) ((fun h z => fderiv ℂ h z v)^[k] g) U
  | 0, _, _, h => h
  | k + 1, _, _, h => fun z hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hz) (h4el_dirD_iter_congr hOU v k h)))

private lemma h4el_dirD_iter_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] f) U
  | 0, _, hf => hf
  | k + 1, _, hf => by
      rw [Function.iterate_succ']
      exact fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h4el_dirD_iter_ana v k hf z hz).fderiv

private lemma h4el_antilin_dirD_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x)
    (hA_norm : ∀ x, ‖A x‖ = ‖x‖) {U V : Set E} (hOU : IsOpen U) (hMap : Set.MapsTo A U V) (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f V →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (f (A z)))) (fun z => star (((fun h z => fderiv ℂ h z (A v))^[k] f) (A z))) U
  | 0, _, _ => fun _ _ => rfl
  | k + 1, _, hf => fun z hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hOU.mem_nhds hz) (h4el_antilin_dirD_iter A hA_add hA_sm hA_norm hOU hMap v k hf)))).trans
        (h4el_antilin_fderiv A hA_add hA_sm hA_norm star star_add (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star
          (h4el_dirD_iter_ana (A v) k hf (A z) (hMap hz)).differentiableAt v)

private lemma h4el_h1RootRelJac_conj (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.2 ≠ τ.2 → q.1 ≠ 0) (h2 : σ.1 ≠ τ.1 → q.2 ≠ 0) :
    h1RootRelJacV1 (σ.2, σ.1) (τ.2, τ.1) q = star (h1RootRelJacV1 σ τ (conjAngular q)) := by
  have hDiff : DifferentiableAt ℂ (p1p1Coord σ τ) (conjAngular q) := by
    have hd1 : DifferentiableAt ℂ (p1FactorCoord σ.1 τ.1) (conjAngular q).1 := by
      show DifferentiableAt ℂ (fun z => p1FactorCoord σ.1 τ.1 z) (conjAngular q).1
      by_cases h : σ.1 = τ.1
      · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableAt_id
      · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableAt_inv (star_ne_zero.mpr (h2 h))
    have hd2 : DifferentiableAt ℂ (p1FactorCoord σ.2 τ.2) (conjAngular q).2 := by
      show DifferentiableAt ℂ (fun z => p1FactorCoord σ.2 τ.2 z) (conjAngular q).2
      by_cases h : σ.2 = τ.2
      · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableAt_id
      · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableAt_inv (star_ne_zero.mpr (h1 h))
    exact (hd1.comp _ differentiableAt_fst).prodMk (hd2.comp _ differentiableAt_snd)
  have hA_add : ∀ x y : ℂ × ℂ, conjAngular (x + y) = conjAngular x + conjAngular y := fun _ _ => by simp [conjAngular]
  have hA_sm : ∀ (c : ℂ) (x : ℂ × ℂ), conjAngular (c • x) = star c • conjAngular x := fun _ _ => by simp [conjAngular, smul_eq_mul]
  have hA_norm : ∀ x : ℂ × ℂ, ‖conjAngular x‖ = ‖x‖ := fun _ => by simp [conjAngular, Prod.norm_def, max_comm]
  have hd10 := h4el_antilin_fderiv conjAngular hA_add hA_sm hA_norm conjAngular hA_add hA_sm hA_norm hDiff (1, 0)
  have hd01 := h4el_antilin_fderiv conjAngular hA_add hA_sm hA_norm conjAngular hA_add hA_sm hA_norm hDiff (0, 1)
  have hc10 : conjAngular (1, 0) = (0, 1) := by simp [conjAngular]
  have hc01 : conjAngular (0, 1) = (1, 0) := by simp [conjAngular]
  rw [hc10] at hd10; rw [hc01] at hd01
  unfold h1RootRelJacV1; dsimp only; rw [funext (h4el_p1p1Coord_conj σ τ), hd10, hd01]
  simp only [conjAngular, star_sub, star_mul']; ring

/-- Conjugating `opStdModAct` by `opModSecConj` equals swapping + conjugating the symbol. -/
private lemma h4el_opStdModAct_conj (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {rZ rTheta : ℝ} (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTheta)
    {m d : ℤ} {P : F1ZSym} {v : OpModSec}
    (hP : f1ZIsAnalytic m (h3Tube V rZ rTheta) P)
    (hv : opModIsAnalytic d (h1SymbolCone (h4elConjQ ⁻¹' V)) v) :
    opModEqOn (h1SymbolCone (h4elConjQ ⁻¹' V))
      (opModSecConj (opStdModAct m d P (opModSecConj v)))
      (opStdModAct m d (h4LinearBaseOp h4elSwapM (f1ZConj P)) v) := by
  let Vbar : Set H3ModQ := h4elConjQ ⁻¹' V
  let V0 : Set H3ModQ := (fun q : H3ModQ => ![star (q 0), star (q 1)]) ⁻¹' V
  have hV0o : IsOpen V0 := hVo.preimage (continuous_pi fun k => by fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _))
  have hVbo : IsOpen Vbar := hVo.preimage h4el_cont_conjQ
  have hTubeV0_open : IsOpen (h3Tube V0 rZ rTheta) := h4el_tube_open hV0o
  have hMapTube : Set.MapsTo g5ConjPhasePt (h3Tube V0 rZ rTheta) (h3Tube V rZ rTheta) := fun q ⟨hp0, hV, h0, h1, h2⟩ =>
    ⟨by simpa [g5ConjPhasePt, conjVec] using hp0, by change (![star (q.1 1), star (q.1 2)] : H3ModQ) ∈ V; simpa [V0, h3BaseQ, g1BaseQ] using hV,
     by simpa [g5ConjPhasePt, conjVec] using h0, by simpa [g5ConjPhasePt, conjVec, star_div₀] using h1,
     by simpa [g5ConjPhasePt, conjVec, star_div₀] using h2⟩
  have hConeV0_open : IsOpen (h3ConeDom V0) := (hV0o.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hMapCone : Set.MapsTo h4elConjNoSwapPt (h3ConeDom V0) (h3ConeDom V) := fun _ ⟨hq, ht⟩ => ⟨hq, star_ne_zero.mpr ht⟩
  have hA_ph : (∀ x y : F1PhasePt, g5ConjPhasePt (x + y) = g5ConjPhasePt x + g5ConjPhasePt y) ∧
      (∀ (c : ℂ) (x : F1PhasePt), g5ConjPhasePt (c • x) = star c • g5ConjPhasePt x) ∧ (∀ x : F1PhasePt, ‖g5ConjPhasePt x‖ = ‖x‖) :=
    ⟨fun _ _ => Prod.ext (funext fun _ => by simp [g5ConjPhasePt, conjVec]) (funext fun _ => by simp [g5ConjPhasePt, conjVec]),
     fun _ _ => Prod.ext (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
       (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul]),
     fun _ => by simp [g5ConjPhasePt, Prod.norm_def, Pi.norm_def, conjVec]⟩
  have hA_m : (∀ x y : H3ModPt, h4elConjNoSwapPt (x + y) = h4elConjNoSwapPt x + h4elConjNoSwapPt y) ∧
      (∀ (c : ℂ) (x : H3ModPt), h4elConjNoSwapPt (c • x) = star c • h4elConjNoSwapPt x) ∧ (∀ x : H3ModPt, ‖h4elConjNoSwapPt x‖ = ‖x‖) :=
    ⟨fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [h4elConjNoSwapPt]) (star_add _ _),
     fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [h4elConjNoSwapPt, Pi.smul_apply, smul_eq_mul]) (by simp [h4elConjNoSwapPt, smul_eq_mul]),
     fun _ => by simp [h4elConjNoSwapPt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]⟩
  have hConjNoSwap : ∀ (f : H3ModForm), h3ModIsAnalytic d (h3ConeDom V) f →
      h3ModEqOn (h3ConeDom V0) (h4elConjNoSwapForm (h3Act m P f)) (h3Act m (f1ZConj P) (h4elConjNoSwapForm f)) := by
    intro f hf
    have hWeylCongr : ∀ (k : ℕ) {g1 g2 : H3ModPt → ℂ}, Set.EqOn g1 g2 (h3ConeDom V0) →
        Set.EqOn (g1WeylZ^[k] g1) (g1WeylZ^[k] g2) (h3ConeDom V0) := fun k => by
      induction k with
      | zero => intro _ _ h; exact h
      | succ k ih =>
          intro g1 g2 h qt hqt; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hfd := congrArg (fun L : H3ModPt →L[ℂ] ℂ => L (0, 1))
            (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hConeV0_open.mem_nhds hqt) (ih h)))
          change -(fderiv ℂ (g1WeylZ^[k] g1) qt (0, 1)) + 1 / (2 * qt.2) * (g1WeylZ^[k] g1 qt) = _
          rw [hfd, ih h hqt]; rfl
    have hWeylAna : ∀ (k : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g (h3ConeDom V) → AnalyticOnNhd ℂ (g1WeylZ^[k] g) (h3ConeDom V) := fun k => by
      induction k with
      | zero => intro _ hg; exact hg
      | succ k ih =>
          intro g hg; rw [Function.iterate_succ']
          exact fun qt hqt => (((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : H3ModPt)).analyticAt _).comp
            (ih hg qt hqt).fderiv).neg.add ((analyticAt_const.div (analyticAt_const.mul analyticAt_snd)
              (mul_ne_zero (by norm_num) hqt.2)).mul (ih hg qt hqt))
    have hWeylConj : ∀ (k : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g (h3ConeDom V) →
        Set.EqOn (g1WeylZ^[k] (fun z => star (g (h4elConjNoSwapPt z)))) (fun z => star ((g1WeylZ^[k] g) (h4elConjNoSwapPt z))) (h3ConeDom V0) := fun k => by
      induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ih =>
          intro g hg qt hqt; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hvt : h4elConjNoSwapPt (0, 1) = (0, 1) := by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4elConjNoSwapPt]
          have hdt := h4el_antilin_fderiv h4elConjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2 star star_add
            (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star (hWeylAna k hg (h4elConjNoSwapPt qt) (hMapCone hqt)).differentiableAt (0, 1)
          rw [hvt] at hdt
          exact (hWeylCongr 1 (ih hg) hqt).trans (by
            change -(fderiv ℂ _ qt (0, 1)) + 1 / (2 * qt.2) * star _ = star (-(fderiv ℂ _ _ (0, 1)) + 1 / (2 * (h4elConjNoSwapPt qt).2) * _)
            rw [hdt]; simp [h4elConjNoSwapPt])
    have hIterQConj : ∀ (b0 b1 : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g (h3ConeDom V) →
        Set.EqOn (g1ModIterQ ![b0, b1] (fun z => star (g (h4elConjNoSwapPt z))))
          (fun z => star (g1ModIterQ ![b0, b1] g (h4elConjNoSwapPt z))) (h3ConeDom V0) := fun b0 b1 g hg qt hqt => by
      have hv0 : h4elConjNoSwapPt (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4elConjNoSwapPt]
      have hv1 : h4elConjNoSwapPt (Pi.single 1 1, 0) = (Pi.single 1 1, 0) := by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4elConjNoSwapPt]
      unfold g1ModIterQ; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := h4el_antilin_dirD_iter h4elConjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2 hConeV0_open hMapCone (Pi.single 0 1, 0) b0 hg
      rw [hv0] at h0
      have h1b := h4el_antilin_dirD_iter h4elConjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2 hConeV0_open hMapCone (Pi.single 1 1, 0) b1
        (h4el_dirD_iter_ana (Pi.single 0 1, 0) b0 hg) hqt
      rw [hv1] at h1b
      exact (h4el_dirD_iter_congr hConeV0_open (Pi.single 1 1, 0) b1 h0 hqt).trans h1b
    have hTayConj : ∀ (l h b0 b1 : ℕ) (q : H3ModQ), q ∈ V0 →
        g1SymTaylorCoeff m (f1ZConj P) l h ![b0, b1] q = star (g1SymTaylorCoeff m P l h ![b0, b1] ![star (q 0), star (q 1)]) := fun l h b0 b1 q hq => by
      have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ h3Tube V0 rZ rTheta :=
        ⟨one_ne_zero, by have heq : (![q 0, q 1] : H3ModQ) = q := by funext k; fin_cases k <;> rfl
                         simpa [h3BaseQ, heq] using hq, by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
      have hP_f := (hP.2.2.2.1 l).1
      have hvc0 : g5ConjPhasePt (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
      have hvc1 : g5ConjPhasePt (0, Pi.single 1 1) = (0, Pi.single 1 1) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
      have hvc2 : g5ConjPhasePt (0, Pi.single 2 1) = (0, Pi.single 2 1) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
      have hc1 := h4el_antilin_dirD_iter g5ConjPhasePt hA_ph.1 hA_ph.2.1 hA_ph.2.2 hTubeV0_open hMapTube (0, Pi.single 2 1) b1 hP_f
      rw [hvc2] at hc1
      have hc1a := h4el_dirD_iter_ana (0, Pi.single 2 1) b1 hP_f
      have hc2 : Set.EqOn ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
          (fun z => star (((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z))) (h3Tube V0 rZ rTheta) := fun z hz =>
        (h4el_dirD_iter_congr hTubeV0_open (0, Pi.single 1 1) b0 hc1 hz).trans (by
          have h' := h4el_antilin_dirD_iter g5ConjPhasePt hA_ph.1 hA_ph.2.1 hA_ph.2.2 hTubeV0_open hMapTube (0, Pi.single 1 1) b0 hc1a hz
          rw [hvc1] at h'; exact h')
      have hc3b : ((f1DY 0)^[h] (fun z => star (((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z))))
          (![0, q 0, q 1], ![1, 0, 0]) =
          star (((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ)))))) (![0, star (q 0), star (q 1)], ![1, 0, 0])) := by
        have hpe : g5ConjPhasePt (![0, q 0, q 1], ![1, 0, 0]) = (![0, star (q 0), star (q 1)], ![1, 0, 0]) := by
          apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
        rw [← hpe]; have h' := h4el_antilin_dirD_iter g5ConjPhasePt hA_ph.1 hA_ph.2.1 hA_ph.2.2 hTubeV0_open hMapTube
          (Pi.single 0 1, 0) h (h4el_dirD_iter_ana (0, Pi.single 1 1) b0 hc1a) hpt
        rw [hvc0] at h'; exact h'
      unfold g1SymTaylorCoeff; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_inv₀, star_natCast]
      change _ * ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))) (![0, q 0, q 1], ![1, 0, 0]) = _
      have hStep : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))) (![0, q 0, q 1], ![1, 0, 0]) =
          star (((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ)))))) (![0, star (q 0), star (q 1)], ![1, 0, 0])) :=
        (h4el_dirD_iter_congr hTubeV0_open (Pi.single 0 1, 0) h hc2 hpt).trans hc3b
      rw [hStep]
    intro r qt hqt
    change star (g1Act m P f r (h4elConjNoSwapPt qt).1 (h4elConjNoSwapPt qt).2) = g1Act m (f1ZConj P) (h4elConjNoSwapForm f) r qt.1 qt.2
    unfold g1Act; simp only [star_sum]
    refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
    rw [star_mul', show (h4elConjNoSwapPt qt).1 = ![star (qt.1 0), star (qt.1 1)] from rfl, ← hTayConj l h b0 _ qt.1 hqt.1]
    congr 1; set s : ℤ := m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)
    have hf_r0 := (hf.2.2.2.1 r0).1
    have hIn_ana : AnalyticOnNhd ℂ (fun x : H3ModPt => x.2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x) (h3ConeDom V) :=
      fun x hx => (analyticAt_snd.zpow hx.2).mul (h4el_dirD_iter_ana (Pi.single 1 1, 0) _ (h4el_dirD_iter_ana (Pi.single 0 1, 0) b0 hf_r0) x hx)
    have hIn_eq : Set.EqOn (fun x : H3ModPt => x.2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece (h4elConjNoSwapForm f) r0) x)
        (fun x : H3ModPt => star ((h4elConjNoSwapPt x).2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) (h4elConjNoSwapPt x))) (h3ConeDom V0) :=
      fun x hx => by
        dsimp only
        have hIter := hIterQConj b0 (r - r0 - l - h - b0) hf_r0 hx
        change x.2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0] (fun z => star (h3ModPiece f r0 (h4elConjNoSwapPt z))) x =
          star ((h4elConjNoSwapPt x).2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece f r0) (h4elConjNoSwapPt x))
        rw [hIter]; simp [h4elConjNoSwapPt, star_mul', star_zpow₀]
    exact ((hWeylCongr h hIn_eq hqt).trans (hWeylConj h hIn_ana hqt)).symm
  have hLinear := (hB2a.1.1 h4elSwapA 1 1 h4el_swapA_det one_ne_zero one_ne_zero).2 V0 Vbar rZ rTheta rZ rTheta hV0o hVbo hrZ hrTh hrZ hrTh
    (fun q hq => by
      have heq : h4elSwapA.mulVec q = ![q 1, q 0] := by funext i; fin_cases i <;> simp [h4elSwapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change h4elSwapA.mulVec q ∈ V0; rw [heq]; simpa [V0, Vbar, h4elConjQ] using hq)
    (fun q ⟨hp0, hqV, h0, h1, h2⟩ => by rw [h4el_swapM_block, h4el_swapPhase_apply]; exact ⟨hp0, by simpa [V0, Vbar, h4elConjQ, h3BaseQ] using hqV, h0, h2, h1⟩)
  have hPconj : f1ZIsAnalytic m (h3Tube V0 rZ rTheta) (f1ZConj P) :=
    h4el_f1Z_mono hB2a m _ (h3Tube V0 rZ rTheta) (f1ZConj P) hTubeV0_open h4el_tube_conic (fun _ hq => hMapTube hq) (hC2a.2.1.1 m _ P hP)
  have hvC_an : opModIsAnalytic d (h1SymbolCone V) (opModSecConj v) := by
    have heq : opConjModDom (h1SymbolCone Vbar) = h1SymbolCone V := by ext ⟨q, t⟩; simp [opConjModDom, h1SymbolCone, Vbar, conjAngular, h4elConjQ]
    simpa [Vbar, heq] using hTr.1.2.2.1 d (h1SymbolCone Vbar) v hv
  have hvC_h3 : h3ModIsAnalytic d (h3ConeDom V) (opModToH3Form d (opModSecConj v)) := by
    have hset : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
      ext qt
      have heq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
      show (![qt.1 0, qt.1 1] : H3ModQ) ∈ V ∧ qt.2 ≠ 0 ↔ qt.1 ∈ V ∧ qt.2 ≠ 0
      rw [heq]
    rw [← hset]; exact hvC_an.2
  have hvConj_h3 : h3ModIsAnalytic d (h3ConeDom V0) (h4elConjNoSwapForm (opModToH3Form d (opModSecConj v))) := by
    have hV0cone : h3ConeDom V0 = h4elConjNoSwapPt ⁻¹' h3ConeDom V := by ext qt; simp [h3ConeDom, V0, h4elConjNoSwapPt]
    have hA_m_cont : Continuous h4elConjNoSwapPt :=
      (continuous_pi fun k : Fin 2 => by
        fin_cases k
        · exact Complex.continuous_conj.comp ((continuous_apply (0 : Fin 2)).comp (continuous_fst : Continuous (Prod.fst : H3ModPt → _)))
        · exact Complex.continuous_conj.comp ((continuous_apply (1 : Fin 2)).comp (continuous_fst : Continuous (Prod.fst : H3ModPt → _)))).prodMk
        (Complex.continuous_conj.comp continuous_snd)
    refine ⟨hConeV0_open, fun _ hqt _ hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ hqt => hqt.2,
      fun r => ⟨by rw [hV0cone]; exact h4el_schwarz_an_C hC2a h4elConjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2 hA_m_cont hvC_h3.1 (hvC_h3.2.2.2.1 r).1,
        fun qt hqt c hc => by
          simpa [h3ModPiece, h4elConjNoSwapForm, h4elConjNoSwapPt, star_mul', star_zpow₀] using
            congrArg star ((hvC_h3.2.2.2.1 r).2 (h4elConjNoSwapPt qt) (hMapCone hqt) (star c) (star_ne_zero.mpr hc))⟩,
      fun K hKc hKV0 => by
        obtain ⟨M, A, hM, hA, hG⟩ := hvC_h3.2.2.2.2 (h4elConjNoSwapPt '' K) (hKc.image hA_m_cont) (Set.image_subset_iff.mpr fun _ hz => hMapCone (hKV0 hz))
        exact ⟨M, A, hM, hA, fun r qt hqt => by simpa [h4elConjNoSwapForm, h4elConjNoSwapPt] using hG r _ ⟨qt, hqt, rfl⟩⟩⟩
  have hv_pull : h4LinearModPull h4elSwapA 1 1 (h4elConjNoSwapForm (opModToH3Form d (opModSecConj v))) = opModToH3Form d v := by
    funext r q t
    have hAq : h4elSwapA.mulVec q = ![q 1, q 0] := by funext k; fin_cases k <;> simp [h4elSwapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [h4LinearModPull, h4elConjNoSwapForm, opModToH3Form, opModSecConj, conjAngular, hAq]
  have hActEq := hLinear.2 m d (f1ZConj P) _ hPconj hvConj_h3
  rw [hv_pull, h4el_swapM_block] at hActEq
  have hNS := hConjNoSwap _ hvC_h3
  intro k ⟨q, t⟩ hqt
  have hAq : h4elSwapA.mulVec ![q.1, q.2] = ![q.2, q.1] := by funext i; fin_cases i <;> simp [h4elSwapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hk : k ≤ m + d
  · set r : ℕ := (m + d - k).toNat
    have h1 : h3Act m (f1ZConj P) (h4elConjNoSwapForm (opModToH3Form d (opModSecConj v))) r ![q.2, q.1] t =
        h3Act m (h4LinearBaseOp h4elSwapM (f1ZConj P)) (opModToH3Form d v) r ![q.1, q.2] t := by
      simpa [h4LinearModPull, hAq] using hActEq r (![q.1, q.2], t) ⟨hqt.1, hqt.2⟩
    change star (opModOfH3Form (m + d) (h3Act m P (opModToH3Form d (opModSecConj v))) k (conjAngular q) (star t)) =
        opModOfH3Form (m + d) (h3Act m (h4LinearBaseOp h4elSwapM (f1ZConj P)) (opModToH3Form d v)) k q t
    simp only [opModOfH3Form, hk, ↓reduceIte, conjAngular]
    have hNS' : star (h3Act m P (opModToH3Form d (opModSecConj v)) r ![star q.2, star q.1] (star t)) =
        h3Act m (f1ZConj P) (h4elConjNoSwapForm (opModToH3Form d (opModSecConj v))) r ![q.2, q.1] t :=
      hNS r (![q.2, q.1], t) ⟨by simpa [V0, Vbar, h4elConjQ] using hqt.1, hqt.2⟩
    exact hNS'.trans h1
  · simp [opModSecConj, opStdModAct, opModOfH3Form, hk]

private lemma h4el_conjCLM_apply {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) (w : Fin n → ℂ) :
    conjCLM L w = star (L (conjVec w)) := by
  have hDec : conjVec w = ∑ k : Fin n, star (w k) • Pi.single k (1 : ℂ) := by
    ext j; simp [conjVec, Finset.sum_apply, Pi.single_apply]
  rw [hDec, map_sum]; simp [conjCLM, map_smul, smul_eq_mul, star_sum, star_mul', mul_comm]

end Primitives

/-! ### 2. Antilinear Conjugation Functor on `IsIndependentOperatorObjectV2` & Root Atlases -/

section ConjugationFunctor

private lemma h4el_conjOpTuple_struct (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    let Obar := conjOpTuple O
    f1IsStructuredQuantization Obar.UOp Obar.OOp Obar.O3Op Obar.O4Op Obar.phiOp Obar.COp
      (opClassicalSymbolMap Obar.phiY Obar.cY) ∧
    (∀ i j, f1IsSheafLocalOpMap (Obar.UOp j) (Obar.OOp i j) (Obar.phiOp i j)
      (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j))) := by
  intro Obar
  have hPhConj : ∀ i j q, f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q =
      g5ConjPhasePt (f1ContactSymplect (O.phiY i j) (O.cY i j) (g5ConjPhasePt q)) :=
    fun i j q => h4el_contactSymplect_conj (O.phiY i j) (O.cY i j) q
  have hSheafPhi : ∀ i j, f1IsSheafLocalOpMap (Obar.UOp j) (Obar.OOp i j) (Obar.phiOp i j)
      (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j)) := fun i j => by
    have h := hC2a.2.1.2.2.2.2 (O.UOp j) (O.OOp i j) (O.phiOp i j) (f1ContactSymplect (O.phiY i j) (O.cY i j)) (hO.2.1 i j)
    have hEq : (fun q : F1PhasePt => (conjVec (f1ContactSymplect (O.phiY i j) (O.cY i j) (conjVec q.1, conjVec q.2)).1,
        conjVec (f1ContactSymplect (O.phiY i j) (O.cY i j) (conjVec q.1, conjVec q.2)).2)) =
        f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) := funext fun q => (hPhConj i j q).symm
    rwa [hEq] at h
  have hLocConj : ∀ (D_s D_t : Set F1PhasePt) (phiOp : F1ZSym → F1ZSym) (PhiPh : F1PhasePt → F1PhasePt),
      f1IsLocalOpMap D_s D_t phiOp (fun f q => f (PhiPh q)) →
      f1IsLocalOpMap (f1ConjPhaseSet D_s) (f1ConjPhaseSet D_t) (fun P => f1ZConj (phiOp (f1ZConj P)))
        (fun f q => f (g5ConjPhasePt (PhiPh (g5ConjPhasePt q)))) := fun D_s D_t phiOp PhiPh hL =>
    ⟨fun _ _ h => h4el_f1ZConj_eqOn (hL.1 _ _ (by simpa [h4el_conjPhaseSet_invol] using h4el_f1ZConj_eqOn h)),
      fun d q hq => by
        change star (phiOp (f1ZConj f1ZOne) d (g5ConjPhasePt q).1 (g5ConjPhasePt q).2) = f1ZOne d q.1 q.2
        rw [h4el_f1ZConj_one, hL.2.1 d (g5ConjPhasePt q) hq]; simp [f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp,
      fun P1 P2 d q hq => by
        change star (phiOp (f1ZConj (f1ZAdd P1 P2)) d (g5ConjPhasePt q).1 (g5ConjPhasePt q).2) =
          star (phiOp (f1ZConj P1) d (g5ConjPhasePt q).1 (g5ConjPhasePt q).2) + star (phiOp (f1ZConj P2) d (g5ConjPhasePt q).1 (g5ConjPhasePt q).2)
        rw [h4el_f1ZConj_add, ← star_add]; exact congrArg star (hL.2.2.1 (f1ZConj P1) (f1ZConj P2) d (g5ConjPhasePt q) hq),
      fun c P d q hq => by
        change star (phiOp (f1ZConj (f1ZSmul c P)) d (g5ConjPhasePt q).1 (g5ConjPhasePt q).2) =
          c * star (phiOp (f1ZConj P) d (g5ConjPhasePt q).1 (g5ConjPhasePt q).2)
        rw [h4el_f1ZConj_smul, hL.2.2.2.1 (star c) (f1ZConj P) d (g5ConjPhasePt q) hq]; simp [f1ZSmul],
      fun m P hP => by
        have hP' : f1ZIsAnalytic m D_s (f1ZConj P) := by simpa [h4el_conjPhaseSet_invol] using hC2a.2.1.1 m _ P hP
        have hM := hL.2.2.2.2.1 m _ hP'
        exact ⟨hC2a.2.1.1 m D_t _ hM.1, fun q hq => by
          simpa [f1ZConj, f1Principal, g5ConjPhasePt, h4el_conjVec_invol] using congrArg star (hM.2 (g5ConjPhasePt q) hq)⟩,
      fun m n P Q hP hQ => by
        have hP' : f1ZIsAnalytic m D_s (f1ZConj P) := by simpa [h4el_conjPhaseSet_invol] using hC2a.2.1.1 m _ P hP
        have hQ' : f1ZIsAnalytic n D_s (f1ZConj Q) := by simpa [h4el_conjPhaseSet_invol] using hC2a.2.1.1 n _ Q hQ
        exact h4el_eqOn_trans (h4el_f1ZConj_eqOn (hL.1 _ _ (by simpa [h4el_conjPhaseSet_invol] using hC2a.2.1.2.2.1 _ m n P Q hP hQ)))
          (h4el_eqOn_trans (h4el_f1ZConj_eqOn (hL.2.2.2.2.2.1 m n _ _ hP' hQ'))
            (hC2a.2.1.2.2.1 D_t m n _ _ (hL.2.2.2.2.1 m _ hP').1 (hL.2.2.2.2.1 n _ hQ').1)),
      fun m P hP => by
        have hP' : f1ZIsAnalytic m D_s (f1ZConj P) := by simpa [h4el_conjPhaseSet_invol] using hC2a.2.1.1 m _ P hP
        exact h4el_eqOn_trans (h4el_f1ZConj_eqOn (hL.1 _ _ (by simpa [h4el_conjPhaseSet_invol] using hC2a.2.1.2.2.2.1 _ m P hP)))
          (h4el_eqOn_trans (h4el_f1ZConj_eqOn (hL.2.2.2.2.2.2 m _ hP')) (hC2a.2.1.2.2.2.1 D_t m _ (hL.2.2.2.2.1 m _ hP').1))⟩
  have hSymConj : ∀ i j, (fun f q => f (g5ConjPhasePt (f1ContactSymplect (O.phiY i j) (O.cY i j) (g5ConjPhasePt q)))) =
      opClassicalSymbolMap Obar.phiY Obar.cY i j := fun i j => funext fun f => funext fun q => congrArg f (hPhConj i j q).symm
  refine ⟨⟨fun i => ⟨h4el_conjPhaseSet_open (hO.1.1 i).1, h4el_conjPhaseSet_conic (hO.1.1 i).2⟩,
      fun i j => ⟨h4el_conjPhaseSet_open (hO.1.2.1 i j).1, h4el_conjPhaseSet_conic (hO.1.2.1 i j).2.1, fun _ h => (hO.1.2.1 i j).2.2 h⟩,
      fun i j k => ⟨h4el_conjPhaseSet_open (hO.1.2.2.1 i j k).1, h4el_conjPhaseSet_conic (hO.1.2.2.1 i j k).2.1,
        fun _ h => (hO.1.2.2.1 i j k).2.2.1 h, fun _ h => (hO.1.2.2.1 i j k).2.2.2 h⟩,
      fun i j k l => ⟨h4el_conjPhaseSet_open (hO.1.2.2.2.1 i j k l).1, h4el_conjPhaseSet_conic (hO.1.2.2.2.1 i j k l).2.1,
        fun _ h => (hO.1.2.2.2.1 i j k l).2.2.1 h, fun _ h => (hO.1.2.2.2.1 i j k l).2.2.2.1 h, fun _ h => (hO.1.2.2.2.1 i j k l).2.2.2.2 h⟩,
      fun i j => hSymConj i j ▸ hLocConj _ _ _ _ (hO.1.2.2.2.2.1 i j),
      fun i j k => hSymConj i j ▸ hLocConj _ _ _ _ (hO.1.2.2.2.2.2.1 i j k),
      fun i j k l => hSymConj i j ▸ hLocConj _ _ _ _ (hO.1.2.2.2.2.2.2.1 i j k l),
      fun i j k => hTr.1.1 _ _ (hO.1.2.2.2.2.2.2.2.1 i j k),
      fun i j k m P hP => by
        have hP' : f1ZIsAnalytic m (O.UOp k) (f1ZConj P) := by simpa [Obar, conjOpTuple, h4el_conjPhaseSet_invol] using hC2a.2.1.1 m _ P hP
        have hPik3 := h4el_f1Z_mono hB2a m _ _ _ (hO.1.2.2.1 i j k).1 (hO.1.2.2.1 i j k).2.1 (hO.1.2.2.1 i j k).2.2.2 ((hO.1.2.2.2.2.1 i k).2.2.2.2.1 m _ hP').1
        simpa only [Obar, conjOpTuple, h4el_f1ZConj_invol, g5Ad] using
          h4el_eqOn_trans (h4el_f1ZConj_eqOn (hO.1.2.2.2.2.2.2.2.2.1 i j k m _ hP')) (hTr.1.2.1 _ m (O.COp i j k) _ (hO.1.2.2.2.2.2.2.2.1 i j k).1 hPik3),
      fun i j k l => by
        have hO4 := hO.1.2.2.2.1 i j k l
        have hCijk := h4el_f1Z_mono hB2a 0 _ _ _ hO4.1 hO4.2.1 hO4.2.2.1 (hO.1.2.2.2.2.2.2.2.1 i j k).1
        have hCikl := h4el_f1Z_mono hB2a 0 _ _ _ hO4.1 hO4.2.1 hO4.2.2.2.1 (hO.1.2.2.2.2.2.2.2.1 i k l).1
        have hCijl := h4el_f1Z_mono hB2a 0 _ _ _ hO4.1 hO4.2.1 hO4.2.2.2.2 (hO.1.2.2.2.2.2.2.2.1 i j l).1
        have hPjk := ((hO.1.2.2.2.2.2.2.1 i j k l).2.2.2.2.1 0 _ (hO.1.2.2.2.2.2.2.2.1 j k l).1).1
        simpa only [Obar, conjOpTuple, h4el_f1ZConj_invol] using h4el_eqOn_trans (h4el_eqOn_symm (hC2a.2.1.2.2.1 _ 0 0 _ _ hCijk hCikl))
          (h4el_eqOn_trans (h4el_f1ZConj_eqOn (hO.1.2.2.2.2.2.2.2.2.2 i j k l)) (hC2a.2.1.2.2.1 _ 0 0 _ _ hPjk hCijl))⟩,
    hSheafPhi⟩

private lemma h4el_conjOpTuple_modAt (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSx : OpIsLocallyStandardModuleAtV2 O (LorentzWavePair.sigma x)) :
    OpIsLocallyStandardModuleAtV2 (conjOpTuple O) x := by
  let Obar := conjOpTuple O
  have hPhConj : ∀ i j q, f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q =
      g5ConjPhasePt (f1ContactSymplect (O.phiY i j) (O.cY i j) (g5ConjPhasePt q)) :=
    fun i j q => h4el_contactSymplect_conj (O.phiY i j) (O.cY i j) q
  refine ⟨fun i => ⟨h4el_opConjModDom_open (hSx.1 i).1, h4el_opConjModDom_conic (hSx.1 i).2⟩,
    fun i q t => by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, opConjModDom, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hSx.2.1 i (conjAngular q) (star t),
    fun i pt hpt => by
      have hC : atlasCoord Obar.phiY (Obar.Q x (Obar.modPatch i).1 (Obar.modPatch i).2 pt.1) i =
          conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i) := by
        simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
      change g5ConjPhasePt (f1ContactToPhase _ pt.2) ∈ O.UOp i
      rw [hC, ← star_star pt.2, h4el_contactToPhase_conj, h4el_conjPhase_invol]; exact hSx.2.2.1 i (h4elConjModPt pt) hpt,
    fun ab1 ab2 q => by
      obtain ⟨i, h1, h2, h3⟩ := hSx.2.2.2.1 ab2 ab1 (conjAngular q)
      have hEq : p1p1Coord (ab1, ab2) (Obar.modPatch i) q = conjAngular (p1p1Coord (ab2, ab1) (O.modPatch i) (conjAngular q)) := by
        simpa [Obar, conjOpTuple, conjAngular] using h4el_p1p1Coord_conj (ab2, ab1) (O.modPatch i) q
      exact ⟨i, fun h => star_ne_zero.mp (h2 h), fun h => star_ne_zero.mp (h1 h),
        by rw [hEq]; simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, conjAngular, h4el_conjVec_invol] using h3⟩,
    fun i U W' m d P1 P2 m1 m2 hL hP1 hP2 hm1 hm2 hPe hme => by
      simpa [Obar, conjOpTuple, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn
        (hSx.2.2.2.2.1 i _ _ m d _ _ _ _ (h4el_conj_lift hL) (hC2a.2.1.1 m _ _ hP1) (hC2a.2.1.1 m _ _ hP2)
          (hTr.1.2.2.1 d _ _ hm1) (hTr.1.2.2.1 d _ _ hm2) (h4el_f1ZConj_eqOn hPe) (h4el_opModSecConj_eqOn hme)),
    fun i U W' m d P v hL hP hv => by
      simpa [Obar, conjOpTuple, h4el_opConjModDom_invol] using hTr.1.2.2.1 (m + d) _ _
        (hSx.2.2.2.2.2.1 i _ _ m d _ _ (h4el_conj_lift hL) (hC2a.2.1.1 m _ _ hP) (hTr.1.2.2.1 d _ _ hv)),
    fun i U W' d v hL hv => by
      simpa [Obar, conjOpTuple, h4el_f1ZConj_one, h4el_opModSecConj_invol, h4el_opConjModDom_invol] using
        h4el_opModSecConj_eqOn (hSx.2.2.2.2.2.2.1 i _ _ d _ (h4el_conj_lift hL) (hTr.1.2.2.1 d _ _ hv)),
    fun i U W' m1 m2 d P Q v hL hP hQ hv => by
      have hL' := h4el_conj_lift hL; have hP' := hC2a.2.1.1 m1 _ _ hP; have hQ' := hC2a.2.1.1 m2 _ _ hQ; have hv' := hTr.1.2.2.1 d _ _ hv
      have h1 := hSx.2.2.2.2.1 i _ _ (m1 + m2) d _ _ _ _ hL'
        (hC2a.2.1.1 (m1 + m2) _ _ (h4el_f1ZProd_an hB2a m1 m2 _ _ _ hP hQ)) (h4el_f1ZProd_an hB2a m1 m2 _ _ _ hP' hQ')
        hv' hv' (hC2a.2.1.2.2.1 _ m1 m2 _ _ hP hQ) (h4el_modEq_refl _)
      simpa [Obar, conjOpTuple, h4el_opModSecConj_invol, h4el_opConjModDom_invol] using
        h4el_opModSecConj_eqOn (h4el_modEq_trans h1 (hSx.2.2.2.2.2.2.2.1 i _ _ m1 m2 d _ _ _ hL' hP' hQ' hv')),
    fun i U W' m d P1 P2 v hL hP1 hP2 hv k ⟨q, t⟩ hqt => by
      simpa [Obar, conjOpTuple, opModSecConj, opModAdd, h4el_f1ZConj_add] using congrArg star
        (hSx.2.2.2.2.2.2.2.2.1 i _ _ m d _ _ _ (h4el_conj_lift hL) (hC2a.2.1.1 m _ _ hP1) (hC2a.2.1.1 m _ _ hP2) (hTr.1.2.2.1 d _ _ hv) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
    fun i U W' m d c P v hL hP hv k ⟨q, t⟩ hqt => by
      simpa [Obar, conjOpTuple, opModSecConj, opModSmul, h4el_f1ZConj_smul] using congrArg star
        (hSx.2.2.2.2.2.2.2.2.2.1 i _ _ m d (star c) _ _ (h4el_conj_lift hL) (hC2a.2.1.1 m _ _ hP) (hTr.1.2.2.1 d _ _ hv) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
    fun i U W' m d P m1 m2 hL hP hm1 hm2 k ⟨q, t⟩ hqt => by
      simpa [Obar, conjOpTuple, opModSecConj, opModAdd, h4el_opModSecConj_add] using congrArg star
        (hSx.2.2.2.2.2.2.2.2.2.2.1 i _ _ m d _ _ _ (h4el_conj_lift hL) (hC2a.2.1.1 m _ _ hP) (hTr.1.2.2.1 d _ _ hm1) (hTr.1.2.2.1 d _ _ hm2) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
    fun i U W' m d c P v hL hP hv k ⟨q, t⟩ hqt => by
      simpa [Obar, conjOpTuple, opModSecConj, opModSmul, h4el_opModSecConj_smul] using congrArg star
        (hSx.2.2.2.2.2.2.2.2.2.2.2.1 i _ _ m d (star c) _ _ (h4el_conj_lift hL) (hC2a.2.1.1 m _ _ hP) (hTr.1.2.2.1 d _ _ hv) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
    fun i U W' P v hL hP hPf hv pt hpt => by
      simpa [Obar, conjOpTuple, opModPrincipal, opModSecConj, conjAngular] using congrArg star
        (hSx.2.2.2.2.2.2.2.2.2.2.2.2.1 i _ _ _ _ (h4el_conj_lift hL) (hC2a.2.1.1 0 _ _ hP) (hC2a.2.1.2.1 _ _ hPf) (hTr.1.2.2.1 0 _ _ hv) (h4elConjModPt pt) (by simpa [opConjModDom, conjAngular] using hpt)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (3) Local straightening of Obar to ℳ_0 via `h4el_opStdModAct_conj`
    intro i pt0 hpt0
    obtain ⟨V, rZ, rTh, φ_st, straight, iso, isoInv, hVo, hVpc, hptV, hrZ, hrTh, hVdom,
      hφAn, hφMap, hφHom, hφSymp, hφLam, hStSh, hIso⟩ := hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (h4elConjModPt pt0) hpt0
    let Vbar : Set H3ModQ := h4elConjQ ⁻¹' V
    let φ_bar : F1PhasePt → F1PhasePt := fun q => g5ConjPhasePt (φ_st (h4elConjSwapPhase q))
    let st_bar : F1ZSym → F1ZSym := fun P => h4LinearBaseOp h4elSwapM (f1ZConj (straight (f1ZConj P)))
    let iso_bar : OpModSec → OpModSec := fun v => opModSecConj (iso (opModSecConj v))
    let isoInv_bar : OpModSec → OpModSec := fun v => opModSecConj (isoInv (opModSecConj v))
    have hVbo : IsOpen Vbar := hVo.preimage h4el_cont_conjQ
    have hVbpc : IsPreconnected Vbar := by
      have heq : Vbar = h4elConjQ '' V := by
        ext q; exact ⟨fun h => ⟨h4elConjQ q, h, h4el_conjQ_invol q⟩, fun ⟨w, hw, hwq⟩ => by rw [← hwq]; simpa [Vbar, h4el_conjQ_invol] using hw⟩
      rw [heq]; exact hVpc.image _ h4el_cont_conjQ.continuousOn
    have hSwapTube : ∀ {U0 : Set H3ModQ} {r1 r2 : ℝ}, Set.MapsTo h4elConjSwapPhase (h3Tube (h4elConjQ ⁻¹' U0) r1 r2) (h3Tube U0 r1 r2) := by
      intro U0 r1 r2 q ⟨hp0, hqV, h0, h1, h2⟩
      exact ⟨by simpa [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec] using hp0,
        by simpa [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, h3BaseQ, conjVec, h4elConjQ] using hqV,
        by simpa [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec] using h0,
        by simpa [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, star_div₀] using h2,
        by simpa [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, star_div₀] using h1⟩
    have hSwapCont : Continuous h4elConjSwapPhase :=
      (continuous_pi fun k => by fin_cases k <;> (dsimp [h4elConjSwapPhase, g5ConjPhasePt]; simp [h4el_swapPhase_apply, conjVec]; fun_prop)).prodMk
        (continuous_pi fun k => by fin_cases k <;> (dsimp [h4elConjSwapPhase, g5ConjPhasePt]; simp [h4el_swapPhase_apply, conjVec]; fun_prop))
    have hSwapLin : (∀ a b : F1PhasePt, h4elConjSwapPhase (a + b) = h4elConjSwapPhase a + h4elConjSwapPhase b) ∧
        (∀ (c : ℂ) (a : F1PhasePt), h4elConjSwapPhase (c • a) = star c • h4elConjSwapPhase a) ∧ (∀ a : F1PhasePt, ‖h4elConjSwapPhase a‖ = ‖a‖) :=
      ⟨fun _ _ => Prod.ext (funext fun k => by fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec])
          (funext fun k => by fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec]),
       fun _ _ => Prod.ext (funext fun k => by fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, Pi.smul_apply, smul_eq_mul])
          (funext fun k => by fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, Pi.smul_apply, smul_eq_mul]),
       fun a => by
         have hN : ∀ v : Fin 3 → ℂ, ‖(![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ)‖ = ‖v‖ := fun v => by
           simp only [Pi.norm_def]; congr 1
           refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
           · fin_cases k
             · simpa using Finset.le_sup (f := fun j => ‖v j‖₊) (Finset.mem_univ (0 : Fin 3))
             · simpa using Finset.le_sup (f := fun j => ‖v j‖₊) (Finset.mem_univ (2 : Fin 3))
             · simpa using Finset.le_sup (f := fun j => ‖v j‖₊) (Finset.mem_univ (1 : Fin 3))
           · fin_cases k
             · simpa using Finset.le_sup (f := fun j => ‖(![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ) j‖₊) (Finset.mem_univ (0 : Fin 3))
             · simpa using Finset.le_sup (f := fun j => ‖(![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ) j‖₊) (Finset.mem_univ (2 : Fin 3))
             · simpa using Finset.le_sup (f := fun j => ‖(![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ) j‖₊) (Finset.mem_univ (1 : Fin 3))
         have hEq : h4elConjSwapPhase a = (![star (a.1 0), star (a.1 2), star (a.1 1)], ![star (a.2 0), star (a.2 2), star (a.2 1)]) := by
           refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec])
         rw [hEq, Prod.norm_def, Prod.norm_def, hN a.1, hN a.2]⟩
    have hTubeEq : h3Tube Vbar rZ rTh = h4elConjSwapPhase ⁻¹' h3Tube V rZ rTh := by
      have hVbarInv : h4elConjQ ⁻¹' Vbar = V := by ext w; simp [Vbar, h4el_conjQ_invol]
      ext q; exact ⟨fun h => hSwapTube h, fun h => by
        have h1 := hSwapTube (U0 := Vbar) (r1 := rZ) (r2 := rTh) (hVbarInv.symm ▸ h)
        rwa [h4el_conjSwapPhase_invol] at h1⟩
    refine ⟨Vbar, rZ, rTh, φ_bar, st_bar, iso_bar, isoInv_bar, hVbo, hVbpc,
      by simpa [Vbar, h4elConjQ, h4elConjModPt, conjAngular] using hptV, hrZ, hrTh,
      fun q hq t ht => hVdom (h4elConjQ q) hq (star t) (star_ne_zero.mpr ht),
      by rw [hTubeEq]
         have h1 := h4el_schwarz_an_pi hC2a h4elConjSwapPhase hSwapLin.1 hSwapLin.2.1 hSwapLin.2.2 hSwapCont (h4el_tube_open hVo) (fun q hq => analyticAt_fst.comp (hφAn q hq))
         have h2 := h4el_schwarz_an_pi hC2a h4elConjSwapPhase hSwapLin.1 hSwapLin.2.1 hSwapLin.2.2 hSwapCont (h4el_tube_open hVo) (fun q hq => analyticAt_snd.comp (hφAn q hq))
         exact fun q hq => (h1 q hq).prod (h2 q hq),
      fun q hq => by simpa [Obar, conjOpTuple, f1ConjPhaseSet, φ_bar, g5ConjPhasePt, h4el_conjVec_invol] using hφMap (hSwapTube hq),
      fun q hq c hc => by
        have h1 : h4elConjSwapPhase (q.1, c • q.2) = ((h4elConjSwapPhase q).1, star c • (h4elConjSwapPhase q).2) :=
          Prod.ext rfl (funext fun k => by fin_cases k <;> simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, Pi.smul_apply, smul_eq_mul])
        rw [show φ_bar (q.1, c • q.2) = g5ConjPhasePt (φ_st (h4elConjSwapPhase (q.1, c • q.2))) from rfl, h1, hφHom _ (hSwapTube hq) (star c) (star_ne_zero.mpr hc)]
        exact Prod.ext rfl (funext fun _ => by simp [φ_bar, g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul]),
      fun q hq v => by
        have hfd := h4el_antilin_fderiv h4elConjSwapPhase hSwapLin.1 hSwapLin.2.1 hSwapLin.2.2 g5ConjPhasePt
          (fun _ _ => Prod.ext (funext fun _ => by simp [g5ConjPhasePt, conjVec]) (funext fun _ => by simp [g5ConjPhasePt, conjVec]))
          (fun _ _ => Prod.ext (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
            (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul]))
          (fun _ => by simp [g5ConjPhasePt, Prod.norm_def, Pi.norm_def, conjVec]) (hφAn _ (hSwapTube hq)).differentiableAt v
        change ∑ a : Fin 3, (φ_bar q).2 a * (fderiv ℂ φ_bar q v).1 a = _; rw [hfd]
        have hs := congrArg star (hφSymp _ (hSwapTube hq) (h4elConjSwapPhase v))
        simp only [φ_bar, h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, Fin.sum_univ_three, star_add, star_mul',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_star] at hs ⊢
        rw [hs]; ring,
      fun q ⟨hqT, hq0, hp1, hp2, hp0⟩ => by
        obtain ⟨t', ht', hEq⟩ := hφLam _ ⟨hSwapTube hqT, by simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, hq0],
          by simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, hp2],
          by simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, hp1],
          by simp [h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, conjVec, hp0]⟩
        refine ⟨star t', star_ne_zero.mpr ht', ?_⟩
        have hQ : Obar.Q x (Obar.modPatch i).1 (Obar.modPatch i).2 (h3BaseQ q 0, h3BaseQ q 1) =
            conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 (h3BaseQ (h4elConjSwapPhase q) 0, h3BaseQ (h4elConjSwapPhase q) 1)) := by
          simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4elConjSwapPhase, g5ConjPhasePt, h4el_swapPhase_apply, h3BaseQ, conjVec, conjAngular]
        have hC : atlasCoord Obar.phiY (Obar.Q x (Obar.modPatch i).1 (Obar.modPatch i).2 (h3BaseQ q 0, h3BaseQ q 1)) i =
            conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 (h3BaseQ (h4elConjSwapPhase q) 0, h3BaseQ (h4elConjSwapPhase q) 1)) i) := by
          rw [hQ]; simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
        rw [hC, h4el_contactToPhase_conj]; exact congrArg g5ConjPhasePt hEq,
      by have h1 := hC2a.2.1.2.2.2.2 (O.UOp i) (h3Tube V rZ rTh) straight φ_st hStSh
         have h2 := (hB2a.1.1 h4elSwapA 1 1 h4el_swapA_det one_ne_zero one_ne_zero).1; rw [h4el_swapM_block] at h2
         have hΦ1_cont : ContinuousOn (fun q => g5ConjPhasePt (φ_st (g5ConjPhasePt q))) (f1ConjPhaseSet (h3Tube V rZ rTh)) :=
           h4el_cont_conjPhase.comp_continuousOn (hφAn.continuousOn.comp h4el_cont_conjPhase.continuousOn fun _ h => h)
         have hΦ1_hom : ∀ q ∈ f1ConjPhaseSet (h3Tube V rZ rTh), ∀ c : ℂ, c ≠ 0 →
             g5ConjPhasePt (φ_st (g5ConjPhasePt (q.1, c • q.2))) = ((g5ConjPhasePt (φ_st (g5ConjPhasePt q))).1, c • (g5ConjPhasePt (φ_st (g5ConjPhasePt q))).2) :=
           fun q hq c hc => by
             have h' : g5ConjPhasePt (q.1, c • q.2) = ((g5ConjPhasePt q).1, star c • (g5ConjPhasePt q).2) :=
               Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
             rw [h', hφHom (g5ConjPhasePt q) hq (star c) (star_ne_zero.mpr hc)]
             exact Prod.ext rfl (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
         exact h4el_sheaf_comp hB2a (Obar.UOp i) (f1ConjPhaseSet (h3Tube V rZ rTh)) (h3Tube Vbar rZ rTh)
           (fun P => f1ZConj (straight (f1ZConj P))) (h4LinearBaseOp h4elSwapM) (fun q => g5ConjPhasePt (φ_st (g5ConjPhasePt q)))
           (h4LinearBasePhase h4elSwapM) (h4el_conjPhaseSet_open (h4el_tube_open hVo)) (h4el_conjPhaseSet_conic h4el_tube_conic)
           hΦ1_cont hΦ1_hom (fun _ hq => hSwapTube hq) h1
           (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hM => h2 Vs Vt hVso hVsc (fun _ h => star_ne_zero.mp (hVs h).1) hVto hVtc (fun _ h => (hVt h).1) hM),
      fun V' hV'o hV'sub => by
        let V0' : Set H3ModQ := h4elConjQ ⁻¹' V'
        have hV0'o : IsOpen V0' := hV'o.preimage h4el_cont_conjQ
        have hV0'sub : V0' ⊆ V := fun _ hq => by simpa [Vbar, h4el_conjQ_invol] using hV'sub hq
        have hI' := hIso V0' hV0'o hV0'sub
        let Wbar : Set ((ℂ × ℂ) × ℂ) := {pt ∈ Obar.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'}
        let W0' : Set ((ℂ × ℂ) × ℂ) := {pt ∈ O.modDom (LorentzWavePair.sigma x) i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0'}
        have hWeq : opConjModDom Wbar = W0' := by
          ext ⟨q, t⟩; simp [Wbar, W0', opConjModDom, Obar, conjOpTuple, V0', h4elConjQ, conjAngular]
        have hWeqInv : opConjModDom W0' = Wbar := by rw [← hWeq, h4el_opConjModDom_invol]
        have hW_cone : Wbar = h1SymbolCone V' := by
          ext ⟨q, t⟩; show ((q, t) ∈ Obar.modDom x i ∧ (![q.1, q.2] : H3ModQ) ∈ V') ↔ (![q.1, q.2] : H3ModQ) ∈ V' ∧ t ≠ 0
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, star_ne_zero.mp ((hSx.1 i).2 _ h1).1⟩,
            fun ⟨h1, h2⟩ => ⟨hVdom (h4elConjQ ![q.1, q.2]) (hV'sub h1) (star t) (star_ne_zero.mpr h2), h1⟩⟩
        have hAnC : ∀ {d u}, opModIsAnalytic d Wbar u → opModIsAnalytic d W0' (opModSecConj u) :=
          fun hu => hWeq ▸ hTr.1.2.2.1 _ _ _ hu
        have hEqC : ∀ {u1 u2}, opModEqOn Wbar u1 u2 → opModEqOn W0' (opModSecConj u1) (opModSecConj u2) :=
          fun heq => hWeq ▸ h4el_opModSecConj_eqOn heq
        have hPtC : ∀ {q t}, (q, t) ∈ Wbar → (conjAngular q, star t) ∈ W0' :=
          fun {q t} hqt => hWeq ▸ (by simpa [opConjModDom, conjAngular] using hqt : (conjAngular q, star t) ∈ opConjModDom Wbar)
        refine ⟨fun d m1 m2 hm1 hm2 heq =>
            ⟨by change opModEqOn Wbar _ _; rw [← hWeqInv]; exact h4el_opModSecConj_eqOn (hI'.1 d _ _ (hAnC hm1) (hAnC hm2) (hEqC heq)).1,
             by change opModEqOn Wbar _ _; rw [← hWeqInv]; exact h4el_opModSecConj_eqOn (hI'.1 d _ _ (hAnC hm1) (hAnC hm2) (hEqC heq)).2⟩,
          fun d m1 m2 hm1 hm2 =>
            ⟨fun k ⟨q, t⟩ hqt => by simpa [iso_bar, opModSecConj, opModAdd, h4el_opModSecConj_add] using congrArg star ((hI'.2.1 d _ _ (hAnC hm1) (hAnC hm2)).1 k (conjAngular q, star t) (hPtC hqt)),
             fun k ⟨q, t⟩ hqt => by simpa [isoInv_bar, opModSecConj, opModAdd, h4el_opModSecConj_add] using congrArg star ((hI'.2.1 d _ _ (hAnC hm1) (hAnC hm2)).2 k (conjAngular q, star t) (hPtC hqt))⟩,
          fun d c v hv =>
            ⟨fun k ⟨q, t⟩ hqt => by simpa [iso_bar, opModSecConj, opModSmul, h4el_opModSecConj_smul] using congrArg star ((hI'.2.2.1 d (star c) _ (hAnC hv)).1 k (conjAngular q, star t) (hPtC hqt)),
             fun k ⟨q, t⟩ hqt => by simpa [isoInv_bar, opModSecConj, opModSmul, h4el_opModSecConj_smul] using congrArg star ((hI'.2.2.1 d (star c) _ (hAnC hv)).2 k (conjAngular q, star t) (hPtC hqt))⟩,
          fun d v hv =>
            ⟨by change opModIsAnalytic d Wbar _; rw [← hWeqInv]; exact hTr.1.2.2.1 d _ _ (hI'.2.2.2.1 d _ (hAnC hv)).1,
             by change opModIsAnalytic d Wbar _; rw [← hWeqInv]; exact hTr.1.2.2.1 d _ _ (hI'.2.2.2.1 d _ (hAnC hv)).2⟩,
          fun d v hv =>
            ⟨by change opModEqOn Wbar _ _; rw [← hWeqInv]; simpa [isoInv_bar, iso_bar, h4el_opModSecConj_invol] using h4el_opModSecConj_eqOn (hI'.2.2.2.2.1 d _ (hAnC hv)).1,
             by change opModEqOn Wbar _ _; rw [← hWeqInv]; simpa [isoInv_bar, iso_bar, h4el_opModSecConj_invol] using h4el_opModSecConj_eqOn (hI'.2.2.2.2.1 d _ (hAnC hv)).2⟩,
          fun U' rZ' rTh' hrZ' hrZle hrTh' hrThle hU'o hU'c hU's hMap' m d P v hP hv => by
            have hU's' : f1ConjPhaseSet U' ⊆ O.UOp i := fun _ hq => by simpa [Obar, conjOpTuple, f1ConjPhaseSet, h4el_conjVec_invol] using hU's hq
            have hMap0 : Set.MapsTo φ_st (h3Tube V0' rZ' rTh') (f1ConjPhaseSet U') := fun q hq => by
              have hq' : h4elConjSwapPhase q ∈ h3Tube V' rZ' rTh' :=
                hSwapTube (U0 := V') (r1 := rZ') (r2 := rTh') hq
              simpa [φ_bar, h4el_conjSwapPhase_invol, f1ConjPhaseSet, g5ConjPhasePt, h4el_conjVec_invol] using hMap' hq'
            have h1' : opModEqOn Wbar (iso_bar (Obar.modAct x i P v)) (opModSecConj (opStdModAct m d (straight (f1ZConj P)) (opModSecConj (iso_bar v)))) := by
              have hRaw := hWeqInv ▸ h4el_opModSecConj_eqOn
                (hI'.2.2.2.2.2 (f1ConjPhaseSet U') rZ' rTh' hrZ' hrZle hrTh' hrThle
                  (h4el_conjPhaseSet_open hU'o) (h4el_conjPhaseSet_conic hU'c) hU's' hMap0 m d (f1ZConj P) (opModSecConj v) (hC2a.2.1.1 m _ _ hP) (hAnC hv))
              simpa [iso_bar, Obar, conjOpTuple, h4el_opModSecConj_invol] using hRaw
            have hStAn : f1ZIsAnalytic m (h3Tube V0' rZ' rTh') (straight (f1ZConj P)) :=
              ((hStSh (f1ConjPhaseSet U') (h3Tube V0' rZ' rTh') (h4el_conjPhaseSet_open hU'o) (h4el_conjPhaseSet_conic hU'c) hU's'
                (h4el_tube_open hV0'o) h4el_tube_conic (fun _ ⟨a, b, c, d1, d2⟩ => ⟨a, hV0'sub b, lt_of_lt_of_le c hrZle, lt_of_lt_of_le d1 hrThle, lt_of_lt_of_le d2 hrThle⟩)
                hMap0).2.2.2.2.1 m _ (hC2a.2.1.1 m _ _ hP)).1
            have hIsoBarAn : opModIsAnalytic d (h1SymbolCone V') (iso_bar v) :=
              hW_cone ▸ (hWeqInv ▸ hTr.1.2.2.1 d _ _ (hI'.2.2.2.1 d _ (hAnC hv)).1)
            have hV'eq : h4elConjQ ⁻¹' V0' = V' := by ext q; simp [V0', h4el_conjQ_invol]
            have h2 := h4el_opStdModAct_conj hTr hC2a hB2a hV0'o hrZ' hrTh' hStAn (hV'eq.symm ▸ hIsoBarAn)
            rw [hV'eq, ← hW_cone] at h2; exact h4el_modEq_trans h1' h2⟩⟩
  · intro i j W_s W_t hOv
    have h := hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j _ _ (h4el_conj_ovPair hOv)
    exact ⟨fun d m1 m2 hm1 hm2 heq => by simpa [Obar, conjOpTuple, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (h.1 d _ _ (hTr.1.2.2.1 d _ _ hm1) (hTr.1.2.2.1 d _ _ hm2) (h4el_opModSecConj_eqOn heq)),
      fun d m1 m2 hm1 hm2 k ⟨q, t⟩ hqt => by simpa [Obar, conjOpTuple, opModSecConj, opModAdd, h4el_opModSecConj_add] using congrArg star (h.2.1 d _ _ (hTr.1.2.2.1 d _ _ hm1) (hTr.1.2.2.1 d _ _ hm2) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
      fun d c v hv k ⟨q, t⟩ hqt => by simpa [Obar, conjOpTuple, opModSecConj, opModSmul, h4el_opModSecConj_smul] using congrArg star (h.2.2.1 d (star c) _ (hTr.1.2.2.1 d _ _ hv) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
      fun d v hv => by simpa [Obar, conjOpTuple, h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (h.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv))⟩
  · intro i j; obtain ⟨inv, hInv⟩ := hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j
    refine ⟨fun v => opModSecConj (inv (opModSecConj v)), fun W_s W_t hOv1 hOv2 => ?_⟩
    have h := hInv _ _ (h4el_conj_ovPair hOv1) (h4el_conj_ovPair hOv2)
    exact ⟨fun d m1 m2 hm1 hm2 heq => by simpa [h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (h.1 d _ _ (hTr.1.2.2.1 d _ _ hm1) (hTr.1.2.2.1 d _ _ hm2) (h4el_opModSecConj_eqOn heq)),
      fun d m1 m2 hm1 hm2 k ⟨q, t⟩ hqt => by simpa [opModSecConj, opModAdd, h4el_opModSecConj_add] using congrArg star (h.2.1 d _ _ (hTr.1.2.2.1 d _ _ hm1) (hTr.1.2.2.1 d _ _ hm2) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
      fun d c v hv k ⟨q, t⟩ hqt => by simpa [opModSecConj, opModSmul, h4el_opModSecConj_smul] using congrArg star (h.2.2.1 d (star c) _ (hTr.1.2.2.1 d _ _ hv) k (conjAngular q, star t) (by simpa [opConjModDom, conjAngular] using hqt)),
      fun d v hv => by simpa [h4el_opConjModDom_invol] using hTr.1.2.2.1 d _ _ (h.2.2.2.1 d _ (hTr.1.2.2.1 d _ _ hv)),
      fun d v hv => by simpa [Obar, conjOpTuple, h4el_opModSecConj_invol, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (h.2.2.2.2.1 d _ (hTr.1.2.2.1 d _ _ hv)),
      fun d v hv => by simpa [Obar, conjOpTuple, h4el_opModSecConj_invol, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn (h.2.2.2.2.2 d _ (hTr.1.2.2.1 d _ _ hv))⟩
  · intro i j U_s U_t W_s W_t hOv hLs hLt hSub hMap m d P v hP hv
    have hMap' : Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (f1ConjPhaseSet U_t) (f1ConjPhaseSet U_s) := fun q hq => by
      have hm : f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) (g5ConjPhasePt q) ∈ U_s := hMap hq
      rw [hPhConj i j (g5ConjPhasePt q), h4el_conjPhase_invol] at hm
      simpa [f1ConjPhaseSet, g5ConjPhasePt, h4el_conjVec_invol] using hm
    simpa [Obar, conjOpTuple, h4el_opModSecConj_invol, h4el_f1ZConj_invol, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn
      (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j _ _ _ _ (h4el_conj_ovPair hOv) (h4el_conj_lift hLs) (h4el_conj_lift hLt)
        (fun _ h => by simpa [Obar, conjOpTuple, f1ConjPhaseSet, h4el_conjVec_invol] using hSub h) hMap' m d (f1ZConj P) (opModSecConj v) (hC2a.2.1.1 m _ _ hP) (hTr.1.2.2.1 d _ _ hv))
  · intro i W' d v hOv hv
    simpa [Obar, conjOpTuple, h4el_opModSecConj_invol, h4el_opConjModDom_invol] using
      h4el_opModSecConj_eqOn (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i _ d _ (h4el_conj_ovPair hOv) (hTr.1.2.2.1 d _ _ hv))
  · intro i j k W_k W_3 hWk hWkS hW3 hW3S hMap d v hv
    have hWkS' : opConjModDom W_k ⊆ opModDomOv O (LorentzWavePair.sigma x) k j ∩ opModDomOv O (LorentzWavePair.sigma x) k i :=
      fun _ hpt => ⟨by simpa [h4elConjModPt, conjAngular] using h4el_conj_domOv (hWkS hpt).1,
        by simpa [h4elConjModPt, conjAngular] using h4el_conj_domOv (hWkS hpt).2⟩
    have hW3S' : opConjModDom W_3 ⊆ opModDom3 O (LorentzWavePair.sigma x) i j k := fun pt hpt => by
      have h3 := hW3S hpt
      have hQ : Obar.Q x (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular pt.1) =
          conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) := by
        simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAngular]
      have hC : atlasCoord Obar.phiY (Obar.Q x (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular pt.1)) i =
          conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) i) := by
        rw [hQ]; simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
      refine ⟨⟨by simpa [h4elConjModPt, conjAngular] using h4el_conj_domOv h3.1.1, by simpa [h4elConjModPt, conjAngular] using h4el_conj_domOv h3.1.2⟩,
        fun h => star_ne_zero.mp (h3.2.2.1 h), fun h => star_ne_zero.mp (h3.2.1 h),
        fun h => by simpa [Obar, conjOpTuple, h4el_p1p1Coord_conj, conjAngular] using h3.2.2.2.2.1 h,
        fun h => by simpa [Obar, conjOpTuple, h4el_p1p1Coord_conj, conjAngular] using h3.2.2.2.1 h,
        by simpa [hQ, Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, conjAngular, h4el_conjVec_invol] using h3.2.2.2.2.2.1,
        by have h' := h3.2.2.2.2.2.2.1; rw [hC, h4el_contactToPhase_conj] at h'
           simpa [Obar, conjOpTuple, f1ConjPhaseSet, g5ConjPhasePt, h4el_conjVec_invol] using h',
        by simpa [Obar, conjOpTuple, h4el_p1p1Coord_conj, h4elConjModPt, conjAngular] using h4el_conj_domOv h3.2.2.2.2.2.2.2⟩
    simpa [Obar, conjOpTuple, h4el_opModSecConj_invol, h4el_f1ZConj_invol, h4el_opConjModDom_invol] using h4el_opModSecConj_eqOn
      (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j k _ _
        ⟨h4el_opConjModDom_open hWk.1, h4el_opConjModDom_conic hWk.2⟩ hWkS'
        ⟨h4el_opConjModDom_open hW3.1, h4el_opConjModDom_conic hW3.2⟩ hW3S'
        (fun pt hpt => by simpa [opConjModDom, Obar, conjOpTuple, h4el_p1p1Coord_conj, conjAngular] using hMap (h4elConjModPt pt) hpt)
        d (opModSecConj v) (hTr.1.2.2.1 d _ _ hv))
  · intro i j q t hqt
    have hGen : opModSecConj opModGen0 = opModGen0 := by funext d p s; simp [opModSecConj, opModGen0]
    simpa [Obar, conjOpTuple, opModPrincipal, opModSecConj, hGen] using
      congrArg star (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j (conjAngular q) (star t) (h4el_conj_domOv hqt))
  · intro i pt hpt
    have hU : IsOpen {q : ℂ × ℂ | (q, (1 : ℂ)) ∈ O.modDom (LorentzWavePair.sigma x) i} := (hSx.1 i).1.preimage (continuous_id.prodMk continuous_const)
    have hAn := h4el_schwarz_an_C hC2a conjAngular
      (fun _ _ => by simp [conjAngular]) (fun _ _ => by simp [conjAngular, smul_eq_mul])
      (fun _ => by simp [conjAngular, Prod.norm_def, max_comm])
      ((Complex.continuous_conj.comp continuous_snd).prodMk (Complex.continuous_conj.comp continuous_fst)) hU
      (fun q hq => (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (q, 1) hq).1)
    have hq1 : (conjAngular pt.1, (1 : ℂ)) ∈ O.modDom (LorentzWavePair.sigma x) i := by
      have h1 := (hSx.1 i).2 (h4elConjModPt pt) hpt
      have hne : (starRingEnd ℂ) pt.2 ≠ 0 := h1.1
      simpa [inv_mul_cancel₀ hne] using h1.2 ((starRingEnd ℂ) pt.2)⁻¹ (inv_ne_zero hne)
    exact ⟨hAn pt.1 hq1, star_ne_zero.mpr (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i _ hpt).2⟩
  · intro i j pt hpt
    have hC : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q x ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 pt.1) i =
        conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i) := by
      simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
    have hGoal := congrArg star (hSx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j (h4elConjModPt pt) (h4el_conj_domOv hpt))
    dsimp only; rw [hC]
    simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_conjVec_invol, h4el_p1p1Coord_conj, conjAngular, star_mul'] using hGoal

private lemma h4el_conjOpTuple_admitted (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O) := by
  let Obar := conjOpTuple O
  obtain ⟨h1_struct, hSheafPhi⟩ := h4el_conjOpTuple_struct hTr hC2a hB2a hO
  have hPhConj : ∀ i j q, f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q =
      g5ConjPhasePt (f1ContactSymplect (O.phiY i j) (O.cY i j) (g5ConjPhasePt q)) :=
    fun i j q => h4el_contactSymplect_conj (O.phiY i j) (O.cY i j) q
  have hMod_bar : OpIsLocallyStandardModuleV2 Obar := by
    obtain ⟨W, hWnhds, hWo, hStd, hSkyAn, hRoot, hRootId, hRootCoc, hRootPatch,
      hBaseAn, hBaseId, hBaseCoc, hConeLS, hConeAn, hCFAn, hCFNe, hTriv, hTrivIso, hTrivAn, hTrivCal⟩ :=
      hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSig_add : ∀ x y : MPt, LorentzWavePair.sigma (x + y) = LorentzWavePair.sigma x + LorentzWavePair.sigma y := fun _ _ => by funext k; simp [LorentzWavePair.sigma]
    have hSig_sm : ∀ (c : ℂ) (x : MPt), LorentzWavePair.sigma (c • x) = star c • LorentzWavePair.sigma x := fun _ _ => by funext k; simp [LorentzWavePair.sigma, Pi.smul_apply, smul_eq_mul]
    have hSig_norm : ∀ x : MPt, ‖LorentzWavePair.sigma x‖ = ‖x‖ := fun x => by
      simp only [Pi.norm_def, LorentzWavePair.sigma]
      congr 1
      refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
      · simpa using Finset.le_sup (f := fun j => ‖x j‖₊) (Finset.mem_univ k.swap)
      · have h := Finset.le_sup (f := fun j => ‖(starRingEnd ℂ) (x j.swap)‖₊) (Finset.mem_univ k.swap)
        simpa [Prod.swap_swap] using h
    have hA_cont : Continuous (fun xq : MPt × (ℂ × ℂ) => (LorentzWavePair.sigma xq.1, conjAngular xq.2)) :=
      (h4el_cont_sigma.comp continuous_fst).prodMk (((Complex.continuous_conj.comp continuous_snd).prodMk (Complex.continuous_conj.comp continuous_fst)).comp continuous_snd)
    have hAnMP : ∀ {f : MPt × (ℂ × ℂ) → ℂ} {p : MPt × (ℂ × ℂ)},
        AnalyticAt ℂ f (LorentzWavePair.sigma p.1, conjAngular p.2) →
        AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => star (f (LorentzWavePair.sigma xq.1, conjAngular xq.2))) p := fun {f p} ha => by
      obtain ⟨U, hUs, hUo, hUm⟩ := mem_nhds_iff.mp ha.eventually_analyticAt
      exact h4el_schwarz_an_C hC2a (fun xq : MPt × (ℂ × ℂ) => (LorentzWavePair.sigma xq.1, conjAngular xq.2))
        (fun a b => Prod.ext (hSig_add a.1 b.1) (by simp [conjAngular]))
        (fun c a => Prod.ext (hSig_sm c a.1) (by simp [conjAngular, smul_eq_mul]))
        (fun a => by simp [Prod.norm_def, hSig_norm, conjAngular, max_comm]) hA_cont hUo (fun _ hy => hUs hy) p hUm
    refine ⟨LorentzWavePair.sigma ⁻¹' W,
      (hWo.preimage h4el_cont_sigma).mem_nhds (by simpa [h4el_sigma_zero] using mem_of_mem_nhds hWnhds),
      hWo.preimage h4el_cont_sigma, fun x hx => h4el_conjOpTuple_modAt hTr hC2a hB2a (hStd _ hx),
      fun i x hx pt hpt => hAnMP (f := fun xp => O.skyFrame xp.1 i xp.2) (hSkyAn i _ hx (h4elConjModPt pt) hpt),
      fun i j ab1 ab2 x hx p hi hj => by
        obtain ⟨hAn0, hNe0, hSq0, hTot0⟩ := hRoot i j ab2 ab1 _ hx (conjAngular p)
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hi)
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hj)
        exact ⟨hAnMP (f := fun xp => O.rootTrans i j xp.1 ab2 ab1 xp.2) hAn0, star_ne_zero.mpr hNe0,
          by simpa [Obar, conjOpTuple, sq, star_mul'] using congrArg star hSq0,
          by simpa [Obar, conjOpTuple, star_mul', mul_comm] using congrArg star hTot0⟩,
      fun i ab1 ab2 x hx p hi => by
        have h := hRootId i ab2 ab1 _ hx (conjAngular p) (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hi)
        exact ⟨by simp [Obar, conjOpTuple, h.1], by simp [Obar, conjOpTuple, h.2]⟩,
      fun i j k ab1 ab2 x hx p hi hj hk => by
        have h := hRootCoc i j k ab2 ab1 _ hx (conjAngular p)
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hi)
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hj)
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hk)
        exact ⟨by simpa [Obar, conjOpTuple, star_mul', mul_comm] using congrArg star h.1,
          by simpa [Obar, conjOpTuple, star_mul', mul_comm] using congrArg star h.2⟩,
      fun i j x σ τ p hx h1 h2 hi hj => by
        have h := hRootPatch i j _ (σ.2, σ.1) (τ.2, τ.1) (conjAngular p) hx (fun hc => star_ne_zero.mpr (h2 hc)) (fun hc => star_ne_zero.mpr (h1 hc))
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hi)
          (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hj)
        have hpc : conjAngular (p1p1Coord σ τ p) = p1p1Coord (σ.2, σ.1) (τ.2, τ.1) (conjAngular p) := by
          have := h4el_p1p1Coord_conj σ τ (conjAngular p); simp [conjAngular] at this ⊢; exact this.symm
        exact ⟨by simpa [Obar, conjOpTuple, hpc] using congrArg star h.1, by simpa [Obar, conjOpTuple, hpc] using congrArg star h.2⟩,
      fun i j => ⟨h4el_schwarz_an_C hC2a LorentzWavePair.sigma hSig_add hSig_sm hSig_norm h4el_cont_sigma hWo (hBaseAn i j).1,
        fun _ hx => star_ne_zero.mpr ((hBaseAn i j).2 _ hx)⟩,
      fun i _ hx => by simp [Obar, conjOpTuple, hBaseId i _ hx],
      fun i j k _ hx => by simpa [Obar, conjOpTuple, star_mul', mul_comm] using congrArg star (hBaseCoc i j k _ hx),
      fun x hx => by
        have hLS := hConeLS _ hx
        exact ⟨fun I J z hz => by
            obtain ⟨r, hr, hLoc⟩ := hLS.1 (conjConeCoverIdx I) (conjConeCoverIdx J) (conjQuadricPt z) ⟨h4el_conjQuadric_slit.mpr hz.1, h4el_conjQuadric_slit.mpr hz.2⟩
            exact ⟨r, hr, fun y hy hd => congrArg star (hLoc _ ⟨h4el_conjQuadric_slit.mpr hy.1, h4el_conjQuadric_slit.mpr hy.2⟩ (by rwa [h4el_conjQuad_dist]))⟩,
          fun _ _ _ hz => star_ne_zero.mpr (hLS.2.1 _ _ _ ⟨h4el_conjQuadric_slit.mpr hz.1, h4el_conjQuadric_slit.mpr hz.2⟩),
          fun _ _ hz => by simp [Obar, conjOpTuple, hLS.2.2.1 _ _ (h4el_conjQuadric_slit.mpr hz)],
          fun _ _ _ _ hz => by
            simpa [Obar, conjOpTuple, star_mul', mul_comm] using congrArg star
              (hLS.2.2.2 _ _ _ _ ⟨⟨h4el_conjQuadric_slit.mpr hz.1.1, h4el_conjQuadric_slit.mpr hz.1.2⟩, h4el_conjQuadric_slit.mpr hz.2⟩)⟩,
      fun I J q hq => h4el_schwarz_an_C hC2a LorentzWavePair.sigma hSig_add hSig_sm hSig_norm h4el_cont_sigma hWo
        (hConeAn _ _ _ ⟨h4el_conjQuadric_slit.mpr hq.1, h4el_conjQuadric_slit.mpr hq.2⟩),
      h4el_schwarz_an_C hC2a LorentzWavePair.sigma hSig_add hSig_sm hSig_norm h4el_cont_sigma hWo hCFAn,
      fun _ hx => star_ne_zero.mpr (hCFNe _ hx),
      ⟨fun x I q => star (hTriv (LorentzWavePair.sigma x) (conjConeCoverIdx I) (conjQuadricPt q)),
        fun _ hx => by
          have hTI := hTrivIso _ hx
          exact ⟨fun I z hz => by
              obtain ⟨r, hr, hLoc⟩ := hTI.1 (conjConeCoverIdx I) (conjQuadricPt z) (h4el_conjQuadric_slit.mpr hz)
              exact ⟨r, hr, fun y hy hd => congrArg star (hLoc _ (h4el_conjQuadric_slit.mpr hy) (by rwa [h4el_conjQuad_dist]))⟩,
            fun _ _ hz => star_ne_zero.mpr (hTI.2.1 _ _ (h4el_conjQuadric_slit.mpr hz)),
            fun _ _ _ hz => by
              simpa [Obar, conjOpTuple, f1TrivialConeLocalSystem, star_mul', mul_comm] using congrArg star
                (hTI.2.2 _ _ _ ⟨h4el_conjQuadric_slit.mpr hz.1, h4el_conjQuadric_slit.mpr hz.2⟩)⟩,
        fun _ _ hq => h4el_schwarz_an_C hC2a LorentzWavePair.sigma hSig_add hSig_sm hSig_norm h4el_cont_sigma hWo
          (hTrivAn _ _ (h4el_conjQuadric_slit.mpr hq)),
        fun _ hx => by
          have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
          simpa [Obar, conjOpTuple, conjConeCoverIdx, hCal] using congrArg star (hTrivCal _ hx)⟩⟩
  have hMarg_bar : OpHasSymbolAndRootMargins Obar := by
    have hMarg := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨fun i j K hKc hKsub => ?_, ?_⟩
    · obtain ⟨M, A, hY, hP⟩ := hMarg.1 i j (g5ConjPhasePt '' K) (hKc.image h4el_cont_conjPhase) (Set.image_subset_iff.mpr fun _ h => hKsub h)
      have hCY : ∀ a : Fin 3, f1ZConj (f1ZCoordY a) = f1ZCoordY a := fun a => by funext d y p; simp [f1ZConj, f1ZCoordY, f1OfDrop, f1DropQ0, conjVec]; split_ifs <;> simp
      have hCP : ∀ a : Fin 3, f1ZConj (f1ZCoordP a) = f1ZCoordP a := fun a => by funext d y p; simp [f1ZConj, f1ZCoordP, f1OfDrop, f1DropQ0, conjVec]; split_ifs <;> simp
      exact ⟨M, A, fun a => ⟨(hY a).1, (hY a).2.1, fun k q hq => by simpa [Obar, conjOpTuple, f1ToDrop, f1ZConj, g5ConjPhasePt, hCY a, norm_star] using (hY a).2.2 k _ ⟨q, hq, rfl⟩⟩,
        fun a => ⟨(hP a).1, (hP a).2.1, fun k q hq => by simpa [Obar, conjOpTuple, f1ToDrop, f1ZConj, g5ConjPhasePt, hCP a, norm_star] using (hP a).2.2 k _ ⟨q, hq, rfl⟩⟩⟩
    · obtain ⟨W, hWn, rLo, rHi, fLo, fHi, h1, h2, h3, h4, hF, hR⟩ := hMarg.2
      exact ⟨LorentzWavePair.sigma ⁻¹' W, h4el_cont_sigma.continuousAt.preimage_mem_nhds (by simpa [h4el_sigma_zero] using hWn),
        rLo, rHi, fLo, fHi, h1, h2, h3, h4, fun _ hx => by simpa [Obar, conjOpTuple, norm_star] using hF _ hx,
        fun i j ab1 ab2 _ hx p hp1 hp2 hi hj => by
          simpa [Obar, conjOpTuple, norm_star] using hR i j ab2 ab1 _ hx (conjAngular p)
            (by simpa [conjAngular] using hp2) (by simpa [conjAngular] using hp1)
            (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hi)
            (by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hj)⟩
  refine ⟨h1_struct, hSheafPhi, ?_,
    fun i y hy w => by
      change conjCLM (O.alphaY i (conjVec y)) w = p81ContactForm y w
      rw [h4el_conjCLM_apply, hO.2.2.2.1 i (conjVec y) hy (conjVec w)]
      simp [p81ContactForm, conjVec, star_add, star_mul'],
    fun i => ⟨fun q h => star_ne_zero.mp ((hO.2.2.2.2.1 i).1 h),
      fun q h => by
        have h1 := (hO.2.2.2.2.1 i).2 h
        have h2 : f1PhaseToContact (g5ConjPhasePt q) ∈ O.UY i := h1
        rw [h4el_phaseToContact_conj] at h2; exact h2⟩,
    fun i j => ⟨fun q h => by
        have h1 : f1PhaseToContact (g5ConjPhasePt q) ∈ O.OY i j := (hO.2.2.2.2.2.1 i j).1 h
        rw [h4el_phaseToContact_conj] at h1; exact h1,
      fun q h => by
        change g5ConjPhasePt (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q) ∈ O.OOp j i
        rw [hPhConj i j q, h4el_conjPhase_invol]; exact (hO.2.2.2.2.2.1 i j).2 h⟩,
    fun i j k q h => by
      change g5ConjPhasePt (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q) ∈ O.OOp j k
      rw [hPhConj i j q, h4el_conjPhase_invol]; exact hO.2.2.2.2.2.2.1 i j k h,
    fun i j k l q h => by
      change g5ConjPhasePt (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q) ∈ O.O3Op j k l
      rw [hPhConj i j q, h4el_conjPhase_invol]; exact hO.2.2.2.2.2.2.2.1 i j k l h,
    ?_, ?_,
    fun i => ⟨fun q hq => by
        have h1 := congrArg star ((hO.2.2.2.2.2.2.2.2.2.2.1 i).1 (g5ConjPhasePt q) hq)
        have h2 : Obar.u1Torsor i i 0 q.1 q.2 = f1ZConj f1ZOne 0 q.1 q.2 := by
          simpa [Obar, conjOpTuple, f1ZConj, g5ConjPhasePt] using h1
        exact h2.trans (congrFun (congrFun (congrFun h4el_f1ZConj_one 0) q.1) q.2),
      fun q hq => by
        have h1 := congrArg star ((hO.2.2.2.2.2.2.2.2.2.2.1 i).2 (g5ConjPhasePt q) hq)
        have h2 : Obar.u1Torsor i i (-1) q.1 q.2 = f1ZConj f1ZOne (-1) q.1 q.2 := by
          simpa [Obar, conjOpTuple, f1ZConj, g5ConjPhasePt] using h1
        exact h2.trans (congrFun (congrFun (congrFun h4el_f1ZConj_one (-1)) q.1) q.2)⟩,
    ?_, h57.2.2.2.2.1 Lam ι (opToCalibratedAffine O) (h4el_calObj hO), hMod_bar, hMarg_bar⟩
  · intro i j k Vk Vi hVko hVkc hVks hVio hVic hVis hMap m P hP
    have hMap' : Set.MapsTo (f1ContactSymplect (O.phiY i k) (O.cY i k)) (f1ConjPhaseSet Vi) (f1ConjPhaseSet Vk) := fun q hq => by
      have hm : f1ContactSymplect (Obar.phiY i k) (Obar.cY i k) (g5ConjPhasePt q) ∈ Vk := hMap hq
      rw [hPhConj i k (g5ConjPhasePt q), h4el_conjPhase_invol] at hm
      simpa [f1ConjPhaseSet, g5ConjPhasePt, h4el_conjVec_invol] using hm
    have hP' := hC2a.2.1.1 m _ _ hP
    have hVis' : f1ConjPhaseSet Vi ⊆ O.O3Op i j k := fun q h => by simpa [Obar, conjOpTuple, f1ConjPhaseSet, h4el_conjVec_invol] using hVis h
    have hVks' : f1ConjPhaseSet Vk ⊆ O.UOp k := fun q h => by simpa [Obar, conjOpTuple, f1ConjPhaseSet, h4el_conjVec_invol] using hVks h
    have hC := h4el_f1Z_mono hB2a 0 _ _ _ (h4el_conjPhaseSet_open hVio) (h4el_conjPhaseSet_conic hVic) hVis' (hO.1.2.2.2.2.2.2.2.1 i j k).1
    have hPik := ((hO.2.1 i k (f1ConjPhaseSet Vk) (f1ConjPhaseSet Vi) (h4el_conjPhaseSet_open hVko) (h4el_conjPhaseSet_conic hVkc)
      hVks' (h4el_conjPhaseSet_open hVio) (h4el_conjPhaseSet_conic hVic) (fun _ h => (hO.1.2.2.1 i j k).2.2.2 (hVis' h)) hMap').2.2.2.2.1 m _ hP').1
    simpa only [Obar, conjOpTuple, h4el_f1ZConj_invol, h4el_conjPhaseSet_invol, g5Ad] using
      h4el_eqOn_trans (h4el_f1ZConj_eqOn (hO.2.2.1 i j k _ _ (h4el_conjPhaseSet_open hVko) (h4el_conjPhaseSet_conic hVkc)
        hVks' (h4el_conjPhaseSet_open hVio) (h4el_conjPhaseSet_conic hVic) hVis' hMap' m _ hP'))
        (hTr.1.2.1 _ m (O.COp i j k) _ hC hPik)
  · obtain ⟨W, hWn, hWo, hCov⟩ := hO.2.2.2.2.2.2.2.2.1
    refine ⟨LorentzWavePair.sigma ⁻¹' W, (hWo.preimage h4el_cont_sigma).mem_nhds (by simpa [h4el_sigma_zero] using mem_of_mem_nhds hWn),
      hWo.preimage h4el_cont_sigma, fun x hx ab1 ab2 z t ht => ?_⟩
    have hC := hCov (LorentzWavePair.sigma x) hx ab2 ab1 (conjAngular z) (star t) (star_ne_zero.mpr ht)
    have hIn : ∀ i, AtlasInChart Obar.OY (Obar.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q (LorentzWavePair.sigma x) ab2 ab1 (conjAngular z)) i :=
      fun _ hi => by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hi
    have hCoord : ∀ i, atlasCoord Obar.phiY (Obar.Q x ab1 ab2 z) i = conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) ab2 ab1 (conjAngular z)) i) :=
      fun _ => by simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
    exact ⟨fun i hi => by change g5ConjPhasePt (f1ContactToPhase _ t) ∈ O.UOp i; rw [hCoord i, ← star_star t, h4el_contactToPhase_conj, h4el_conjPhase_invol]; exact hC.1 i (hIn i hi),
      fun i j hi hj => by change g5ConjPhasePt (f1ContactToPhase _ t) ∈ O.OOp i j; rw [hCoord i, ← star_star t, h4el_contactToPhase_conj, h4el_conjPhase_invol]; exact hC.2.1 i j (hIn i hi) (hIn j hj),
      fun i j k hi hj hk => by change g5ConjPhasePt (f1ContactToPhase _ t) ∈ O.O3Op i j k; rw [hCoord i, ← star_star t, h4el_contactToPhase_conj, h4el_conjPhase_invol]; exact hC.2.2.1 i j k (hIn i hi) (hIn j hj) (hIn k hk),
      fun i j k l hi hj hk hl => by change g5ConjPhasePt (f1ContactToPhase _ t) ∈ O.O4Op i j k l; rw [hCoord i, ← star_star t, h4el_contactToPhase_conj, h4el_conjPhase_invol]; exact hC.2.2.2 i j k l (hIn i hi) (hIn j hj) (hIn k hk) (hIn l hl)⟩
  · intro i j; obtain ⟨hTa, hTf, hTl⟩ := hO.2.2.2.2.2.2.2.2.2.1 i j
    exact ⟨hC2a.2.1.1 0 _ _ hTa, hC2a.2.1.2.1 _ _ hTf, fun q hq => by
      have h1 := congrArg star (hTl (g5ConjPhasePt q) hq)
      rw [h4el_phaseToContact_conj] at h1
      simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, f1UnitLog, f1ZConj, f1Principal, g5ConjPhasePt, conjVec,
        h4el_conjVec_invol, star_mul', star_inv₀, mul_comm, mul_left_comm] using h1⟩
  · intro i j k
    have hPjk := ((hO.1.2.2.2.2.2.1 i j k).2.2.2.2.1 0 _ (hO.2.2.2.2.2.2.2.2.2.1 j k).1).1
    have hTij := h4el_f1Z_mono hB2a 0 _ _ _ (hO.1.2.2.1 i j k).1 (hO.1.2.2.1 i j k).2.1 (hO.1.2.2.1 i j k).2.2.1 (hO.2.2.2.2.2.2.2.2.2.1 i j).1
    have hProd := hC2a.2.1.2.2.1 (O.O3Op i j k) 0 0 _ _ hPjk hTij
    exact ⟨fun q hq => by simpa [Obar, conjOpTuple, f1ZConj, g5ConjPhasePt, h4el_f1ZConj_invol] using
        (congrArg star ((hO.2.2.2.2.2.2.2.2.2.2.2.1 i j k).1 (g5ConjPhasePt q) hq)).trans (hProd 0 q hq),
      fun q hq => by simpa [Obar, conjOpTuple, f1ZConj, g5ConjPhasePt, h4el_f1ZConj_invol] using
        (congrArg star ((hO.2.2.2.2.2.2.2.2.2.2.2.1 i j k).2 (g5ConjPhasePt q) hq)).trans (hProd (-1) q hq)⟩

private lemma h4el_conjRootAtlas (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r0 : MPt → ι → H3ModQ → Prop}
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (hStd0 : h4RootSliceStandardAtV1 C0) (hX0 : ∀ a : α, (0 : MPt) ∈ C0.X a) :
    let Obar := conjOpTuple O
    let r0bar : MPt → ι → H3ModQ → Prop := fun _ i q => r0 0 i ![star (q 1), star (q 0)]
    ∃ C0bar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => Obar) (fun _ => (0 : MPt)) r0bar,
      h4RootSliceStandardAtV1 C0bar ∧
      (∀ a : α, C0bar.index a = C0.index a ∧ C0bar.X a = Set.univ ∧ C0bar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C0.V a}) ∧
      (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), C0bar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
      (C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 → C0bar.flat 0 ((false, false), false) f1CalibratedConePt = Obar.coneFrame 0) ∧
      (∀ (a : α) (q : H3ModQ), (C0bar.line a).frame.line (0, q) 1 = star ((C0.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
      (∀ (a : α) (s : MPt) (v : OpModSec), C0bar.standard a s v = opModSecConj (C0.standard a 0 (opModSecConj v))) ∧
      (∀ (a : α) (s : MPt) (hs : s ∈ C0bar.X a) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (C0bar.V a))
        (v : H1RootGermRepV1 Obar 0 (C0bar.index a) p), v.W ⊆ h1SymbolCone (C0bar.V a) →
        h1GermAngularReadV1 (C0bar.line a) s hs p hp (Quot.mk _ v) =
          star ((C0.line a).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 p)) 1 *
            opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2))) := by
  intro Obar r0bar
  have hLift0 : ∀ {i U W}, OpModDomLiftsInto Obar 0 i U W → OpModDomLiftsInto O 0 i (f1ConjPhaseSet U) (opConjModDom W) :=
    fun hL => by simpa [h4el_sigma_zero] using h4el_conj_lift hL
  have hFiberConj : ∀ {i U W p} {a b : H1SymbolSection W}, H1SymbolFiberRel Obar 0 i U W p a b →
      H1SymbolFiberRel O 0 i (f1ConjPhaseSet U) (opConjModDom W) (h4elConjModPt p)
        ⟨opModSecConj a.val, hTr.1.2.2.1 0 _ _ a.property⟩ ⟨opModSecConj b.val, hTr.1.2.2.1 0 _ _ b.property⟩ := by
    intro i U W p a b hRel
    cases hRel with
    | agree h => exact H1SymbolFiberRel.agree (h4el_opModSecConj_eqOn h)
    | lower v hv ha =>
        exact H1SymbolFiberRel.lower ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩ (hTr.1.2.2.1 (-1) _ _ hv)
          (fun k pt hqt => by simpa [opModSecConj, opModAdd] using congrArg star (ha k (conjAngular pt.1, star pt.2) hqt))
    | balance P hP v w ha hb =>
        have hSky : h1SymbolSkyLift Obar 0 i p = g5ConjPhasePt (h1SymbolSkyLift O 0 i (h4elConjModPt p)) := by
          unfold h1SymbolSkyLift
          have hC : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 p.1) i =
              conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular p.1)) i) := by
            simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
          rw [hC, ← star_star p.2, h4el_contactToPhase_conj]
        exact H1SymbolFiberRel.balance (f1ZConj P) (hC2a.2.1.1 0 _ _ hP) ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩
          ⟨opModSecConj w.val, hTr.1.2.2.1 0 _ _ w.property⟩
          (fun k pt hqt => by simpa [Obar, conjOpTuple, h4el_sigma_zero, opModSecConj, opModAdd, conjAngular, h4el_opModSecConj_invol] using congrArg star (ha k (conjAngular pt.1, star pt.2) hqt))
          (fun k pt hqt => by simpa [opModSecConj, opModAdd, opModSmul, f1Principal, f1ZConj, hSky, g5ConjPhasePt, h4el_conjVec_invol, star_mul'] using congrArg star (hb k (conjAngular pt.1, star pt.2) hqt))
  have hFiberConjInv : ∀ {i U W p} {a b : H1SymbolSection W}, H1SymbolFiberRel O 0 i U W p a b →
      H1SymbolFiberRel Obar 0 i (f1ConjPhaseSet U) (opConjModDom W) (h4elConjModPt p)
        ⟨opModSecConj a.val, hTr.1.2.2.1 0 _ _ a.property⟩ ⟨opModSecConj b.val, hTr.1.2.2.1 0 _ _ b.property⟩ := by
    intro i U W p a b hRel
    cases hRel with
    | agree h => exact H1SymbolFiberRel.agree (h4el_opModSecConj_eqOn h)
    | lower v hv ha =>
        exact H1SymbolFiberRel.lower ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩ (hTr.1.2.2.1 (-1) _ _ hv)
          (fun k pt hqt => by simpa [opModSecConj, opModAdd] using congrArg star (ha k (conjAngular pt.1, star pt.2) hqt))
    | balance P hP v w ha hb =>
        have hSky : h1SymbolSkyLift O 0 i p = g5ConjPhasePt (h1SymbolSkyLift Obar 0 i (h4elConjModPt p)) := by
          unfold h1SymbolSkyLift
          have hC : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular p.1)) i =
              conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 p.1) i) := by
            simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, conjAngular, h4el_conjVec_invol]
          rw [hC, h4el_contactToPhase_conj, h4el_conjPhase_invol]
        exact H1SymbolFiberRel.balance (f1ZConj P) (hC2a.2.1.1 0 _ _ hP) ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩
          ⟨opModSecConj w.val, hTr.1.2.2.1 0 _ _ w.property⟩
          (fun k pt hqt => by simpa [Obar, conjOpTuple, h4el_sigma_zero, opModSecConj, opModAdd, h4el_f1ZConj_invol, h4el_opModSecConj_invol] using congrArg star (ha k (conjAngular pt.1, star pt.2) hqt))
          (fun k pt hqt => by simpa [opModSecConj, opModAdd, opModSmul, f1Principal, f1ZConj, hSky, g5ConjPhasePt, h4el_conjVec_invol, star_mul'] using congrArg star (hb k (conjAngular pt.1, star pt.2) hqt))
  let germEquiv : ∀ i p, H1RootGermV1 Obar 0 i p ≃ H1RootGermV1 O 0 i (h4elConjModPt p) := fun i p =>
    { toFun := Quot.lift (fun r => Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, hLift0 r.lift, by simpa [opConjModDom, h4elConjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)
        (fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ => Quot.sound
          ⟨f1ConjPhaseSet U, opConjModDom W, hLift0 hL, by simpa [opConjModDom, h4elConjModPt, conjAngular] using hp, fun _ h => hUa h, fun _ h => hUb h, fun _ h => hWa h, fun _ h => hWb h,
            ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩, ⟨opModSecConj w.val, hTr.1.2.2.1 0 _ _ w.property⟩,
            h4el_opModSecConj_eqOn ha, h4el_opModSecConj_eqOn hb,
            congrArg (Quot.lift (fun s : H1SymbolSection W => (Quot.mk _ ⟨opModSecConj s.val, hTr.1.2.2.1 0 _ _ s.property⟩ : H1SymbolFiber O 0 i _ _ _)) (fun _ _ hr => Quot.sound (hFiberConj hr))) he⟩)
      invFun := Quot.lift (fun r => Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, h4el_conj_liftInv r.lift, by simpa [opConjModDom, h4elConjModPt, conjAngular] using r.at_point,
          ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)
        (fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ => Quot.sound
          ⟨f1ConjPhaseSet U, opConjModDom W, h4el_conj_liftInv hL, by simpa [opConjModDom, h4elConjModPt, conjAngular] using hp,
            fun _ h => hUa h, fun _ h => hUb h, fun _ h => hWa h, fun _ h => hWb h,
            ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩, ⟨opModSecConj w.val, hTr.1.2.2.1 0 _ _ w.property⟩,
            h4el_opModSecConj_eqOn ha, h4el_opModSecConj_eqOn hb,
            congrArg (Quot.lift (fun s : H1SymbolSection W => (Quot.mk _ ⟨opModSecConj s.val, hTr.1.2.2.1 0 _ _ s.property⟩ : H1SymbolFiber Obar 0 i _ _ _)) (fun _ _ hr => Quot.sound (by simpa [h4el_conjModPt_invol] using hFiberConjInv hr))) he⟩)
      left_inv := fun x => Quot.inductionOn x fun r => Quot.sound
        ⟨r.U, r.W, r.lift, r.at_point, by simp [h4el_conjPhaseSet_invol], Set.Subset.rfl, by simp [h4el_opConjModDom_invol], Set.Subset.rfl,
          r.rep, r.rep, by simp [h4el_opModSecConj_invol]; exact h4el_modEq_refl _, h4el_modEq_refl _, rfl⟩
      right_inv := fun x => Quot.inductionOn x fun r => Quot.sound
        ⟨r.U, r.W, r.lift, r.at_point, by simp [h4el_conjPhaseSet_invol], Set.Subset.rfl, by simp [h4el_opConjModDom_invol], Set.Subset.rfl,
          r.rep, r.rep, by simp [h4el_opModSecConj_invol]; exact h4el_modEq_refl _, h4el_modEq_refl _, rfl⟩ }
  let mkLine : ∀ a : α, H1SlitProjectiveGermLineV1 (fun _ : MPt => Obar) (fun _ => (0 : MPt))
      (C0.index a) Set.univ (h4elConjQ ⁻¹' C0.V a) (fun _ v => opModSecConj (C0.standard a 0 (opModSecConj v))) := fun a =>
    let F := (C0.line a).frame
    let lineEquiv : MPt × H3ModQ → ℂ ≃ₗ[ℂ] ℂ := fun pt =>
      let c := star (F.line (0, h4elConjQ pt.2) 1)
      have hc : c ≠ 0 := star_ne_zero.mpr ((F.line (0, h4elConjQ pt.2)).map_ne_zero_iff.mpr one_ne_zero)
      { toFun := fun z => c * z, map_add' := mul_add c, map_smul' := fun r x => by simp [smul_eq_mul, mul_left_comm],
        invFun := fun z => c⁻¹ * z, left_inv := fun _ => by simp [← mul_assoc, inv_mul_cancel₀ hc],
        right_inv := fun _ => by simp [← mul_assoc, mul_inv_cancel₀ hc] }
    have hAnQ : ∀ {f : MPt × H3ModQ → ℂ}, AnalyticOnNhd ℂ f (C0.X a ×ˢ C0.V a) →
        AnalyticOnNhd ℂ (fun pt : MPt × H3ModQ => star (f (0, h4elConjQ pt.2))) (Set.univ ×ˢ (h4elConjQ ⁻¹' C0.V a)) := fun hf =>
      let hfBar := h4el_schwarz_an_C hC2a h4elConjQ (fun _ _ => by funext k; fin_cases k <;> simp [h4elConjQ])
        (fun _ _ => by funext k; fin_cases k <;> simp [h4elConjQ, Pi.smul_apply, smul_eq_mul])
        (fun _ => by simp [Pi.norm_def, Fin.univ_succ, h4elConjQ, max_comm]) h4el_cont_conjQ (C0.open_angle a)
        (fun q hq => (hf (0, q) ⟨hX0 a, hq⟩).comp (analyticAt_const.prod analyticAt_id))
      fun pt hpt => (hfBar pt.2 hpt.2).comp analyticAt_snd
    { frame := ⟨lineEquiv, by simpa [lineEquiv] using hAnQ F.line_analytic, fun pt => star (F.relativeSquare (0, h4elConjQ pt.2)),
        hAnQ F.relativeSquare_analytic, fun pt hpt => star_ne_zero.mpr (F.relativeSquare_ne _ ⟨hX0 a, hpt.2⟩),
        fun _ => star (F.baseFrame 0), fun _ _ => analyticAt_const, fun _ _ => star_ne_zero.mpr (F.baseFrame_ne 0 (hX0 a))⟩
      model := fun _ _ p hp => (germEquiv (C0.index a) p).trans (((C0.line a).model 0 (hX0 a) (h4elConjModPt p) ⟨hp.1, star_ne_zero.mpr hp.2⟩).trans
        { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star })
      model_reads := fun _ _ p hp v hW => by
        simpa [germEquiv, opModPrincipal, opModSecConj, h4elConjModPt] using congrArg star
          ((C0.line a).model_reads 0 (hX0 a) (h4elConjModPt p) ⟨hp.1, star_ne_zero.mpr hp.2⟩
            ⟨f1ConjPhaseSet v.U, opConjModDom v.W, hLift0 v.lift, by simpa [opConjModDom, h4elConjModPt, conjAngular] using v.at_point, ⟨opModSecConj v.rep.val, hTr.1.2.2.1 0 _ _ v.rep.property⟩⟩
            (fun _ hpt => ⟨by simpa [h4elConjQ, conjAngular] using (hW hpt).1, star_ne_zero.mp (hW hpt).2⟩)) }
  let C0bar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => Obar) (fun _ => (0 : MPt)) r0bar :=
    { index := C0.index, X := fun _ => Set.univ, V := fun a => h4elConjQ ⁻¹' C0.V a,
      open_base := fun _ => isOpen_univ, open_angle := fun a => (C0.open_angle a).preimage h4el_cont_conjQ,
      standard := fun a _ v => opModSecConj (C0.standard a 0 (opModSecConj v)), line := mkLine,
      lift := fun a _ _ => by
        obtain ⟨U, hL⟩ := C0.lift a 0 (hX0 a)
        have hEq : opConjModDom (h1SymbolCone (C0.V a)) = h1SymbolCone (h4elConjQ ⁻¹' C0.V a) := by
          ext ⟨q, t⟩; simp [opConjModDom, h1SymbolCone, conjAngular, h4elConjQ]
        exact ⟨f1ConjPhaseSet U, by simpa [hEq] using h4el_conj_liftInv hL⟩,
      cover := fun _ i q hq => let ⟨a, hi, _, hqV⟩ := C0.cover 0 i ![star (q 1), star (q 0)] hq; ⟨a, hi, Set.mem_univ _, hqV⟩,
      flat := fun _ I z => star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)),
      flat_iso := fun _ ⟨a, _⟩ => by
        have hIso := C0.flat_iso 0 ⟨a, hX0 a⟩
        exact ⟨fun I z hz => by
            obtain ⟨r, hr, hLoc⟩ := hIso.1 (conjConeCoverIdx I) (conjQuadricPt z) (h4el_conjQuadric_slit.mpr hz)
            exact ⟨r, hr, fun y hy hd => congrArg star (hLoc _ (h4el_conjQuadric_slit.mpr hy) (by rwa [h4el_conjQuad_dist]))⟩,
          fun _ _ hz => star_ne_zero.mpr (hIso.2.1 _ _ (h4el_conjQuadric_slit.mpr hz)),
          fun _ _ _ hz => by
            simpa [Obar, conjOpTuple, h4el_sigma_zero, f1TrivialConeLocalSystem, star_mul', mul_comm] using congrArg star
              (hIso.2.2 _ _ _ ⟨h4el_conjQuadric_slit.mpr hz.1, h4el_conjQuadric_slit.mpr hz.2⟩)⟩,
      square := fun a b _ _ p hp hqa hqb => by
        have hp' : h4elConjModPt p ∈ opModDomOv O 0 (C0.index a) (C0.index b) := by simpa [h4el_sigma_zero] using h4el_conj_domOv hp
        have hSq := C0.square a b 0 ⟨hX0 a, hX0 b⟩ (h4elConjModPt p) hp' hqa
          (by simpa [Obar, conjOpTuple, h4el_p1p1Coord_conj, h4elConjQ, conjAngular] using hqb)
        have hJac := h4el_h1RootRelJac_conj (O.modPatch (C0.index a)) (O.modPatch (C0.index b)) p.1 hp.2.1 hp.2.2.1
        exact ⟨by simpa [Obar, conjOpTuple, h4el_sigma_zero, sq, star_mul'] using congrArg star hSq.1,
          by simpa [mkLine, Obar, conjOpTuple, h4el_sigma_zero, h4elConjQ, h4el_p1p1Coord_conj, conjAngular, hJac, star_mul', mul_comm] using congrArg star hSq.2.1,
          by simpa [mkLine, Obar, conjOpTuple, h4el_sigma_zero, star_mul', mul_comm] using congrArg star hSq.2.2.1,
          by simpa [Obar, conjOpTuple, h4el_sigma_zero, star_mul', mul_comm] using congrArg star hSq.2.2.2⟩,
      angular := fun a b s _ _ Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv => by
        have hAng : ∀ (c : α) (pt : (ℂ × ℂ) × ℂ) (hr : pt ∈ h1SymbolCone (h4elConjQ ⁻¹' C0.V c)) (r : H1RootGermRepV1 Obar 0 (C0.index c) pt),
            h1GermAngularReadV1 (mkLine c) s (Set.mem_univ s) pt hr (Quot.mk _ r) =
              star (h1GermAngularReadV1 (C0.line c) 0 (hX0 c) (h4elConjModPt pt) ⟨hr.1, star_ne_zero.mpr hr.2⟩
                (Quot.mk _ ⟨f1ConjPhaseSet r.U, opConjModDom r.W, hLift0 r.lift, by simpa [opConjModDom, h4elConjModPt, conjAngular] using r.at_point, ⟨opModSecConj r.rep.val, hTr.1.2.2.1 0 _ _ r.rep.property⟩⟩)) := by
          intro c pt hr r
          change star ((C0.line c).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 pt)) 1) * star _ = _; rw [← star_mul']; congr 1
          have hLin : ∀ z : ℂ, (C0.line c).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 pt)) z = (C0.line c).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 pt)) 1 * z :=
            fun z => by simpa [smul_eq_mul, mul_comm] using ((C0.line c).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 pt))).map_smul z 1
          have hAngPt : h1ProjectiveAngleV1 (h4elConjModPt pt) = h4elConjQ (h1ProjectiveAngleV1 pt) := by
            ext k; fin_cases k <;> simp [h1ProjectiveAngleV1, h4elConjQ, conjAngular]
          unfold h1GermAngularReadV1; rw [hAngPt]; exact (hLin _).symm
        have hAng0 := C0.angular a b 0 (hX0 a) (hX0 b) (f1ConjPhaseSet Ua) (f1ConjPhaseSet Ub) (opConjModDom Wa) (opConjModDom Wb)
          (by simpa [h4el_sigma_zero] using h4el_conj_ovPair hOv) (hLift0 La) (hLift0 Lb)
          (fun _ h => ⟨by simpa [h4elConjQ, conjAngular] using (hWa h).1, star_ne_zero.mp (hWa h).2⟩)
          (fun _ h => ⟨by simpa [h4elConjQ, conjAngular] using (hWb h).1, star_ne_zero.mp (hWb h).2⟩)
          (h4elConjModPt pa) (h4elConjModPt pb) (by simpa [Obar, conjOpTuple, h4el_p1p1Coord_conj, h4elConjModPt, conjAngular] using congrArg conjAngular hCoord)
          (by simpa [opConjModDom, h4elConjModPt, conjAngular] using ha) (by simpa [opConjModDom, h4elConjModPt, conjAngular] using hb)
          ⟨ra.1, star_ne_zero.mpr ra.2⟩ ⟨rb.1, star_ne_zero.mpr rb.2⟩ ⟨opModSecConj v.val, hTr.1.2.2.1 0 _ _ v.property⟩
          (by simpa [Obar, conjOpTuple, h4el_sigma_zero, h4el_opModSecConj_invol] using hTr.1.2.2.1 0 _ _ hv)
        rw [hAng a pa ra _, hAng b pb rb _]
        simpa [Obar, conjOpTuple, h4el_sigma_zero, h4el_opModSecConj_invol, star_mul', mul_comm] using congrArg star hAng0 }
  refine ⟨C0bar, ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, ?_, fun _ _ => by simp [C0bar, mkLine, h4elConjQ], fun _ _ _ => rfl, fun a s hs p hp v hWsub => by
    change star ((C0.line a).frame.line (0, h4elConjQ (h1ProjectiveAngleV1 p)) 1) * _ = _
    rw [(C0bar.line a).model_reads s hs p hp v hWsub]
    simp only [C0bar, opModPrincipal, opModSecConj, ← star_mul]; congr 1; exact mul_comm _ _⟩
  · intro a _ W hWo hWsub
    let W0 : Set H3ModQ := h4elConjQ ⁻¹' W
    have hEq : opConjModDom (h1SymbolCone W) = h1SymbolCone W0 := by ext ⟨q, t⟩; simp [opConjModDom, h1SymbolCone, W0, conjAngular, h4elConjQ]
    have hEqInv : opConjModDom (h1SymbolCone W0) = h1SymbolCone W := by rw [← hEq, h4el_opConjModDom_invol]
    have hSt := hStd0 a (hX0 a) W0 (hWo.preimage h4el_cont_conjQ) (fun _ hq => by simpa [C0bar, h4el_conjQ_invol] using hWsub hq)
    exact ⟨fun v hv => hEqInv ▸ hTr.1.2.2.1 0 _ _ (hSt.1 _ (hEq ▸ hTr.1.2.2.1 0 _ _ hv)),
      fun b v hv k ⟨q, t⟩ hqt => by
        have hqt0 : (conjAngular q, star t) ∈ h1SymbolCone W0 :=
          hEq ▸ (by simpa [opConjModDom, conjAngular] using hqt : (conjAngular q, star t) ∈ opConjModDom (h1SymbolCone W))
        simpa [C0bar, opModSecConj, opModSmul, h4el_opModSecConj_smul] using congrArg star (hSt.2 (star b) _ (hEq ▸ hTr.1.2.2.1 0 _ _ hv) k (conjAngular q, star t) hqt0)⟩
  · intro hF
    have hCal : conjQuadricPt f1CalibratedConePt = f1CalibratedConePt := by simp [f1CalibratedConePt, conjQuadricPt]
    simpa [C0bar, Obar, conjOpTuple, h4el_sigma_zero, conjConeCoverIdx, hCal] using congrArg star hF


end ConjugationFunctor

theorem S_h_4c2d_conj_op_and_root_atlas_v1_v1
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_4c2d_conj_op_and_root_atlas_v1 :=
  ⟨fun hO => h4el_conjOpTuple_admitted hTr hC2a hB2a h57 hO,
   fun C0 hStd0 hX0 => h4el_conjRootAtlas hTr hC2a C0 hStd0 hX0⟩

end ProjectiveTwistorEinsteinGerms.Cards
