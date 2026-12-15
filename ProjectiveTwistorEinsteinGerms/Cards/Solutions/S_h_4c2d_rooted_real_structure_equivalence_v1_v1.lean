module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5d_coupled_lorentz_op_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d_flat_and_witnesses_v1
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1a. Compact `f1Z`, `opMod`, Conjugation, Accessors, and Root-Germ Primitives -/

section F1Z
variable {U V D1 D2 D3 D_src D_tgt : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {m n l : ℤ} {P Q R S T A P1 P2 Q1 Q2 Z1 Z2 : F1ZSym} {u v w : OpModSec} {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}

private lemma h4re_eqOn_refl (P : F1ZSym) : f1ZEqOn U P P := fun _ _ _ => rfl
private lemma h4re_eqOn_symm (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm
private lemma h4re_eqOn_trans (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R := fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma h4re_eqOn_mono (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q := fun d q hq => h d q (hsub hq)
private lemma h4re_modEq_refl (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma h4re_modEq_symm (h : opModEqOn W u v) : opModEqOn W v u := fun d p hp => (h d p hp).symm
private lemma h4re_modEq_trans (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w := fun d p hp => (h1 d p hp).trans (h2 d p hp)
private lemma h4re_calObj (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_modAt0 (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)

private lemma h4re_O_OOp (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i j, IsOpen (O.OOp i j) ∧ f1IsConic (O.OOp i j) ∧ O.OOp i j ⊆ O.UOp i := hO.1.2.1
private lemma h4re_O_O3 (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i j k, IsOpen (O.O3Op i j k) ∧ f1IsConic (O.O3Op i j k) ∧ O.O3Op i j k ⊆ O.OOp i j ∧ O.O3Op i j k ⊆ O.OOp i k := hO.1.2.2.1
private lemma h4re_O_COp (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i j k, f1ZIsAnalytic 0 (O.O3Op i j k) (O.COp i j k) ∧ f1FirstUnitClass (O.O3Op i j k) (O.COp i j k) ∧
      f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp i j k)) (O.COp i j k)) f1ZOne ∧
      f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (O.COp i j k) (f1ZAdjoint 0 (O.COp i j k))) f1ZOne := hO.1.2.2.2.2.2.2.2.1
private lemma h4re_O_assoc (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i j k m P, f1ZIsAnalytic m (O.UOp k) P →
      f1ZEqOn (O.O3Op i j k) (O.phiOp i j (O.phiOp j k P))
        (f1ZProd m 0 (f1ZProd 0 m (O.COp i j k) (O.phiOp i k P)) (f1ZAdjoint 0 (O.COp i j k))) := hO.1.2.2.2.2.2.2.2.2.1
private lemma h4re_O_darboux (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i, ∀ y ∈ O.UY i, ∀ w : Fin 5 → ℂ, O.alphaY i y w = p81ContactForm y w := hO.2.2.2.1
private lemma h4re_O_p0 (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i, O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1
private lemma h4re_O_symp (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i j, Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
      Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) := hO.2.2.2.2.2.1
private lemma h4re_O_symp3 (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i j k, Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O3Op i j k) (O.OOp j k) := hO.2.2.2.2.2.2.1
private lemma h4re_M_act {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P1 P2 m1 m2, OpModDomLiftsInto O x i U W →
      f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      f1ZEqOn U P1 P2 → opModEqOn W m1 m2 → opModEqOn W (O.modAct x i P1 m1) (O.modAct x i P2 m2) := hM.2.2.2.2.1
private lemma h4re_M_cong {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P v, OpModDomLiftsInto O x i U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (O.modAct x i P v) := hM.2.2.2.2.2.1
private lemma h4re_M_one {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W d v, OpModDomLiftsInto O x i U W → opModIsAnalytic d W v →
      opModEqOn W (O.modAct x i f1ZOne v) v := hM.2.2.2.2.2.2.1
private lemma h4re_M_mul {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m1 m2 d P Q v, OpModDomLiftsInto O x i U W →
      f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (O.modAct x i (f1ZProd m1 m2 P Q) v) (O.modAct x i P (O.modAct x i Q v)) := hM.2.2.2.2.2.2.2.1
private lemma h4re_M_add {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d P m1 m2, OpModDomLiftsInto O x i U W →
      f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      opModEqOn W (O.modAct x i P (opModAdd m1 m2)) (opModAdd (O.modAct x i P m1) (O.modAct x i P m2)) := hM.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_M_smul {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i U W m d (c : ℂ) P v, OpModDomLiftsInto O x i U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (O.modAct x i P (opModSmul c v)) (opModSmul c (O.modAct x i P v)) := hM.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_M_tau {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i j W_src W_tgt, OpModOvPair O x i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 →
        opModEqOn W_tgt (O.tauMod x i j m1) (O.tauMod x i j m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (O.tauMod x i j (opModAdd m1 m2)) (opModAdd (O.tauMod x i j m1) (O.tauMod x i j m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (O.tauMod x i j (opModSmul c v)) (opModSmul c (O.tauMod x i j v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (O.tauMod x i j v)) := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_M_tauSemi {x : MPt} (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i j U_src U_tgt W_src W_tgt, OpModOvPair O x i j W_src W_tgt →
      OpModDomLiftsInto O x j U_src W_src → OpModDomLiftsInto O x i U_tgt W_tgt →
      U_tgt ⊆ O.OOp i j → Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (O.tauMod x i j (O.modAct x j P v)) (O.modAct x i (O.phiOp i j P) (O.tauMod x i j v)) := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_G5d_conjObj (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) :
    ∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Λ O →
      IsCalibratedAffineObject (star Λ) (conjCalibratedAffineTuple (opToCalibratedAffine O)) ∧
      conjCalibratedAffineTuple (conjCalibratedAffineTuple (opToCalibratedAffine O)) = opToCalibratedAffine O ∧
      (∀ (g : MetricField), CalibratedAffineRecovers (opToCalibratedAffine O) g →
        CalibratedAffineRecovers (conjCalibratedAffineTuple (opToCalibratedAffine O)) (conjMetric g)) := hG5d.2.1.2.1
private lemma h4re_G5d_conjAna (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) :
    ∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P) := hG5d.1.2.2.2.2.2.2.1
private lemma h4re_G5d_conjProd (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) :
    ∀ (m n : ℤ) (U : Set F1PhasePt) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q)) (f1ZProd m n (f1ZConj P) (f1ZConj Q)) := hG5d.1.2.2.2.2.2.2.2.2.1
private lemma h4re_G5d_conjAdj (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) :
    ∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P)) (f1ZAdjoint m (f1ZConj P)) := hG5d.1.2.2.2.2.2.2.2.2.2.1

private lemma h4re_conjVec_invol {k : ℕ} (v : Fin k → ℂ) : conjVec (conjVec v) = v := by funext i; simp [conjVec]
private lemma h4re_conjAngular_invol (q : ℂ × ℂ) : conjAngular (conjAngular q) = q := by ext <;> simp [conjAngular]
private lemma h4re_conjAtlasPt_invol {k : ℕ} (p : ι × (Fin k → ℂ)) : conjAtlasPt (conjAtlasPt p) = p := by ext <;> simp [conjAtlasPt, h4re_conjVec_invol]
private lemma h4re_conjPhase_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by ext ⟨y, p⟩; simp [f1ConjPhaseSet, h4re_conjVec_invol]
private lemma h4re_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext a; simp [LorentzWavePair.sigma]
private lemma h4re_cont_sigma : Continuous LorentzWavePair.sigma := continuous_pi fun a => Complex.continuous_conj.comp (continuous_apply a.swap)
private lemma h4re_cont_conjVec {k : ℕ} : Continuous (@conjVec k) := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
private lemma h4re_conjPhase_open (hU : IsOpen U) : IsOpen (f1ConjPhaseSet U) := hU.preimage ((h4re_cont_conjVec.comp continuous_fst).prodMk (h4re_cont_conjVec.comp continuous_snd))
private lemma h4re_conjPhase_conic (hU : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have hsm : conjVec (c • q.2) = star c • conjVec q.2 := by funext i; simp [conjVec]
  simpa [f1ConjPhaseSet, hsm] using hU (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
private lemma h4re_conjModDom_open (hW : IsOpen W) : IsOpen (opConjModDom W) :=
  hW.preimage (((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk (Complex.continuous_conj.comp continuous_snd))
private lemma h4re_conjModDom_conic (hW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    ∀ pt ∈ opConjModDom W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W :=
  fun pt hpt => ⟨fun ht => (hW _ hpt).1 (by simp [ht]), fun c hc => by simpa [opConjModDom, mul_comm] using (hW _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩
private lemma h4re_f1ZConj_eqOn (h : f1ZEqOn U P Q) : f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) := fun d q hq => congrArg star (h d (conjVec q.1, conjVec q.2) hq)
private lemma h4re_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by funext r y p; have hle : m - (r : ℤ) ≤ m := (by omega); simp [f1ToDrop, f1OfDrop, hle]

private lemma h4re_an_mono (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hVo, hVc, fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩, fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hsub)⟩
private lemma h4re_one_an (hUo : IsOpen U) (hUc : f1IsConic U) : f1ZIsAnalytic 0 U f1ZOne :=
  ⟨fun _ hd _ _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hUo, hUc, fun r => by
    by_cases hr : r = 0
    · subst hr; exact ⟨by rw [show f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) by funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]]; exact analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
    · exact ⟨by rw [show f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) by funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]]; exact analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩,
   fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => if hr : r = 0 then by subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne] else by simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩⟩
private lemma h4re_prod_an (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) : f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
  ⟨fun _ hd _ _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], by rw [f1ZProd, h4re_f1ToDrop_ofDrop]; exact (hF1.1 U m n 0 _ _ (f1ToDrop 0 f1ZOne) hP.2 hQ.2 (h4re_one_an hP.2.1 hP.2.2.1).2).2.2.2⟩
private lemma h4re_adj_an (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZAdjoint m P) :=
  ⟨fun _ hd _ _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], by rw [f1ZAdjoint, h4re_f1ToDrop_ofDrop]; exact (hF1.2.2.1 U m m _ _ hP.2 hP.2).1⟩
private lemma h4re_prod_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R) (f1ZProd m (n + l) P (f1ZProd n l Q R)) := fun d q hq => by
  by_cases hd : d ≤ m + n + l
  · have hd' : d ≤ m + (n + l) := (by omega); have hto : (m + n + l - d).toNat = (m + (n + l) - d).toNat := by omega
    simp only [f1ZProd, f1OfDrop, hd, hd', ↓reduceIte, h4re_f1ToDrop_ofDrop, hto]; exact (hF1.1 U m n l _ _ _ hP.2 hQ.2 hR.2).2.2.1 _ q hq
  · have hd' : ¬ d ≤ m + (n + l) := (by omega); simp [f1ZProd, f1OfDrop, hd, hd']
private lemma h4re_prod_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := fun d q hq => by
  have h1 := h4re_one_an hP.2.1 hP.2.2.1; have h1d : f1ToDrop 0 f1ZOne = f1DropOne := h4re_f1ToDrop_ofDrop 0 f1DropOne
  by_cases hd : d ≤ m
  · simpa [f1ZProd, f1OfDrop, zero_add, hd, h1d, f1ToDrop, show m - ((m - d).toNat : ℤ) = d by omega] using (hF1.1 U m 0 0 _ _ _ hP.2 h1.2 h1.2).1 (m - d).toNat q hq
  · simp [f1ZProd, f1OfDrop, zero_add, hd, hP.1 d (not_le.mp hd) q hq]
private lemma h4re_prod_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := fun d q hq => by
  have h1 := h4re_one_an hP.2.1 hP.2.2.1; have h1d : f1ToDrop 0 f1ZOne = f1DropOne := h4re_f1ToDrop_ofDrop 0 f1DropOne
  by_cases hd : d ≤ m
  · simpa [f1ZProd, f1OfDrop, add_zero, hd, h1d, f1ToDrop, show m - ((m - d).toNat : ℤ) = d by omega] using (hF1.1 U m 0 0 _ _ _ hP.2 h1.2 h1.2).2.1 (m - d).toNat q hq
  · simp [f1ZProd, f1OfDrop, add_zero, hd, hP.1 d (not_le.mp hd) q hq]
private lemma h4re_prod_top (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1ZProd m n P Q (m + n) q.1 q.2 = P m q.1 q.2 * Q n q.1 q.2 := by
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma h4re_adj_invol (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := fun d q hq => by
  by_cases hd : d ≤ m
  · simpa [f1ZAdjoint, f1OfDrop, hd, h4re_f1ToDrop_ofDrop, f1ToDrop, show m - ((m - d).toNat : ℤ) = d by omega] using (hF1.2.2.1 U m m _ _ hP.2 hP.2).2.2.1 (m - d).toNat q hq
  · simp [f1ZAdjoint, f1OfDrop, hd, hP.1 d (not_le.mp hd) q hq]
private lemma h4re_adj_prod (hF1 : T_f_1_local_model_and_finite_descent_v1) (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q)) (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := fun d q hq => by
  by_cases hd : d ≤ m + n
  · have hd' : d ≤ n + m := (by omega); have hto : (m + n - d).toNat = (n + m - d).toNat := by omega
    simpa [f1ZAdjoint, f1ZProd, f1OfDrop, hd, hd', h4re_f1ToDrop_ofDrop, hto] using (hF1.2.2.1 U m n _ _ hP.2 hQ.2).2.2.2.1 (m + n - d).toNat q hq
  · have hd' : ¬ d ≤ n + m := (by omega); simp [f1ZAdjoint, f1ZProd, f1OfDrop, hd, hd']

private lemma h4re_iterDir_congr (hUo : IsOpen U) (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ} (heq : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, (fun h : F1PhasePt → ℂ => fun q => fderiv ℂ h q v)^[k] f q = (fun h : F1PhasePt → ℂ => fun q => fderiv ℂ h q v)^[k] g q :=
  Nat.rec heq (fun _ ih q hq => by simpa [Function.iterate_succ_apply'] using congrArg (fun L => L v) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, ih⟩))) k
private lemma h4re_iterY_congr (hUo : IsOpen U) (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ} (h : ∀ w ∈ U, f w = g w) : ∀ w ∈ U, f1IterY α f w = f1IterY α g w :=
  h4re_iterDir_congr hUo (Pi.single 2 1, 0) (α 2) (h4re_iterDir_congr hUo (Pi.single 1 1, 0) (α 1) (h4re_iterDir_congr hUo (Pi.single 0 1, 0) (α 0) h))
private lemma h4re_iterP_congr (hUo : IsOpen U) (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ} (h : ∀ w ∈ U, f w = g w) : ∀ w ∈ U, f1IterP α f w = f1IterP α g w :=
  h4re_iterDir_congr hUo (0, Pi.single 2 1) (α 2) (h4re_iterDir_congr hUo (0, Pi.single 1 1) (α 1) (h4re_iterDir_congr hUo (0, Pi.single 0 1) (α 0) h))
private lemma h4re_prod_congr (hUo : IsOpen U) (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) : f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := fun d q hq => by
  by_cases hd : d ≤ m + n
  · simp only [f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [h4re_iterP_congr hUo _ (f := f1Piece (f1ToDrop m P1) r) (g := f1Piece (f1ToDrop m P2) r) (fun w hw => hP (m - r) w hw) (q.1, q.2) hq,
        h4re_iterY_congr hUo _ (f := f1Piece (f1ToDrop n Q1) s) (g := f1Piece (f1ToDrop n Q2) s) (fun w hw => hQ (n - s) w hw) (q.1, q.2) hq]
  · simp [f1ZProd, f1OfDrop, hd]
private lemma h4re_adj_congr (hUo : IsOpen U) (hUc : f1IsConic U) (hP : f1ZEqOn U P Q) : f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m Q) := fun d q hq => by
  by_cases hd : d ≤ m
  · simp only [f1ZAdjoint, f1OfDrop, hd, ↓reduceIte, f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [h4re_iterP_congr hUo _ (f := f1IterY _ (f1NegMom (f1Piece (f1ToDrop m P) r))) (g := f1IterY _ (f1NegMom (f1Piece (f1ToDrop m Q) r)))
      (h4re_iterY_congr hUo _ (f := f1NegMom (f1Piece (f1ToDrop m P) r)) (g := f1NegMom (f1Piece (f1ToDrop m Q) r)) fun z hz => hP (m - r) (z.1, -z.2) (by simpa [neg_one_smul] using hUc z hz (-1) (by norm_num))) (q.1, q.2) hq]
  · simp [f1ZAdjoint, f1OfDrop, hd]

private lemma h4re_adj_one (hF1 : T_f_1_local_model_and_finite_descent_v1) (hUo : IsOpen U) (hUc : f1IsConic U) : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := fun d q hq => by
  by_cases hd : d ≤ 0
  · have h1 := h4re_one_an hUo hUc; have h1d : f1ToDrop 0 f1ZOne = f1DropOne := h4re_f1ToDrop_ofDrop 0 f1DropOne; have h1' : f1DropIsAnalytic 0 U f1DropOne := h1d ▸ h1.2
    rw [f1ZAdjoint, f1OfDrop]; simp only [hd, ↓reduceIte, h1d]; rw [f1ZOne, f1OfDrop]; simp only [hd, ↓reduceIte]; exact (hF1.2.2.1 U 0 0 f1DropOne f1DropOne h1' h1').2.1 (0 - d).toNat q hq
  · simp [f1ZAdjoint, f1ZOne, f1OfDrop, hd]
private lemma h4re_one_unit (hF1 : T_f_1_local_model_and_finite_descent_v1) (hUo : IsOpen U) (hUc : f1IsConic U) : g5IsNormalizedUnitary U f1ZOne :=
  let h1 := h4re_one_an hUo hUc; let ha := h4re_adj_one hF1 hUo hUc
  ⟨h1, ⟨h1.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩, h4re_eqOn_trans (h4re_prod_congr hUo ha (h4re_eqOn_refl _)) (h4re_prod_one_left hF1 h1), h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) ha) (h4re_prod_one_right hF1 h1)⟩
private lemma h4re_unit_mono (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hT : g5IsNormalizedUnitary U T) : g5IsNormalizedUnitary V T :=
  ⟨h4re_an_mono hVo hVc hsub hT.1, ⟨fun d hd q hq => hT.2.1.1 d hd q (hsub hq), fun q hq => hT.2.1.2 q (hsub hq)⟩, h4re_eqOn_mono hsub hT.2.2.1, h4re_eqOn_mono hsub hT.2.2.2⟩
private lemma h4re_unit_adj (hF1 : T_f_1_local_model_and_finite_descent_v1) (hT : g5IsNormalizedUnitary U T) : g5IsNormalizedUnitary U (f1ZAdjoint 0 T) :=
  let ha := h4re_adj_an hF1 hT.1
  ⟨ha, ⟨ha.1, fun q hq => by have h0 := hT.2.1.2 q hq; simpa [f1ZAdjoint, f1OfDrop, f1ToDrop, h0] using (hF1.2.2.1 U 0 0 _ _ hT.1.2 hT.1.2).2.2.2.2.1 q hq⟩,
   h4re_eqOn_trans (h4re_prod_congr hT.1.2.1 (h4re_adj_invol hF1 hT.1) (h4re_eqOn_refl _)) hT.2.2.2, h4re_eqOn_trans (h4re_prod_congr hT.1.2.1 (h4re_eqOn_refl _) (h4re_adj_invol hF1 hT.1)) hT.2.2.1⟩
private lemma h4re_unit_prod (hF1 : T_f_1_local_model_and_finite_descent_v1) (hS : g5IsNormalizedUnitary U S) (hT : g5IsNormalizedUnitary U T) : g5IsNormalizedUnitary U (f1ZProd 0 0 S T) := by
  have hST : f1ZIsAnalytic 0 U (f1ZProd 0 0 S T) := h4re_prod_an hF1 hS.1 hT.1; have hSa := h4re_adj_an hF1 hS.1; have hTa := h4re_adj_an hF1 hT.1; have hUo := hS.1.2.1
  exact ⟨hST, ⟨hST.1, fun q hq => by change f1ZProd 0 0 S T (0 + 0) q.1 q.2 = 1; rw [h4re_prod_top, hS.2.1.2 q hq, hT.2.1.2 q hq, mul_one]⟩,
    h4re_eqOn_trans (h4re_prod_congr hUo (h4re_adj_prod hF1 hS.1 hT.1) (h4re_eqOn_refl _)) (h4re_eqOn_trans (h4re_prod_assoc hF1 hTa hSa hST) (h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_eqOn_symm (h4re_prod_assoc hF1 hSa hS.1 hT.1)))
      (h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_prod_congr hUo hS.2.2.1 (h4re_eqOn_refl _))) (h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_prod_one_left hF1 hT.1)) hT.2.2.1)))),
    h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_adj_prod hF1 hS.1 hT.1)) (h4re_eqOn_trans (h4re_prod_assoc hF1 hS.1 hT.1 (h4re_prod_an hF1 hTa hSa)) (h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_eqOn_symm (h4re_prod_assoc hF1 hT.1 hTa hSa)))
      (h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_prod_congr hUo hT.2.2.2 (h4re_eqOn_refl _))) (h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_prod_one_left hF1 hSa)) hS.2.2.2))))⟩
private lemma h4re_unit_map (hF1 : T_f_1_local_model_and_finite_descent_v1) {phi : F1ZSym → F1ZSym} {Phi : F1PhasePt → F1PhasePt}
    (hphi : f1IsLocalOpMap D_src D_tgt phi (fun f q => f (Phi q))) (hM : Set.MapsTo Phi D_tgt D_src) (hT : g5IsNormalizedUnitary D_src T) : g5IsNormalizedUnitary D_tgt (phi T) :=
  let h1 := hphi.2.2.2.2.1 0 T hT.1; let hUo := h1.1.2.1; let hTa := h4re_adj_an hF1 hT.1
  ⟨h1.1, ⟨h1.1.1, fun q hq => by simpa [f1Principal] using (h1.2 q hq).trans (hT.2.1.2 _ (hM hq))⟩,
   h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_symm (hphi.2.2.2.2.2.2 0 T hT.1)) (h4re_eqOn_refl _)) (h4re_eqOn_trans (h4re_eqOn_symm (hphi.2.2.2.2.2.1 0 0 _ _ hTa hT.1)) (h4re_eqOn_trans (hphi.1 _ _ hT.2.2.1) hphi.2.1)),
   h4re_eqOn_trans (h4re_prod_congr hUo (h4re_eqOn_refl _) (h4re_eqOn_symm (hphi.2.2.2.2.2.2 0 T hT.1))) (h4re_eqOn_trans (h4re_eqOn_symm (hphi.2.2.2.2.2.1 0 0 _ _ hT.1 hTa)) (h4re_eqOn_trans (hphi.1 _ _ hT.2.2.2) hphi.2.1))⟩
private lemma h4re_g5Ad_one (hF1 : T_f_1_local_model_and_finite_descent_v1) (hA : f1ZIsAnalytic m U A) : f1ZEqOn U (g5Ad f1ZOne m A) A :=
  h4re_eqOn_trans (h4re_prod_congr hA.2.1 (h4re_prod_one_left hF1 hA) (h4re_adj_one hF1 hA.2.1 hA.2.2.1)) (h4re_prod_one_right hF1 hA)
private lemma h4re_g5Ad_comp (hF1 : T_f_1_local_model_and_finite_descent_v1) (hS : f1ZIsAnalytic 0 U S) (hT : f1ZIsAnalytic 0 U T) (hA : f1ZIsAnalytic m U A) : f1ZEqOn U (g5Ad S m (g5Ad T m A)) (g5Ad (f1ZProd 0 0 S T) m A) := by
  unfold g5Ad; have hTA : f1ZIsAnalytic m U (f1ZProd 0 m T A) := by simpa using h4re_prod_an hF1 hT hA
  have hSTA : f1ZIsAnalytic m U (f1ZProd 0 m S (f1ZProd 0 m T A)) := by simpa using h4re_prod_an hF1 hS hTA
  exact h4re_eqOn_trans (h4re_prod_congr hA.2.1 (h4re_eqOn_symm (by simpa [zero_add, add_zero] using h4re_prod_assoc hF1 hS hTA (h4re_adj_an hF1 hT))) (h4re_eqOn_refl _))
    (h4re_eqOn_trans (by simpa [add_zero] using h4re_prod_assoc hF1 hSTA (h4re_adj_an hF1 hT) (h4re_adj_an hF1 hS)) (h4re_prod_congr hA.2.1 (h4re_eqOn_symm (by simpa [zero_add] using h4re_prod_assoc hF1 hS hT hA)) (h4re_eqOn_symm (h4re_adj_prod hF1 hS hT))))
private lemma h4re_g5Ad_map (hF1 : T_f_1_local_model_and_finite_descent_v1) {phi : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hphi : f1IsLocalOpMap D_src D_tgt phi E) (hT : f1ZIsAnalytic 0 D_src T) (hA : f1ZIsAnalytic m D_src A) : f1ZEqOn D_tgt (phi (g5Ad T m A)) (g5Ad (phi T) m (phi A)) :=
  h4re_eqOn_trans (hphi.2.2.2.2.2.1 m 0 _ _ (by simpa using h4re_prod_an hF1 hT hA) (h4re_adj_an hF1 hT)) (h4re_prod_congr (hphi.2.2.2.2.1 0 T hT).1.2.1 (hphi.2.2.2.2.2.1 0 m _ _ hT hA) (hphi.2.2.2.2.2.2 0 T hT))

private lemma h4re_an_of_eqOn (hP : f1ZIsAnalytic m U P) (heq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => (heq d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => ?_⟩, fun K hK hKU => ?_⟩
  · exact ((hP.2.2.2.1 r).1 q hq).congr (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => heq (m - r) z hz)
  · rw [show f1Piece (f1ToDrop m Q) r (q.1, c • q.2) = f1Piece (f1ToDrop m P) r (q.1, c • q.2) from (heq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc)).symm,
        show f1Piece (f1ToDrop m Q) r q = f1Piece (f1ToDrop m P) r q from (heq (m - r) q hq).symm]
    exact (hP.2.2.2.1 r).2 q hq c hc
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun r q hq => by change ‖Q (m - r) q.1 q.2‖ ≤ _; rw [← heq (m - r) q (hKU hq)]; exact hG r q hq⟩

private lemma h4re_localOpMap_comp {phi1 phi2 : F1ZSym → F1ZSym} {Phi1 Phi2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 phi1 (fun f q => f (Phi1 q))) (h2 : f1IsLocalOpMap D2 D3 phi2 (fun f q => f (Phi2 q))) (hM2 : Set.MapsTo Phi2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => phi2 (phi1 P)) (fun f q => f (Phi1 (Phi2 q))) :=
  ⟨fun _ _ h => h2.1 _ _ (h1.1 _ _ h), h4re_eqOn_trans (h2.1 _ _ h1.2.1) h2.2.1, fun _ _ => h4re_eqOn_trans (h2.1 _ _ (h1.2.2.1 _ _)) (h2.2.2.1 _ _), fun c _ => h4re_eqOn_trans (h2.1 _ _ (h1.2.2.2.1 c _)) (h2.2.2.2.1 c _),
   fun m P hP => let ⟨h1a, h1p⟩ := h1.2.2.2.2.1 m P hP; let ⟨h2a, h2p⟩ := h2.2.2.2.2.1 m _ h1a; ⟨h2a, fun q hq => (h2p q hq).trans (h1p _ (hM2 hq))⟩,
   fun m n P Q hP hQ => h4re_eqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ)) (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1),
   fun m P hP => h4re_eqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP)) (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1)⟩

private lemma h4re_localOpMap_conj (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) {phi : F1ZSym → F1ZSym} {Phi : F1PhasePt → F1PhasePt} (hphi : f1IsLocalOpMap D1 D2 phi (fun f q => f (Phi q))) :
    f1IsLocalOpMap (f1ConjPhaseSet D1) (f1ConjPhaseSet D2) (fun P => f1ZConj (phi (f1ZConj P))) (fun f q => f (conjVec (Phi (conjVec q.1, conjVec q.2)).1, conjVec (Phi (conjVec q.1, conjVec q.2)).2)) := by
  have hc := hG5d.1
  refine ⟨fun _ _ h => h4re_f1ZConj_eqOn (hphi.1 _ _ (by simpa [h4re_conjPhase_invol] using h4re_f1ZConj_eqOn h)),
    by dsimp only; rw [hc.2.2.2.2.2.1]; exact h4re_eqOn_trans (h4re_f1ZConj_eqOn hphi.2.1) (by rw [hc.2.2.2.2.2.1]; exact h4re_eqOn_refl _),
    fun _ _ => by dsimp only; rw [hc.2.2.2.1]; exact h4re_eqOn_trans (h4re_f1ZConj_eqOn (hphi.2.2.1 _ _)) (by rw [hc.2.2.2.1]; exact h4re_eqOn_refl _),
    fun _ _ => by dsimp only; rw [hc.2.2.2.2.1]; exact h4re_eqOn_trans (h4re_f1ZConj_eqOn (hphi.2.2.2.1 _ _)) (by rw [hc.2.2.2.2.1, star_star]; exact h4re_eqOn_refl _),
    fun m P hP => let hPc : f1ZIsAnalytic m D1 (f1ZConj P) := by simpa [h4re_conjPhase_invol] using hc.2.2.2.2.2.2.1 m _ P hP
      let ⟨ha, hp⟩ := hphi.2.2.2.2.1 m _ hPc; ⟨hc.2.2.2.2.2.2.1 m D2 _ ha, fun q hq => by simpa only [f1Principal, f1ZConj, star_star, h4re_conjVec_invol] using congrArg star (hp (conjVec q.1, conjVec q.2) hq)⟩,
    fun m n P Q hP hQ => let hPc : f1ZIsAnalytic m D1 (f1ZConj P) := by simpa [h4re_conjPhase_invol] using hc.2.2.2.2.2.2.1 m _ P hP
      let hQc : f1ZIsAnalytic n D1 (f1ZConj Q) := by simpa [h4re_conjPhase_invol] using hc.2.2.2.2.2.2.1 n _ Q hQ
      h4re_eqOn_trans (h4re_f1ZConj_eqOn (h4re_eqOn_trans (hphi.1 _ _ (by simpa [h4re_conjPhase_invol] using hc.2.2.2.2.2.2.2.2.1 m n _ P Q hP hQ)) (hphi.2.2.2.2.2.1 m n _ _ hPc hQc))) (hc.2.2.2.2.2.2.2.2.1 m n D2 _ _ (hphi.2.2.2.2.1 m _ hPc).1 (hphi.2.2.2.2.1 n _ hQc).1),
    fun m P hP => let hPc : f1ZIsAnalytic m D1 (f1ZConj P) := by simpa [h4re_conjPhase_invol] using hc.2.2.2.2.2.2.1 m _ P hP
      h4re_eqOn_trans (h4re_f1ZConj_eqOn (h4re_eqOn_trans (hphi.1 _ _ (by simpa [h4re_conjPhase_invol] using hc.2.2.2.2.2.2.2.2.2.1 m _ P hP)) (hphi.2.2.2.2.2.2 m _ hPc))) (hc.2.2.2.2.2.2.2.2.2.1 m D2 _ (hphi.2.2.2.2.1 m _ hPc).1)⟩

private lemma h4re_rootGerm_unit_eq {x : MPt} {i : ι} (hMod : OpIsLocallyStandardModuleAtV2 O x) (hL : OpModDomLiftsInto O x i U W) (hP : f1ZIsAnalytic 0 U P) (hPU : f1FirstUnitClass U P) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W) (w : H1SymbolSection W) :
    ∃ hw' : opModIsAnalytic 0 W (O.modAct x i P w.val),
      (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p)) ⟨U, W, hL, hp, ⟨O.modAct x i P w.val, hw'⟩⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U, W, hL, hp, w⟩ ∧ opModPrincipal 0 (O.modAct x i P w.val) p.1 p.2 = opModPrincipal 0 w.val p.1 p.2 := by
  have hw' : opModIsAnalytic 0 W (O.modAct x i P w.val) := by simpa using hMod.2.2.2.2.2.1 i U W 0 0 P w.val hL hP w.property
  have hcont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) := (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hz : opModIsAnalytic 0 W (fun _ _ _ => (0 : ℂ)) := ⟨fun _ _ _ _ => rfl, hL.2.2.2.1.preimage hcont, fun qt hqt c hc => (hL.2.2.2.2.1 _ hqt).2 c hc, fun qt hqt => (hL.2.2.2.2.1 _ hqt).1, fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩, fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩
  have hP1 : f1Principal 0 P (h1SymbolSkyLift O x i p) = 1 := hPU.2 _ (hL.2.2.2.2.2.2 p hp).2
  refine ⟨hw', Quot.sound ⟨U, W, hL, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, ⟨O.modAct x i P w.val, hw'⟩, w, h4re_modEq_refl _, h4re_modEq_refl _,
    Quot.sound (H1SymbolFiberRel.balance P hP w ⟨_, hz⟩ (fun _ _ _ => by simp [opModAdd]) (fun _ _ _ => by simp [opModAdd, opModSmul, hP1]))⟩, hMod.2.2.2.2.2.2.2.2.2.2.2.2.1 i U W P w.val hL hP hPU w.property p hp⟩

private lemma h4re_conjOp_lifts (i : ι) (hL : OpModDomLiftsInto O 0 i U W) : OpModDomLiftsInto (conjOpTuple O) 0 i (f1ConjPhaseSet U) (opConjModDom W) := by
  refine ⟨h4re_conjPhase_open hL.1, h4re_conjPhase_conic hL.2.1, fun q hq => hL.2.2.1 hq, h4re_conjModDom_open hL.2.2.2.1, h4re_conjModDom_conic hL.2.2.2.2.1, fun pt hpt => by simpa [conjOpTuple, opConjModDom, h4re_sigma_zero] using hL.2.2.2.2.2.1 hpt, fun pt hpt => ?_⟩
  have ⟨hIn, hlift⟩ := hL.2.2.2.2.2.2 (conjAngular pt.1, star pt.2) hpt
  have hcoord : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 pt.1) i = conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i) := by
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4re_sigma_zero, h4re_conjVec_invol]
  refine ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4re_sigma_zero, h4re_conjVec_invol] using hIn, ?_⟩; rw [hcoord]
  have hcp : (conjVec (f1ContactToPhase (conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i)) pt.2).1, conjVec (f1ContactToPhase (conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i)) pt.2).2) =
      f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular pt.1)) i) (star pt.2) := by ext a <;> fin_cases a <;> simp [f1ContactToPhase, conjVec]
  simpa [f1ConjPhaseSet, hcp] using hlift

end F1Z

/-! ### 1b. Atlas & `CalibratedAffineComparisonGermEq` Algebra -/

section Atlas
variable {ι κ μ ν : Type} {n m : ℕ} {Lam Lam1 Lam2 Lam3 Lam4 : ℂ}
  {U U1 : ι → Set (Fin n → ℂ)} {O O1 : ι → ι → Set (Fin n → ℂ)} {phi phi1 : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
  {U2 : κ → Set (Fin m → ℂ)} {O2 : κ → κ → Set (Fin m → ℂ)} {phi2 : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
  {C C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {C3 : CalibratedAffineTuple μ} {C4 : CalibratedAffineTuple ν}

private lemma h4re_atlasSame_refl (hAt : IsHoloAtlas n U O phi) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p := ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩
private lemma h4re_atlasSame_symm (hAt : IsHoloAtlas n U O phi) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phi p q) : AtlasSame O phi q p := ⟨h.2 ▸ hAt.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h4re_atlasSame_trans (hAt : IsHoloAtlas n U O phi) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  ⟨(hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)).1, (hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)).2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma h4re_atlasSame_chart {p : ι × (Fin n → ℂ)} {i : ι} (hp : AtlasInChart O p i) : AtlasSame O phi p (i, atlasCoord phi p i) := ⟨hp, rfl⟩
private lemma h4re_atlasMapsTo_coord {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hAt1 : IsHoloAtlas n U1 O1 phi1) (hAt2 : IsHoloAtlas m U2 O2 phi2) (hf : ∀ p q, p.2 ∈ V p.1 → q.2 ∈ V q.1 → AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × (Fin n → ℂ)} {q : κ × (Fin m → ℂ)} {i : ι} {j : κ} (hp : AtlasInChart O1 p i) (hy : atlasCoord phi1 p i ∈ V i) (hq : AtlasInChart O2 q j)
    (hm : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧ atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j :=
  let ⟨_, hpp0, hp0V, hfq⟩ := hm; let h2 := h4re_atlasSame_trans hAt2 (hf _ _ hy hp0V (h4re_atlasSame_trans hAt1 (h4re_atlasSame_symm hAt1 (h4re_atlasSame_chart hp)) hpp0)) (h4re_atlasSame_trans hAt2 hfq (h4re_atlasSame_chart hq)); ⟨h2.1, h2.2⟩

private lemma h4re_isOpen_atlasInChart_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hAt : IsHoloAtlas n U O phi)
    {D : Set E} {g : E → ι × (Fin n → ℂ)} (hDo : IsOpen D) (hhol : IsAtlasHolOn O phi D g) (j : ι) :
    IsOpen {x | x ∈ D ∧ AtlasInChart O (g x) j} ∧ DifferentiableOn ℂ (fun x => atlasCoord phi (g x) j) {x | x ∈ D ∧ AtlasInChart O (g x) j} := by
  have hloc : ∀ x, x ∈ D ∧ AtlasInChart O (g x) j → (∀ᶠ x' in 𝓝 x, x' ∈ D ∧ AtlasInChart O (g x') j) ∧ DifferentiableAt ℂ (fun x' => atlasCoord phi (g x') j) x := by
    intro x ⟨hxD, hxIn⟩; obtain ⟨k, hkEv, hkD⟩ := hhol x hxD
    have hmem : atlasCoord phi (g x) k ∈ O k j := (h4re_atlasSame_trans hAt (h4re_atlasSame_symm hAt (h4re_atlasSame_chart hkEv.self_of_nhds)) (h4re_atlasSame_chart hxIn)).1
    have hpre : ∀ᶠ x' in 𝓝 x, atlasCoord phi (g x') k ∈ O k j := hkD.continuousAt.eventually ((hAt.2.1 k j).1.mem_nhds hmem)
    exact ⟨by filter_upwards [hDo.mem_nhds hxD, hkEv, hpre] with x' h1 h2 h3; exact ⟨h1, (hAt.2.2.2.2.2.2.1 (g x').1 k j (g x').2 h2 h3).1⟩,
      (((hAt.2.2.2.1 k j).differentiableAt ((hAt.2.1 k j).1.mem_nhds hmem)).comp x hkD).congr_of_eventuallyEq (by filter_upwards [hkEv, hpre] with x' h2 h3; exact (hAt.2.2.2.2.2.2.1 (g x').1 k j (g x').2 h2 h3).2.symm)⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun x hx => (hloc x hx).1, fun x hx => (hloc x hx).2.differentiableWithinAt⟩

private lemma h4re_preimage_nbhd {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)} {W2 : κ → Set (Fin m → ℂ)} {S1 : Set (ι × (Fin n → ℂ))} {S2 : Set (κ × (Fin m → ℂ))}
    (hAt2 : IsHoloAtlas m U2 O2 phi2) (hVo : ∀ i, IsOpen (V i) ∧ V i ⊆ U1 i) (hf : IsAtlasMapOn O1 phi1 O2 phi2 V f) (hW2 : IsAtlasNbhd U2 O2 phi2 W2 S2) (hS : ∀ p ∈ S1, ∃ q ∈ S2, AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    IsAtlasNbhd U1 O1 phi1 (fun i => {y ∈ V i | AtlasIn O2 phi2 W2 (f (i, y))}) S1 :=
  ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyV, q, hfq, hqW⟩ => by
      have hdom := h4re_isOpen_atlasInChart_hol hAt2 (hVo i).1 (g := fun x => f (i, x)) (fun z hz => hf.2 (i, z) hz) q.1
      filter_upwards [(hdom.2.continuousOn.isOpen_inter_preimage hdom.1 (hW2.1 q.1).1).mem_nhds ⟨⟨hyV, hfq.1⟩, by simpa only [Set.mem_preimage, atlasCoord, hfq.2] using hqW⟩] with z ⟨⟨hzV, hzk⟩, hzw⟩
      exact ⟨hzV, (q.1, atlasCoord phi2 (f (i, z)) q.1), ⟨hzk, rfl⟩, hzw⟩, fun _ h => (hVo i).2 h.1⟩,
   fun p hp => let ⟨q, hqS, p0, hpp0, hp0V, hfq⟩ := hS p hp; let ⟨q0, hqq0, hq0W⟩ := hW2.2 q hqS; ⟨p0, hpp0, hp0V, q0, h4re_atlasSame_trans hAt2 hfq hqq0, hq0W⟩⟩

private lemma h4re_nbhd_inter {W1 W2 : ι → Set (Fin n → ℂ)} {S : Set (ι × (Fin n → ℂ))} (hAt : IsHoloAtlas n U O phi) (hW1 : IsAtlasNbhd U O phi W1 S) (hW2 : IsAtlasNbhd U O phi W2 S) :
    ∃ W : ι → Set (Fin n → ℂ), IsAtlasNbhd U O phi W S ∧ ∀ p, AtlasIn O phi W p → AtlasIn O phi W1 p ∧ AtlasIn O phi W2 p :=
  ⟨fun i => {y ∈ W1 i | AtlasIn O phi W2 (i, y)},
   h4re_preimage_nbhd hAt hW1.1 ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, Filter.eventually_of_mem ((hW1.1 p.1).1.mem_nhds hp) (fun x hx => by rw [AtlasInChart, (hAt.2.2.1 p.1).1]; exact (hW1.1 p.1).2 hx),
     differentiableAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem ((hW1.1 p.1).1.mem_nhds hp) (fun x hx => (hAt.2.2.1 p.1).2 x ((hW1.1 p.1).2 hx)))⟩⟩
     hW2 (fun p hp => let ⟨p0, hpp0, hp0W⟩ := hW1.2 p hp; ⟨p, hp, p0, hpp0, hp0W, h4re_atlasSame_symm hAt hpp0⟩),
   fun _ ⟨q, hpq, hq1, r, hqr, hr2⟩ => ⟨⟨q, hpq, hq1⟩, ⟨r, h4re_atlasSame_trans hAt hpq hqr, hr2⟩⟩⟩

private lemma h4re_conj_atlasSame {p q : ι × (Fin 5 → ℂ)} : AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi (conjAtlasPt p) (conjAtlasPt q) ↔ AtlasSame C.O C.phi p q := by
  simp only [conjCalibratedAffineTuple, AtlasSame, conjAtlasPt, h4re_conjVec_invol, Set.mem_preimage]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa [h4re_conjVec_invol] using congrArg conjVec h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]⟩⟩
private lemma h4re_conj_atlasIn {W : ι → Set (Fin 5 → ℂ)} {p : ι × (Fin 5 → ℂ)} : AtlasIn (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi (conjAtlasSets W) (conjAtlasPt p) ↔ AtlasIn C.O C.phi W p :=
  ⟨fun ⟨q, h1, h2⟩ => ⟨conjAtlasPt q, h4re_conj_atlasSame.mp (by simpa [h4re_conjAtlasPt_invol] using h1), by simpa [conjAtlasSets, conjAtlasPt] using h2⟩,
   fun ⟨q, h1, h2⟩ => ⟨conjAtlasPt q, h4re_conj_atlasSame.mpr h1, by simpa [conjAtlasSets, conjAtlasPt, h4re_conjVec_invol] using h2⟩⟩
private lemma h4re_conj_atlasMapsTo {h : CalibratedAffineHom ι κ} {p : ι × (Fin 5 → ℂ)} {q : κ × (Fin 5 → ℂ)} :
    AtlasMapsTo (conjCalibratedAffineTuple C1).O (conjCalibratedAffineTuple C1).phi (conjCalibratedAffineTuple C2).O (conjCalibratedAffineTuple C2).phi (conjCalibratedAffineHom h).Vsrc (conjCalibratedAffineHom h).f (conjAtlasPt p) (conjAtlasPt q) ↔ AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q :=
  ⟨fun ⟨p0, h1, h2, h3⟩ => ⟨conjAtlasPt p0, h4re_conj_atlasSame.mp (by simpa [h4re_conjAtlasPt_invol] using h1), by simpa [conjCalibratedAffineHom, conjAtlasSets, conjAtlasPt] using h2, h4re_conj_atlasSame.mp (by simpa [conjCalibratedAffineHom, h4re_conjAtlasPt_invol] using h3)⟩,
   fun ⟨p0, h1, h2, h3⟩ => ⟨conjAtlasPt p0, h4re_conj_atlasSame.mpr h1, by simpa [conjCalibratedAffineHom, conjAtlasSets, conjAtlasPt, h4re_conjVec_invol] using h2, by simpa [conjCalibratedAffineHom, h4re_conjAtlasPt_invol] using h4re_conj_atlasSame.mpr h3⟩⟩
private lemma h4re_conj_isAtlasNbhd {W : ι → Set (Fin 5 → ℂ)} (hW : IsAtlasNbhd C.U C.O C.phi W {p | ∃ ab1 ab2 z, p = C.Q 0 ab1 ab2 z}) :
    IsAtlasNbhd (conjCalibratedAffineTuple C).U (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi (conjAtlasSets W) {p | ∃ ab1 ab2 z, p = (conjCalibratedAffineTuple C).Q 0 ab1 ab2 z} :=
  ⟨fun i => ⟨(hW.1 i).1.preimage h4re_cont_conjVec, fun _ hy => (hW.1 i).2 hy⟩, by
    rintro p ⟨a, b, z, rfl⟩; rw [show (conjCalibratedAffineTuple C).Q 0 a b z = conjAtlasPt (C.Q 0 b a (conjAngular z)) by simp [conjCalibratedAffineTuple, h4re_sigma_zero]]; exact h4re_conj_atlasIn.mpr (hW.2 _ ⟨b, a, conjAngular z, rfl⟩)⟩
private lemma h4re_conj_hom_invol (h : CalibratedAffineHom ι κ) : conjCalibratedAffineHom (conjCalibratedAffineHom h) = h := by
  cases h; simp only [conjCalibratedAffineHom, CalibratedAffineHom.mk.injEq]
  exact ⟨by funext x; simp [conjBaseMap, LorentzWavePair.sigma_sigma], by funext i; ext y; simp [conjAtlasSets, h4re_conjVec_invol], by funext j; ext y; simp [conjAtlasSets, h4re_conjVec_invol],
    by funext p; simp [h4re_conjAtlasPt_invol], by funext q; simp [h4re_conjAtlasPt_invol], by funext i j y; simp [h4re_conjVec_invol], by funext i j y; simp [h4re_conjVec_invol]⟩
private lemma h4re_conj_idHom (C : CalibratedAffineTuple ι) : conjCalibratedAffineHom (idCalibratedAffineHom C) = idCalibratedAffineHom (conjCalibratedAffineTuple C) := by
  simp only [conjCalibratedAffineHom, idCalibratedAffineHom, conjCalibratedAffineTuple, CalibratedAffineHom.mk.injEq]
  exact ⟨by funext x; simp [conjBaseMap, LorentzWavePair.sigma_sigma], trivial, trivial, by funext p; simp [h4re_conjAtlasPt_invol], by funext p; simp [h4re_conjAtlasPt_invol], trivial, trivial⟩

private def h4re_IsGoodAff (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ) : Prop :=
  (∀ i, h.Vsrc i ⊆ C1.U i) ∧ (∀ p q, p.2 ∈ h.Vsrc p.1 → q.2 ∈ h.Vsrc q.1 → AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h.f p) (h.f q)) ∧
  (∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 → AtlasSame C1.O C1.phi (i, y) (i2, y2) → AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
    h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 (atlasCoord C2.phi (h.f (i, y)) j) * h.unit i j y ∧
    (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 = (C2.c j j2 (atlasCoord C2.phi (h.f (i, y)) j))⁻¹ * h.shift i j y + C2.a j j2 (atlasCoord C2.phi (h.f (i, y)) j)) ∧
  (∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0)

private lemma h4re_c_inv (hC : IsCalibratedAffineObject Lam C) {i j : ι} {y y2 : Fin 5 → ℂ} (h : AtlasSame C.O C.phi (i, y) (j, y2)) :
    C.c j i y2 * C.c i j y = 1 ∧ C.c i j y ≠ 0 ∧ C.a j i y2 = -(C.c i j y * C.a i j y) := by
  have hyU : y ∈ C.U i := (hC.1.1.2.1 i j).2 h.1; have hji : C.phi i j y ∈ C.O j i := hC.1.1.2.2.2.2.1 i j h.1
  have hp : C.c j i y2 * C.c i j y = 1 := by have h1 := hC.1.2.1.1.2.2 i j i y h.1 hji; rwa [h.2, hC.1.2.1.1.2.1 i y hyU] at h1
  have ha0 := hC.2.2.2.1.2.2 i j i y h.1 hji; rw [h.2, hC.2.2.2.1.2.1 i y hyU, inv_eq_of_mul_eq_one_right hp] at ha0; exact ⟨hp, right_ne_zero_of_mul_eq_one hp, eq_neg_of_add_eq_zero_left ha0.symm⟩
private lemma h4re_good_of_comp {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) : h4re_IsGoodAff C1 C2 h :=
  ⟨fun i => (hc.2.2.2.1.1 i).2, hc.2.2.2.2.2.1.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, fun i y j hy hj => (hc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1⟩
private lemma h4re_good_of_arrow {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) : h4re_IsGoodAff C1 C2 h :=
  ⟨fun i => (ha.2.2.2.2.1.1 i).2, ha.2.2.2.2.2.2.1.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, fun i y j hy hj => (ha.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1⟩
private lemma h4re_good_id (hC : IsCalibratedAffineObject Lam C) : h4re_IsGoodAff C C (idCalibratedAffineHom C) :=
  ⟨fun _ => Subset.rfl, fun _ _ _ _ hs => hs, fun i i2 j j2 y y2 _ _ h12 hij hi2j2 => by
    have hj2' := (h4re_atlasSame_trans hC.1.1 (h4re_atlasSame_symm hC.1.1 (h4re_atlasSame_chart hij)) (h4re_atlasSame_trans hC.1.1 h12 (h4re_atlasSame_chart hi2j2))).1
    have hc1 := hC.1.2.1.1.2.2 i i2 j2 y h12.1 (h12.2.symm ▸ hi2j2); have hc2 := hC.1.2.1.1.2.2 i j j2 y hij hj2'
    have ha1 := hC.2.2.2.1.2.2 i i2 j2 y h12.1 (h12.2.symm ▸ hi2j2); have ha2 := hC.2.2.2.1.2.2 i j j2 y hij hj2'
    rw [h12.2] at hc1 ha1; dsimp only [idCalibratedAffineHom, atlasCoord, id_eq] at hc1 ha1 ⊢; exact ⟨hc1.trans hc2.symm, by rw [add_comm, ← ha1, ha2, add_comm]⟩,
   fun i y j _ hk => (h4re_c_inv hC (j := j) (y2 := C.phi i j y) ⟨hk, rfl⟩).2.1⟩
private lemma h4re_good_conj {h : CalibratedAffineHom ι κ} (hg : h4re_IsGoodAff C1 C2 h) : h4re_IsGoodAff (conjCalibratedAffineTuple C1) (conjCalibratedAffineTuple C2) (conjCalibratedAffineHom h) :=
  ⟨fun i _ hy => hg.1 i hy, fun _ _ hp hq hs => h4re_conj_atlasSame.mpr (hg.2.1 _ _ hp hq (h4re_conj_atlasSame.mp (by simpa [h4re_conjAtlasPt_invol] using hs))),
   fun i i2 j j2 y y2 hy1 hy2 hs hj1 hj2 => by
     have ⟨hu, hsh⟩ := hg.2.2.1 i i2 j j2 (conjVec y) (conjVec y2) hy1 hy2 (h4re_conj_atlasSame.mp (by simpa [conjAtlasPt, h4re_conjVec_invol] using hs))
       (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hj1) (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hj2)
     exact ⟨by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, atlasCoord, conjAtlasPt, h4re_conjVec_invol, star_mul'] using congrArg star hu,
            by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, atlasCoord, conjAtlasPt, h4re_conjVec_invol, star_add, star_mul', star_inv₀] using congrArg star hsh⟩,
   fun i y j hy hj => star_ne_zero.mpr (hg.2.2.2 i (conjVec y) j hy (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hj))⟩

private lemma h4re_compAff_props {h12 : CalibratedAffineHom ι κ} {h23 : CalibratedAffineHom κ μ}
    (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hC3 : IsCalibratedAffineObject Lam3 C3) (hg12 : h4re_IsGoodAff C1 C2 h12) (hg23 : h4re_IsGoodAff C2 C3 h23) :
    let h13 := h4CompAffHom C2 h12 h23
    h4re_IsGoodAff C1 C3 h13 ∧
    (∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j →
      y ∈ h13.Vsrc i ∧ AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) ∧
      ∀ k, AtlasInChart C3.O (h13.f (i, y)) k → AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∧
        h13.unit i k y = h23.unit j k (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧ h13.shift i k y = (h23.unit j k (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y + h23.shift j k (atlasCoord C2.phi (h12.f (i, y)) j)) ∧
    (∀ p r, AtlasMapsTo C1.O C1.phi C3.O C3.phi h13.Vsrc h13.f p r ↔ ∃ q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f p q ∧ AtlasMapsTo C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f q r) := by
  intro h13; have hAt1 := hC1.1.1; have hAt2 := hC2.1.1; have hAt3 := hC3.1.1
  have hmain : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j →
      y ∈ h13.Vsrc i ∧ AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) ∧
      ∀ k, AtlasInChart C3.O (h13.f (i, y)) k → AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∧
        h13.unit i k y = h23.unit j k (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧ h13.shift i k y = (h23.unit j k (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y + h23.shift j k (atlasCoord C2.phi (h12.f (i, y)) j) := by
    intro i y j hy hj hz; have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧ atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' := ⟨j, hj, hz⟩
    let j0 := hex.choose; have hs2 := h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart hex.choose_spec.1)) (h4re_atlasSame_chart hj)
    have hs3 := hg23.2.1 _ _ hex.choose_spec.2 hz hs2; refine ⟨⟨hy, hex⟩, by simpa [h13, h4CompAffHom, hex] using hs3, fun k hk => ?_⟩
    have hk0 : AtlasInChart C3.O (h23.f (j0, atlasCoord C2.phi (h12.f (i, y)) j0)) k := by simpa [h13, h4CompAffHom, hex] using hk
    have hkj := (h4re_atlasSame_trans hAt3 (h4re_atlasSame_symm hAt3 hs3) (h4re_atlasSame_chart hk0)).1
    have ⟨hu1, hs1⟩ := hg12.2.2.1 i i j0 j y y hy hy (h4re_atlasSame_refl hAt1 (hg12.1 i hy)) hex.choose_spec.1 hj
    have ⟨hu2, hs2'⟩ := hg23.2.2.1 j0 j k k _ _ hex.choose_spec.2 hz hs2 hk0 hkj
    have hU3' : atlasCoord C3.phi (h23.f (j0, atlasCoord C2.phi (h12.f (i, y)) j0)) k ∈ C3.U k := (hAt3.2.1 k _).2 (hAt3.2.2.2.2.1 _ k hk0)
    rw [hC1.1.2.1.1.2.1 i y (hg12.1 i hy), mul_one] at hu1; rw [hC1.2.2.2.1.2.1 i y (hg12.1 i hy), mul_zero, zero_add] at hs1
    rw [hC3.1.2.1.1.2.1 k _ hU3', one_mul] at hu2; rw [hC3.1.2.1.1.2.1 k _ hU3', inv_one, one_mul, hC3.2.2.2.1.2.1 k _ hU3', add_zero] at hs2'
    exact ⟨hkj, by simp only [h13, h4CompAffHom, hex, ↓reduceDIte]; rw [← hu2, mul_assoc, hu1], by simp only [h13, h4CompAffHom, hex, ↓reduceDIte]; rw [hs1, mul_add, ← mul_assoc, ← mul_inv, hu2, add_assoc, hs2']⟩
  refine ⟨⟨fun i _ hy => hg12.1 i hy.1, fun ⟨i1, y1⟩ ⟨i2, y2⟩ ⟨hy1, j1, hj1, hz1⟩ ⟨hy2, j2, hj2, hz2⟩ hs =>
      h4re_atlasSame_trans hAt3 (hmain i1 y1 j1 hy1 hj1 hz1).2.1 (h4re_atlasSame_trans hAt3 (hg23.2.1 _ _ hz1 hz2
        (h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart hj1)) (h4re_atlasSame_trans hAt2 (hg12.2.1 _ _ hy1 hy2 hs) (h4re_atlasSame_chart hj2)))) (h4re_atlasSame_symm hAt3 (hmain i2 y2 j2 hy2 hj2 hz2).2.1)),
    fun i i2 k k2 y y2 ⟨hy1, j1, hj1, hz1⟩ ⟨hy2, j2, hj2, hz2⟩ hs hk1 hk2 => by
      have ⟨_, hs1, h1'⟩ := hmain i y j1 hy1 hj1 hz1; have ⟨hk1', hu1, hsh1⟩ := h1' k hk1; have ⟨hk2', hu2, hsh2⟩ := (hmain i2 y2 j2 hy2 hj2 hz2).2.2 k2 hk2
      have ⟨hu12, hs12⟩ := hg12.2.2.1 i i2 j1 j2 y y2 hy1 hy2 hs hj1 hj2
      have ⟨hu23, hs23⟩ := hg23.2.2.1 j1 j2 k k2 _ _ hz1 hz2 (h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart hj1)) (h4re_atlasSame_trans hAt2 (hg12.2.1 _ _ hy1 hy2 hs) (h4re_atlasSame_chart hj2))) hk1' hk2'
      have hc3 : atlasCoord C3.phi (h13.f (i, y)) k = atlasCoord C3.phi (h23.f (j1, atlasCoord C2.phi (h12.f (i, y)) j1)) k := (h4re_atlasSame_trans hAt3 (h4re_atlasSame_symm hAt3 hs1) (h4re_atlasSame_chart hk1)).2.symm
      rw [hu1, hu2, hsh1, hsh2, hc3]; refine ⟨by rw [mul_assoc, hu12, ← mul_assoc, hu23, mul_assoc], ?_⟩
      rw [mul_inv, mul_assoc, ← add_assoc, ← mul_add, hs12, mul_add, ← mul_assoc, ← mul_inv, hu23, mul_inv, add_assoc, hs23]; ring,
    fun i y k ⟨hy, j, hj, hz⟩ hk => let ⟨hk', hu, _⟩ := (hmain i y j hy hj hz).2.2 k hk; hu ▸ mul_ne_zero (hg23.2.2.2 j _ k hz hk') (hg12.2.2.2 i y j hy hj)⟩,
   hmain, fun p r => ⟨fun ⟨⟨i, y⟩, hp, ⟨hy12, j, hj, hz⟩, hfr⟩ =>
      ⟨(j, atlasCoord C2.phi (h12.f (i, y)) j), ⟨(i, y), hp, hy12, h4re_atlasSame_chart hj⟩, ⟨(j, atlasCoord C2.phi (h12.f (i, y)) j), h4re_atlasSame_refl hAt2 (hg23.1 j hz), hz, h4re_atlasSame_trans hAt3 (h4re_atlasSame_symm hAt3 (hmain i y j hy12 hj hz).2.1) hfr⟩⟩,
    fun ⟨_, ⟨⟨i, y⟩, hp, hy12, hfq⟩, ⟨⟨j, z⟩, hqz, hz23, hfr⟩⟩ => let hfj := h4re_atlasSame_trans hAt2 hfq hqz; let ⟨hy13, hs3, _⟩ := hmain i y j hy12 hfj.1 (by simpa [atlasCoord, hfj.2] using hz23)
      ⟨(i, y), hp, hy13, h4re_atlasSame_trans hAt3 hs3 (by simpa [atlasCoord, hfj.2] using hfr)⟩⟩⟩

private lemma h4re_comp_nbhd {h : CalibratedAffineHom ι κ} (hC2 : IsCalibratedAffineObject Lam2 C2) (hc : IsCalibratedAffineComparison C1 C2 h) {W2 : κ → Set P9Pt} (hW2 : IsAtlasNbhd C2.U C2.O C2.phi W2 {p | ∃ a b z, p = C2.Q 0 a b z}) :
    IsAtlasNbhd C1.U C1.O C1.phi (fun i => {y ∈ h.Vsrc i | AtlasIn C2.O C2.phi W2 (h.f (i, y))}) {p | ∃ a b z, p = C1.Q 0 a b z} :=
  h4re_preimage_nbhd hC2.1.1 hc.2.2.2.1.1 hc.2.2.2.2.2.1 hW2 (by rintro p ⟨a, b, z, rfl⟩; obtain ⟨_, _, hr⟩ := hc.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds; exact ⟨_, ⟨_, _, _, rfl⟩, by simpa [hc.2.1] using (hr a b z).1⟩)

private lemma h4re_germEq_symm {h1 h2 : CalibratedAffineHom ι κ} (hC1 : IsCalibratedAffineObject Lam C1) (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) : CalibratedAffineComparisonGermEq C1 C2 h2 h1 :=
  let ⟨hb, W, hW, hWin, hmap, hus⟩ := h12
  ⟨hb.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hmap p q hp).symm, fun i i2 j y y2 hy2 hy1 ⟨q, hq, hqW⟩ hs hj2 hj1 => by
    have ⟨hu_s, hs_s⟩ := hus i2 i j y2 y hy1 hy2 ⟨q, h4re_atlasSame_trans hC1.1.1 (h4re_atlasSame_symm hC1.1.1 hs) hq, hqW⟩ (h4re_atlasSame_symm hC1.1.1 hs) hj1 hj2
    have ⟨hp, _, ha⟩ := h4re_c_inv hC1 hs; exact ⟨by rw [← hu_s, mul_assoc, hp, mul_one], by rw [← hu_s, mul_inv, inv_eq_of_mul_eq_one_right hp, ← hs_s, ha]; ring⟩⟩

private lemma h4re_germEq_trans {h1 h2 h3 : CalibratedAffineHom ι κ} (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hg2 : h4re_IsGoodAff C1 C2 h2)
    (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) (h23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) : CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  obtain ⟨hb12, W12, hW12, hWin12, hmap12, hus12⟩ := h12; obtain ⟨hb23, W23, hW23, hWin23, hmap23, hus23⟩ := h23; obtain ⟨W, hW, hWs⟩ := h4re_nbhd_inter hC1.1.1 hW12 hW23
  refine ⟨hb12.trans hb23, W, hW, fun p hp => ⟨(hWin12 p (hWs p hp).1).1, (hWin23 p (hWs p hp).2).2⟩, fun p q hp => (hmap12 p q (hWs p hp).1).trans (hmap23 p q (hWs p hp).2), fun i i3 j y y3 hy1 hy3 hWp hs hj1 hj3 => ?_⟩
  obtain ⟨⟨i2, y2⟩, hs12, hy2⟩ := (hWin12 (i, y) (hWs _ hWp).1).2; obtain ⟨q, hq, hqW⟩ := (hWs (i, y) hWp).2
  have hm2 := (hmap12 (i, y) (h1.f (i, y)) (hWs _ hWp).1).mp ⟨(i, y), h4re_atlasSame_refl hC1.1.1 ((hC1.1.1.2.1 i i3).2 hs.1), hy1, h4re_atlasSame_refl hC2.1.1 ((hC2.1.1.2.1 _ j).2 hj1)⟩
  have hj2 : AtlasInChart C2.O (h2.f (i2, y2)) j := by simpa [atlasCoord, hs12.2] using (h4re_atlasMapsTo_coord hC1.1.1 hC2.1.1 hg2.2.1 hs12.1 (by simpa [atlasCoord, hs12.2] using hy2) hj1 hm2).1
  have hs23 := h4re_atlasSame_trans hC1.1.1 (h4re_atlasSame_symm hC1.1.1 hs12) hs
  have ⟨hu12, hsh12⟩ := hus12 i i2 j y y2 hy1 hy2 (hWs _ hWp).1 hs12 hj1 hj2; have ⟨hu23, hsh23⟩ := hus23 i2 i3 j y2 y3 hy2 hy3 ⟨q, h4re_atlasSame_trans hC1.1.1 (h4re_atlasSame_symm hC1.1.1 hs12) hq, hqW⟩ hs23 hj2 hj3
  have hc := hC1.1.2.1.1.2.2 i i2 i3 y hs12.1 (hs12.2.symm ▸ hs23.1); have ha := hC1.2.2.2.1.2.2 i i2 i3 y hs12.1 (hs12.2.symm ▸ hs23.1); rw [hs12.2] at hc ha; dsimp only at hc ha
  exact ⟨by rw [← hc, ← mul_assoc, hu23, hu12], by rw [ha, mul_add, ← mul_assoc, ← mul_inv, hu23, ← hsh12, ← hsh23]; ring⟩

private lemma h4re_germEq_conj {h1 h2 : CalibratedAffineHom ι κ} (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) :
    CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple C1) (conjCalibratedAffineTuple C2) (conjCalibratedAffineHom h1) (conjCalibratedAffineHom h2) := by
  obtain ⟨hb, W, hW, hWin, hmap, hus⟩ := h12
  refine ⟨(hb.comp_tendsto (by simpa [h4re_sigma_zero] using h4re_cont_sigma.tendsto (0 : MPt))).mono fun _ hx => congrArg LorentzWavePair.sigma hx, conjAtlasSets W, h4re_conj_isAtlasNbhd hW, fun p hp => by
      have hp' := (h4re_conj_atlasIn (C := C1) (W := W) (p := conjAtlasPt p)).mp (by simpa [h4re_conjAtlasPt_invol] using hp)
      exact ⟨by simpa [conjCalibratedAffineHom, h4re_conjAtlasPt_invol] using (h4re_conj_atlasIn (C := C1) (W := h1.Vsrc) (p := conjAtlasPt p)).mpr (hWin _ hp').1,
             by simpa [conjCalibratedAffineHom, h4re_conjAtlasPt_invol] using (h4re_conj_atlasIn (C := C1) (W := h2.Vsrc) (p := conjAtlasPt p)).mpr (hWin _ hp').2⟩,
    fun p q hp => by
      have h1' := h4re_conj_atlasMapsTo (C1 := C1) (C2 := C2) (h := h1) (p := conjAtlasPt p) (q := conjAtlasPt q); have h2' := h4re_conj_atlasMapsTo (C1 := C1) (C2 := C2) (h := h2) (p := conjAtlasPt p) (q := conjAtlasPt q)
      simp only [h4re_conjAtlasPt_invol] at h1' h2'; exact h1'.trans ((hmap _ _ ((h4re_conj_atlasIn (C := C1) (W := W) (p := conjAtlasPt p)).mp (by simpa [h4re_conjAtlasPt_invol] using hp))).trans h2'.symm),
    fun i i2 j y y2 hy1 hy2 hWp hs hj1 hj2 => by
      have ⟨hu, hsh⟩ := hus i i2 j (conjVec y) (conjVec y2) hy1 hy2 ((h4re_conj_atlasIn (C := C1) (W := W) (p := (i, conjVec y))).mp (by simpa [conjAtlasPt, h4re_conjVec_invol] using hWp))
        ((h4re_conj_atlasSame (C := C1) (p := (i, conjVec y)) (q := (i2, conjVec y2))).mp (by simpa [conjAtlasPt, h4re_conjVec_invol] using hs))
        (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hj1) (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hj2)
      exact ⟨by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, star_mul'] using congrArg star hu, by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, star_add, star_mul', star_inv₀] using congrArg star hsh⟩⟩

private lemma h4re_germEq_of_diag {h1 h2 : CalibratedAffineHom ι κ} (hC2 : IsCalibratedAffineObject Lam2 C2) (hg2 : h4re_IsGoodAff C1 C2 h2) (hb : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base)
    {W : ι → Set (Fin 5 → ℂ)} (hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z}) (hWin : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi h1.Vsrc p ∧ AtlasIn C1.O C1.phi h2.Vsrc p)
    (hVsub : ∀ i, h1.Vsrc i ⊆ h2.Vsrc i) (hmap : ∀ p q, AtlasIn C1.O C1.phi W p → (AtlasMapsTo C1.O C1.phi C2.O C2.phi h1.Vsrc h1.f p q ↔ AtlasMapsTo C1.O C1.phi C2.O C2.phi h2.Vsrc h2.f p q))
    (hdiag : ∀ i j y, y ∈ h1.Vsrc i → AtlasIn C1.O C1.phi W (i, y) → AtlasInChart C2.O (h1.f (i, y)) j → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y = h1.unit i j y ∧ h2.shift i j y = h1.shift i j y) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 :=
  ⟨hb, W, hW, hWin, hmap, fun i i2 j y y2 hy1 hy2 hWp hs hj1 hj2 => by
    have hj2_i := (h4re_atlasSame_trans hC2.1.1 (hg2.2.1 _ _ (hVsub i hy1) hy2 hs) (h4re_atlasSame_chart hj2)).1; have hU2 := (hC2.1.1.2.1 j _).2 (hC2.1.1.2.2.2.2.1 _ j hj2_i)
    have ⟨hu, hsh⟩ := hdiag i j y hy1 hWp hj1 hj2_i; have h1 := hg2.2.2.1 i i2 j j y y2 (hVsub i hy1) hy2 hs hj2_i hj2; dsimp only [atlasCoord] at h1; simpa [hC2.1.2.1.1.2.1 j _ hU2, hC2.2.2.2.1.2.1 j _ hU2, hu, hsh] using h1⟩

private lemma h4re_germEq_id_comp {h : CalibratedAffineHom ι κ} (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hc : IsCalibratedAffineComparison C1 C2 h) :
    CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C1 (idCalibratedAffineHom C1) h) h := by
  have hAt1 := hC1.1.1; have hcp := h4re_compAff_props hC1 hC1 hC2 (h4re_good_id hC1) (h4re_good_of_comp hc)
  refine ⟨EventuallyEq.rfl, h.Vsrc, hc.2.2.2.1, fun p ⟨q, hpq, hq⟩ => ⟨⟨q, hpq, (hc.2.2.2.1.1 _).2 hq, q.1,
      by simp only [idCalibratedAffineHom, AtlasInChart, id_eq]; rw [(hAt1.2.2.1 q.1).1]; exact (hc.2.2.2.1.1 _).2 hq, by simpa [idCalibratedAffineHom, atlasCoord, (hAt1.2.2.1 q.1).2 _ ((hc.2.2.2.1.1 _).2 hq)] using hq⟩, ⟨q, hpq, hq⟩⟩,
    fun p q _ => (hcp.2.2 p q).trans ⟨fun ⟨_, ⟨p0, hp0, _, hr⟩, ⟨r0, hrr0, hr0V, hfq⟩⟩ => ⟨r0, h4re_atlasSame_trans hAt1 (h4re_atlasSame_trans hAt1 hp0 hr) hrr0, hr0V, hfq⟩,
      fun ⟨p0, hp0, hp0V, hfq⟩ => ⟨p0, ⟨p0, hp0, (hc.2.2.2.1.1 _).2 hp0V, h4re_atlasSame_refl hAt1 ((hc.2.2.2.1.1 _).2 hp0V)⟩, ⟨p0, h4re_atlasSame_refl hAt1 ((hc.2.2.2.1.1 _).2 hp0V), hp0V, hfq⟩⟩⟩,
    fun i i2 j y y2 hy1 hy2 _ hs hj1 _ => by
      have ⟨_, hu, hsh⟩ := (hcp.2.1 i y i2 hy1.1 hs.1 (by simpa [idCalibratedAffineHom, atlasCoord, hs.2] using hy2)).2.2 j hj1
      exact ⟨by simpa [idCalibratedAffineHom, atlasCoord, hs.2] using hu.symm, by simpa [idCalibratedAffineHom, atlasCoord, hs.2] using hsh.symm⟩⟩

private lemma h4re_germEq_comp_id {h : CalibratedAffineHom ι κ} (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hc : IsCalibratedAffineComparison C1 C2 h) :
    CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C2 h (idCalibratedAffineHom C2)) h := by
  have hAt2 := hC2.1.1; have hcp := h4re_compAff_props hC1 hC2 hC2 (h4re_good_of_comp hc) (h4re_good_id hC2)
  refine h4re_germEq_of_diag hC2 (h4re_good_of_comp hc) EventuallyEq.rfl hc.2.2.2.1
    (fun p ⟨q, hpq, hq⟩ => let ⟨j, hjEv, _⟩ := hc.2.2.2.2.2.1.2 q hq; ⟨⟨q, hpq, hq, j, hjEv.self_of_nhds, (hAt2.2.1 j _).2 (hAt2.2.2.2.2.1 _ j hjEv.self_of_nhds)⟩, ⟨q, hpq, hq⟩⟩) (fun _ _ hy => hy.1)
    (fun p q _ => (hcp.2.2 p q).trans ⟨fun ⟨_, ⟨p0, hp0, hp0V, hfr⟩, ⟨r0, hrr0, _, hr0q⟩⟩ => ⟨p0, hp0, hp0V, h4re_atlasSame_trans hAt2 (h4re_atlasSame_trans hAt2 hfr hrr0) hr0q⟩,
      fun ⟨p0, hp0, hp0V, hfq⟩ => let ⟨j, hjEv, _⟩ := hc.2.2.2.2.2.1.2 p0 hp0V; let hzU := (hAt2.2.1 j _).2 (hAt2.2.2.2.2.1 _ j hjEv.self_of_nhds)
        ⟨(j, atlasCoord C2.phi (h.f p0) j), ⟨p0, hp0, hp0V, h4re_atlasSame_chart hjEv.self_of_nhds⟩, ⟨(j, atlasCoord C2.phi (h.f p0) j), h4re_atlasSame_refl hAt2 hzU, hzU, h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart hjEv.self_of_nhds)) hfq⟩⟩⟩)
    (fun i j y hy1 _ hj1 hj2 => by
      have hzU := (hAt2.2.1 j _).2 (hAt2.2.2.2.2.1 _ j hj2); have ⟨_, hu, hsh⟩ := (hcp.2.1 i y j hy1.1 hj2 hzU).2.2 j hj1; dsimp only [idCalibratedAffineHom, atlasCoord] at hu hsh
      rw [hC2.1.2.1.1.2.1 j _ hzU, one_mul] at hu; rw [hC2.1.2.1.1.2.1 j _ hzU, inv_one, one_mul, hC2.2.2.2.1.2.1 j _ hzU, add_zero] at hsh; exact ⟨hu.symm, hsh.symm⟩)

private lemma h4re_germEq_comp_left {h1 h2 : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ μ}
    (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hC3 : IsCalibratedAffineObject Lam3 C3) (hg1 : h4re_IsGoodAff C1 C2 h1) (hg2 : h4re_IsGoodAff C1 C2 h2) (hgg : h4re_IsGoodAff C2 C3 g)
    {W0 : ι → Set P9Pt} (hW0n : IsAtlasNbhd C1.U C1.O C1.phi W0 {p | ∃ a b z, p = C1.Q 0 a b z}) (hW0in : ∀ p, AtlasIn C1.O C1.phi W0 p → AtlasIn C1.O C1.phi (h4CompAffHom C2 h1 g).Vsrc p)
    (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) : CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 h1 g) (h4CompAffHom C2 h2 g) := by
  have hAt1 := hC1.1.1; have hAt2 := hC2.1.1; obtain ⟨hb, W12, hW12, hWin12, hmap12, hus12⟩ := h12; obtain ⟨W, hW, hWs⟩ := h4re_nbhd_inter hAt1 hW12 hW0n
  have hcp1 := h4re_compAff_props hC1 hC2 hC3 hg1 hgg; have hcp2 := h4re_compAff_props hC1 hC2 hC3 hg2 hgg
  refine ⟨hb.mono fun _ hx => congrArg g.base hx, W, hW, fun p hp => by
      have h1in := hW0in p (hWs p hp).2; refine ⟨h1in, ?_⟩; obtain ⟨⟨i0, y0⟩, hp0, hy0, j, hj, hzg⟩ := h1in; obtain ⟨⟨i1, y1⟩, hp1, hy1⟩ := (hWin12 p (hWs p hp).1).2
      have hc := h4re_atlasMapsTo_coord hAt1 hAt2 hg2.2.1 hp1.1 (by simpa [atlasCoord, hp1.2] using hy1) (by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact hgg.1 j hzg) ((hmap12 p (j, atlasCoord C2.phi (h1.f (i0, y0)) j) (hWs p hp).1).mp ⟨(i0, y0), hp0, hy0, h4re_atlasSame_chart hj⟩)
      have hzeq : atlasCoord C2.phi (h2.f (i1, y1)) j = atlasCoord C2.phi (h1.f (i0, y0)) j := by simpa only [atlasCoord, hp1.2] using hc.2.trans ((hAt2.2.2.1 j).2 _ (hgg.1 j hzg))
      exact ⟨(i1, y1), hp1, hy1, j, by simpa [atlasCoord, hp1.2] using hc.1, hzeq.symm ▸ hzg⟩,
    fun p r hp => (hcp1.2.2 p r).trans ((exists_congr fun q => and_congr_left' (hmap12 p q (hWs p hp).1)).trans (hcp2.2.2 p r).symm),
    fun i i2 k y y2 ⟨hy1v, j, hj1, hz1⟩ hy2 hWp hs hk1 hk2 => by
      have hc := h4re_atlasMapsTo_coord hAt1 hAt2 hg2.2.1 hs.1 (by simpa [atlasCoord, hs.2] using hy2.1) (by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact hgg.1 j hz1) ((hmap12 (i, y) (j, atlasCoord C2.phi (h1.f (i, y)) j) (hWs _ hWp).1).mp ⟨(i, y), h4re_atlasSame_refl hAt1 (hg1.1 i hy1v), hy1v, h4re_atlasSame_chart hj1⟩)
      have hj2 : AtlasInChart C2.O (h2.f (i2, y2)) j := by simpa [atlasCoord, hs.2] using hc.1
      have hz2eq : atlasCoord C2.phi (h2.f (i2, y2)) j = atlasCoord C2.phi (h1.f (i, y)) j := by simpa only [atlasCoord, hs.2] using hc.2.trans ((hAt2.2.2.1 j).2 _ (hgg.1 j hz1))
      have ⟨_, hu1, hs1⟩ := (hcp1.2.1 i y j hy1v hj1 hz1).2.2 k hk1; have ⟨_, hu2, hs2⟩ := (hcp2.2.1 i2 y2 j hy2.1 hj2 (hz2eq.symm ▸ hz1)).2.2 k hk2
      have ⟨hu12, hs12⟩ := hus12 i i2 j y y2 hy1v hy2.1 (hWs _ hWp).1 hs hj1 hj2; rw [hu1, hu2, hs1, hs2, hz2eq]; exact ⟨by rw [mul_assoc, hu12], by rw [mul_inv, ← hs12]; ring⟩⟩

private lemma h4re_germEq_comp_right {f : CalibratedAffineHom ι κ} {g1 g2 : CalibratedAffineHom κ μ}
    (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hC3 : IsCalibratedAffineObject Lam3 C3)
    (hf : IsCalibratedAffineComparison C1 C2 f) (hg1 : h4re_IsGoodAff C2 C3 g1) (hg2 : h4re_IsGoodAff C2 C3 g2)
    (h12 : CalibratedAffineComparisonGermEq C2 C3 g1 g2) : CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 f g1) (h4CompAffHom C2 f g2) := by
  have hAt1 := hC1.1.1; have hAt2 := hC2.1.1; obtain ⟨hb, W2, hW2, hWin2, hmap2, hus2⟩ := h12
  have hcp1 := h4re_compAff_props hC1 hC2 hC3 (h4re_good_of_comp hf) hg1; have hcp2 := h4re_compAff_props hC1 hC2 hC3 (h4re_good_of_comp hf) hg2
  refine ⟨hb.comp_tendsto (by simpa [hf.2.1] using hf.1.continuousAt.tendsto), _, h4re_comp_nbhd hC2 hf hW2,
    fun p ⟨⟨i, y⟩, hpi, hyf, hW2f⟩ => let ⟨⟨j1, z1⟩, hfj1, hz1⟩ := (hWin2 _ hW2f).1; let ⟨⟨j2, z2⟩, hfj2, hz2⟩ := (hWin2 _ hW2f).2
      ⟨⟨(i, y), hpi, hyf, j1, hfj1.1, by simpa [atlasCoord, hfj1.2] using hz1⟩, ⟨(i, y), hpi, hyf, j2, hfj2.1, by simpa [atlasCoord, hfj2.2] using hz2⟩⟩,
    fun p r ⟨⟨i, y⟩, hpi, hyf, w, hfw, hw⟩ => (hcp1.2.2 p r).trans ((exists_congr fun q => and_congr_right fun ⟨p0, hp0, hp0V, hfp0⟩ =>
      hmap2 q r ⟨w, h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_trans hAt2 (hf.2.2.2.2.2.1.1 _ _ hyf hp0V (h4re_atlasSame_trans hAt1 (h4re_atlasSame_symm hAt1 hpi) hp0)) hfp0)) hfw, hw⟩).trans (hcp2.2.2 p r).symm),
    fun i i2 k y y2 ⟨hy1v, j1, hj1, hz1⟩ ⟨hy2v, j2, hj2, hz2⟩ ⟨⟨i0, y0⟩, hpi0, hy0f, w, hfw, hw⟩ hs hk1 hk2 => by
      have hs2 := h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart hj1)) (h4re_atlasSame_trans hAt2 (hf.2.2.2.2.2.1.1 _ _ hy1v hy2v hs) (h4re_atlasSame_chart hj2))
      have hW2p : AtlasIn C2.O C2.phi W2 (j1, atlasCoord C2.phi (f.f (i, y)) j1) := ⟨w, h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart hj1)) (h4re_atlasSame_trans hAt2 (hf.2.2.2.2.2.1.1 _ _ hy1v hy0f hpi0) hfw), hw⟩
      have ⟨hk1', hu1, hs1⟩ := (hcp1.2.1 i y j1 hy1v hj1 hz1).2.2 k hk1; have ⟨hk2', hu2, hs2'⟩ := (hcp2.2.1 i2 y2 j2 hy2v hj2 hz2).2.2 k hk2
      have ⟨huf, hsf⟩ := hf.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j1 j2 y y2 hy1v hy2v hs hj1 hj2; have ⟨hug, hsg⟩ := hus2 j1 j2 k _ _ hz1 hz2 hW2p hs2 hk1' hk2'
      rw [hu1, hu2, hs1, hs2']; exact ⟨by rw [mul_assoc, huf, ← mul_assoc, hug], by rw [mul_inv, mul_assoc, ← add_assoc, ← mul_add, hsf, mul_add, ← mul_assoc, ← mul_inv, hug, add_assoc, hsg]⟩⟩

private lemma h4re_germEq_comp_assoc {h12 : CalibratedAffineHom ι κ} {h23 : CalibratedAffineHom κ μ} {h34 : CalibratedAffineHom μ ν}
    (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hC3 : IsCalibratedAffineObject Lam3 C3) (hC4 : IsCalibratedAffineObject Lam4 C4)
    (hg12 : h4re_IsGoodAff C1 C2 h12) (hg23 : h4re_IsGoodAff C2 C3 h23) (hg34 : h4re_IsGoodAff C3 C4 h34)
    {W : ι → Set P9Pt} (hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z}) (hWinL : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34).Vsrc p) :
    CalibratedAffineComparisonGermEq C1 C4 (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34) (h4CompAffHom C2 h12 (h4CompAffHom C3 h23 h34)) := by
  have hAt3 := hC3.1.1; have hcp12 := h4re_compAff_props hC1 hC2 hC3 hg12 hg23; have hcp23 := h4re_compAff_props hC2 hC3 hC4 hg23 hg34
  have hcpL := h4re_compAff_props hC1 hC3 hC4 hcp12.1 hg34; have hcpR := h4re_compAff_props hC1 hC2 hC4 hg12 hcp23.1
  have hVsub : ∀ i, (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34).Vsrc i ⊆ (h4CompAffHom C2 h12 (h4CompAffHom C3 h23 h34)).Vsrc i := fun i y ⟨⟨hy1, j1, hj1, hz1⟩, k1, hk1, hw1⟩ => by
    have ⟨_, hs12, _⟩ := hcp12.2.1 i y j1 hy1 hj1 hz1; have hfk := h4re_atlasSame_trans hAt3 (h4re_atlasSame_symm hAt3 hs12) (h4re_atlasSame_chart hk1)
    have hc3 : atlasCoord C3.phi (h23.f (j1, atlasCoord C2.phi (h12.f (i, y)) j1)) k1 = atlasCoord C3.phi ((h4CompAffHom C2 h12 h23).f (i, y)) k1 := hfk.2; exact ⟨hy1, j1, hj1, hz1, k1, hfk.1, hc3.symm ▸ hw1⟩
  refine h4re_germEq_of_diag hC4 hcpR.1 EventuallyEq.rfl hW (fun p hp => let ⟨q, hpq, hq⟩ := hWinL p hp; ⟨⟨q, hpq, hq⟩, ⟨q, hpq, hVsub q.1 hq⟩⟩) hVsub
    (fun p s _ => by rw [hcpL.2.2, hcpR.2.2]; exact ⟨fun ⟨r, hr1, hr2⟩ => let ⟨q, hq1, hq2⟩ := (hcp12.2.2 p r).mp hr1; ⟨q, hq1, (hcp23.2.2 q s).mpr ⟨r, hq2, hr2⟩⟩, fun ⟨q, hq1, hq2⟩ => let ⟨r, hr1, hr2⟩ := (hcp23.2.2 q s).mp hq2; ⟨r, (hcp12.2.2 p r).mpr ⟨q, hq1, hr1⟩, hr2⟩⟩)
    (fun i l y ⟨⟨hy1, j1, hj1, hz1⟩, k1, hk1, hw1⟩ _ hlL hlR => by
      have ⟨_, hs12, h12'⟩ := hcp12.2.1 i y j1 hy1 hj1 hz1; have ⟨hk1', hu12', hsh12'⟩ := h12' k1 hk1
      have hc3 : atlasCoord C3.phi (h23.f (j1, atlasCoord C2.phi (h12.f (i, y)) j1)) k1 = atlasCoord C3.phi ((h4CompAffHom C2 h12 h23).f (i, y)) k1 := (h4re_atlasSame_trans hAt3 (h4re_atlasSame_symm hAt3 hs12) (h4re_atlasSame_chart hk1)).2
      have ⟨_, huL, hshL⟩ := (hcpL.2.1 i y k1 ⟨hy1, j1, hj1, hz1⟩ hk1 hw1).2.2 l hlL; have ⟨hlR', huR, hshR⟩ := (hcpR.2.1 i y j1 hy1 hj1 ⟨hz1, k1, hk1', hc3.symm ▸ hw1⟩).2.2 l hlR
      have ⟨_, hu23', hsh23'⟩ := (hcp23.2.1 j1 _ k1 hz1 hk1' (hc3.symm ▸ hw1)).2.2 l hlR'; rw [huL, huR, hshL, hshR, hu12', hsh12', hu23', hsh23', hc3]; exact ⟨by ring, by rw [mul_inv]; ring⟩)

private lemma h4re_germEq_conj_comp {h12 : CalibratedAffineHom ι κ} {h23 : CalibratedAffineHom κ μ}
    (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hC3 : IsCalibratedAffineObject Lam3 C3)
    (hC1b : IsCalibratedAffineObject (star Lam1) (conjCalibratedAffineTuple C1)) (hC2b : IsCalibratedAffineObject (star Lam2) (conjCalibratedAffineTuple C2)) (hC3b : IsCalibratedAffineObject (star Lam3) (conjCalibratedAffineTuple C3))
    (hg12 : h4re_IsGoodAff C1 C2 h12) (hg23 : h4re_IsGoodAff C2 C3 h23) {W : ι → Set P9Pt} (hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z}) (hWin : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi (h4CompAffHom C2 h12 h23).Vsrc p) :
    CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple C1) (conjCalibratedAffineTuple C3) (conjCalibratedAffineHom (h4CompAffHom C2 h12 h23)) (h4CompAffHom (conjCalibratedAffineTuple C2) (conjCalibratedAffineHom h12) (conjCalibratedAffineHom h23)) := by
  have hcp := h4re_compAff_props hC1 hC2 hC3 hg12 hg23; have hcpb := h4re_compAff_props hC1b hC2b hC3b (h4re_good_conj hg12) (h4re_good_conj hg23)
  have hVeq : (conjCalibratedAffineHom (h4CompAffHom C2 h12 h23)).Vsrc = (h4CompAffHom (conjCalibratedAffineTuple C2) (conjCalibratedAffineHom h12) (conjCalibratedAffineHom h23)).Vsrc := by
    funext i; ext y; simp [conjCalibratedAffineHom, h4CompAffHom, conjCalibratedAffineTuple, conjAtlasSets, AtlasInChart, atlasCoord, conjAtlasPt, h4re_conjVec_invol]
  refine h4re_germEq_of_diag hC3b hcpb.1 (Eventually.of_forall fun _ => by simp [conjCalibratedAffineHom, h4CompAffHom, conjBaseMap, LorentzWavePair.sigma_sigma]) (h4re_conj_isAtlasNbhd hW)
    (fun p hp => by
      have hp' := hWin _ ((h4re_conj_atlasIn (C := C1) (W := W) (p := conjAtlasPt p)).mp (by simpa [h4re_conjAtlasPt_invol] using hp))
      have h1 : AtlasIn (conjCalibratedAffineTuple C1).O (conjCalibratedAffineTuple C1).phi (conjCalibratedAffineHom (h4CompAffHom C2 h12 h23)).Vsrc p := by simpa [conjCalibratedAffineHom, h4re_conjAtlasPt_invol] using (h4re_conj_atlasIn (C := C1) (W := (h4CompAffHom C2 h12 h23).Vsrc) (p := conjAtlasPt p)).mpr hp'
      exact ⟨h1, hVeq ▸ h1⟩) (fun i => by rw [hVeq])
    (fun p r _ => by
      have hL := h4re_conj_atlasMapsTo (C1 := C1) (C2 := C3) (h := h4CompAffHom C2 h12 h23) (p := conjAtlasPt p) (q := conjAtlasPt r); simp only [h4re_conjAtlasPt_invol] at hL; rw [hL, hcp.2.2, hcpb.2.2]
      exact ⟨fun ⟨q, h1, h2⟩ => ⟨conjAtlasPt q, by simpa [h4re_conjAtlasPt_invol] using h4re_conj_atlasMapsTo.mpr h1, by simpa [h4re_conjAtlasPt_invol] using h4re_conj_atlasMapsTo.mpr h2⟩,
             fun ⟨q, h1, h2⟩ => ⟨conjAtlasPt q, h4re_conj_atlasMapsTo.mp (by simpa [h4re_conjAtlasPt_invol] using h1), h4re_conj_atlasMapsTo.mp (by simpa [h4re_conjAtlasPt_invol] using h2)⟩⟩)
    (fun i k y ⟨hy1', j, hj, hz⟩ _ hk1 hk2 => by
      have ⟨_, hu0, hsh0⟩ := (hcp.2.1 i (conjVec y) j hy1' hj hz).2.2 k (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hk1)
      have ⟨_, hub, hshb⟩ := (hcpb.2.1 i y j hy1' (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, AtlasInChart, conjAtlasPt, h4re_conjVec_invol] using hj) (by simpa [conjCalibratedAffineTuple, conjCalibratedAffineHom, conjAtlasSets, atlasCoord, conjAtlasPt, h4re_conjVec_invol] using hz)).2.2 k hk2
      rw [hub, hshb]; simp only [conjCalibratedAffineHom, hu0, hsh0]
      exact ⟨by simp [conjCalibratedAffineTuple, atlasCoord, conjAtlasPt, h4re_conjVec_invol, star_mul'], by simp [conjCalibratedAffineTuple, atlasCoord, conjAtlasPt, h4re_conjVec_invol, star_add, star_mul', star_inv₀]⟩)

end Atlas

/-! ### 2. Contact Symplect, `Dgood`, `W_sq` Rebuilding, `ZOp` Cocycle, and `P`-Uniqueness -/

private lemma h4re_conj_darboux {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ i, ∀ y ∈ (conjOpTuple O).UY i, ∀ w : P9Pt, (conjOpTuple O).alphaY i y w = p81ContactForm y w := fun i y hy w => by
  have hd : ∀ v : P9Pt, O.alphaY i (conjVec y) v = p81ContactForm (conjVec y) v := (h4re_O_darboux hO) i (conjVec y) hy
  simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjCLM, hd, p81ContactForm, conjVec, Fin.sum_univ_five]
private lemma h4re_f1ContactToPhase_smul (x : P9Pt) (t c : ℂ) : ((f1ContactToPhase x t).1, c • (f1ContactToPhase x t).2) = f1ContactToPhase x (c * t) := by ext a <;> fin_cases a <;> simp [f1ContactToPhase, mul_assoc]
private lemma h4re_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by funext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma h4re_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) : f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by ext a <;> fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
private lemma h4re_f1PhaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase x t) = x := by funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma h4re_f1ContactSymplect_smul (Phi : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) : f1ContactSymplect Phi c (q.1, s • q.2) = ((f1ContactSymplect Phi c q).1, s • (f1ContactSymplect Phi c q).2) := by
  simp only [f1ContactSymplect, h4re_f1PhaseToContact_smul q hs, Pi.smul_apply, smul_eq_mul, h4re_f1ContactToPhase_smul]; congr 1; ring
private lemma h4re_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) : opCompPhaseMap O1 h i j (q.1, s • q.2) = ((opCompPhaseMap O1 h i j q).1, s • (opCompPhaseMap O1 h i j q).2) := by
  simp only [opCompPhaseMap, h4re_f1PhaseToContact_smul q hs, Pi.smul_apply, smul_eq_mul, h4re_f1ContactToPhase_smul]; congr 1; ring
private lemma h4re_cont_f1PhaseToContact : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun a => by fin_cases a <;> [exact ((continuous_apply 0).comp continuous_fst).continuousOn; exact ((continuous_apply 1).comp continuous_fst).continuousOn;
    exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h; exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h; exact ((continuous_apply 2).comp continuous_fst).continuousOn]
private lemma h4re_cont_f1ContactToPhase : Continuous (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) :=
  (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop).prodMk (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop)
private lemma h4re_p9ToH2_norm (x y : P9Pt) : ‖x - y‖ ≤ ‖p9ToH2Pt x - p9ToH2Pt y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => by
    have h21 : ‖(p9ToH2Pt x - p9ToH2Pt y).2.1‖ ≤ ‖p9ToH2Pt x - p9ToH2Pt y‖ := (le_max_left _ _).trans (le_max_right _ _)
    have h22 : ‖(p9ToH2Pt x - p9ToH2Pt y).2.2‖ ≤ ‖p9ToH2Pt x - p9ToH2Pt y‖ := (le_max_right _ _).trans (le_max_right _ _)
    fin_cases a <;> [exact le_max_left _ _; exact le_trans (by simpa [p9ToH2Pt] using norm_le_pi_norm (p9ToH2Pt x - p9ToH2Pt y).2.1 (0 : Fin 2)) h21;
      exact le_trans (by simpa [p9ToH2Pt] using norm_le_pi_norm (p9ToH2Pt x - p9ToH2Pt y).2.2 (0 : Fin 2)) h22; exact le_trans (by simpa [p9ToH2Pt] using norm_le_pi_norm (p9ToH2Pt x - p9ToH2Pt y).2.2 (1 : Fin 2)) h22;
      exact le_trans (by simpa [p9ToH2Pt] using norm_le_pi_norm (p9ToH2Pt x - p9ToH2Pt y).2.1 (1 : Fin 2)) h21]
private lemma h4re_symp_cont {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hC : IsCalibratedAffineObject Lam (opToCalibratedAffine O))
    (hSub : ∀ a b, O.OOp a b ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.OOp a b) (O.OY a b)) (a b : ι) : ContinuousOn (f1ContactSymplect (O.phiY a b) (O.cY a b)) (O.OOp a b) :=
  h4re_cont_f1ContactToPhase.comp_continuousOn (((hC.1.1.2.2.2.1 a b).continuousOn.comp (h4re_cont_f1PhaseToContact.mono (hSub a b).1) (hSub a b).2).prodMk
    ((((hC.1.2.1.1.1 a b).continuousOn.comp (h4re_cont_f1PhaseToContact.mono (hSub a b).1) (hSub a b).2).inv₀ fun _ h => (h4re_c_inv hC (j := b) (y2 := O.phiY a b _) ⟨(hSub a b).2 h, rfl⟩).2.1).mul ((continuous_apply 0).comp continuous_snd).continuousOn))

private def h4re_Dgood {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h4re_Dgood_props (hC2a : T_h_4c2a_local_quant_and_unitary_v1) {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY) (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY) (hD1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w) (hD2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hU1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i)) (hU2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hcomp : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h) (i : ι) (j : κ) :
    let Phi_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i; let PhiInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j; let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Phi_c y'))⁻¹
    IsOpen (h4re_Dgood O1 O2 h i j) ∧ f1IsConic (h4re_Dgood O1 O2 h i j) ∧ ContinuousOn (opCompPhaseMap O1 h i j) (h4re_Dgood O1 O2 h i j) ∧
    (∀ q ∈ h4re_Dgood O1 O2 h i j, AtlasInChart O2.OY (h.f (i, Phi_c (f1PhaseToContact q))) j ∧ PhiInv_c (Phi_c (f1PhaseToContact q)) = f1PhaseToContact q ∧ h.unit i j (Phi_c (f1PhaseToContact q)) ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ h4re_Dgood O1 O2 h i j → ∀ q1 ∈ W, let y1 := f1PhaseToContact q1
      ∃ r1 : ℝ, 0 < r1 ∧ AnalyticOnNhd ℂ Phi_c (Metric.ball y1 r1) ∧ AnalyticOnNhd ℂ PhiInv_c (Metric.ball (Phi_c y1) r1) ∧ AnalyticOnNhd ℂ c_c (Metric.ball y1 r1) ∧ c_c y1 ≠ 0 ∧
        (∀ y ∈ Metric.ball y1 r1, ∀ v : P9Pt, p81ContactForm (Phi_c y) (fderiv ℂ Phi_c y v) = c_c y * p81ContactForm y v) ∧ (∀ᶠ y in 𝓝 y1, PhiInv_c (Phi_c y) = y) ∧ (∀ᶠ z in 𝓝 (Phi_c y1), Phi_c (PhiInv_c z) = z) ∧
        h2ConicTube (p9ToH2Pt y1) r1 ⊆ W ∧ h2ConicTube (p9ToH2Pt (Phi_c y1)) r1 ⊆ O1.UOp i ∧ ∀ q ∈ h2ConicTube (p9ToH2Pt y1) r1, opCompPhaseMap O1 h i j q = f1ContactSymplect Phi_c c_c q) := by
  intro Phi_c PhiInv_c c_c
  have hVsrc := hcomp.2.2.2.1.1; have hVtgt := hcomp.2.2.2.2.1.1; have hf := hcomp.2.2.2.2.2.1; have hfInv := hcomp.2.2.2.2.2.2.1; have hunit_d := hcomp.2.2.2.2.2.2.2.2.2.1; have hunit_c := hcomp.2.2.2.2.2.2.2.2.2.2.1
  have hDomInv := h4re_isOpen_atlasInChart_hol hAt1 (hVtgt j).1 (g := fun y' => h.fInv (j, y')) (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4re_isOpen_atlasInChart_hol hAt2 (hVsrc i).1 (g := fun y => h.f (i, y)) (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Phi_c y' ∈ h.Vsrc i}; let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ PhiInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1; have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t, AtlasInChart O2.OY (h.f (i, Phi_c y')) j ∧ PhiInv_c (Phi_c y') = y' ∧ Phi_c y' ∈ B_s := fun y' ⟨⟨hy'V, hy'In⟩, hyV⟩ => by
    have hc := h4re_atlasMapsTo_coord hAt1 hAt2 hf.1 (p := (i, Phi_c y')) (q := (j, y')) (i := i) (j := j) (by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      (by simpa [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)] using hyV) (by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V) (hcomp.2.2.2.2.2.2.2.2.1 _ _ ⟨(j, y'), h4re_atlasSame_refl hAt2 ((hVtgt j).2 hy'V), hy'V, h4re_atlasSame_chart hy'In⟩)
    simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV), (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)] at hc; exact ⟨hc.1, hc.2, ⟨⟨hyV, hc.1⟩, by dsimp [PhiInv_c, atlasCoord]; rw [hc.2]; exact hy'V⟩⟩
  have hBs_inv : ∀ y ∈ B_s, AtlasInChart O1.OY (h.fInv (j, PhiInv_c y)) i ∧ Phi_c (PhiInv_c y) = y ∧ PhiInv_c y ∈ B_t := fun y ⟨⟨hyV, hyIn⟩, hy'V⟩ => by
    have hc := h4re_atlasMapsTo_coord hAt2 hAt1 hfInv.1 (p := (j, PhiInv_c y)) (q := (i, y)) (i := j) (j := i) (by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      (by simpa [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)] using hy'V) (by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV) (hcomp.2.2.2.2.2.2.2.1 _ _ ⟨(i, y), h4re_atlasSame_refl hAt1 ((hVsrc i).2 hyV), hyV, h4re_atlasSame_chart hyIn⟩)
    simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V), (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)] at hc; exact ⟨hc.1, hc.2, ⟨⟨hy'V, hc.1⟩, by dsimp [Phi_c, atlasCoord]; rw [hc.2]; exact hyV⟩⟩
  have hPhi_an : AnalyticOnNhd ℂ Phi_c B_t := hC2a.1.2.1 _ _ _ _ hBto (hDomInv.2.mono fun _ h => h.1); have hPhiInv_an : AnalyticOnNhd ℂ PhiInv_c B_s := hC2a.1.2.1 _ _ _ _ hBso (hDomFwd.2.mono fun _ h => h.1)
  have hc_ne : ∀ y' ∈ B_t, c_c y' ≠ 0 := fun y' hy' => inv_ne_zero (hunit_c i (Phi_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hc_an : AnalyticOnNhd ℂ c_c B_t := fun y' hy' => ((hC2a.1.1 _ _ _ hBso ((hunit_d i j).1.mono fun _ h => h.1) _ (hBt_fwd y' hy').2.2).comp (hPhi_an y' hy')).inv (hunit_c i (Phi_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hOp_eq : ∀ q, opCompPhaseMap O1 h i j q = f1ContactSymplect Phi_c c_c q := fun q => by simp [opCompPhaseMap, f1ContactSymplect, Phi_c, c_c]
  have hPre_o : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} := (h4re_cont_f1PhaseToContact.mono (hU2 j).2.2).isOpen_inter_preimage (hU2 j).1 hBto
  have hOp_cont : ContinuousOn (opCompPhaseMap O1 h i j) {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    ContinuousOn.congr (f := fun q => f1ContactToPhase (Phi_c (f1PhaseToContact q)) ((c_c (f1PhaseToContact q))⁻¹ * q.2 0))
      (h4re_cont_f1ContactToPhase.comp_continuousOn ((hPhi_an.continuousOn.comp (h4re_cont_f1PhaseToContact.mono fun _ h => (hU2 j).2.2 h.1) fun _ h => h.2).prodMk
        (((hc_an.continuousOn.comp (h4re_cont_f1PhaseToContact.mono fun _ h => (hU2 j).2.2 h.1) fun _ h => h.2).inv₀ fun _ h => hc_ne _ h.2).mul ((continuous_apply 0).comp continuous_snd).continuousOn))) fun q _ => hOp_eq q
  have hDg_eq : h4re_Dgood O1 O2 h i j = {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by ext q; simp [h4re_Dgood, opCompDtgt, B_t, Phi_c]; tauto
  refine ⟨by rw [hDg_eq]; exact hOp_cont.isOpen_inter_preimage hPre_o (hU1 i).1,
    fun q hq c hc => ⟨⟨(hU2 j).2.1 q hq.1.1 c hc, by simpa [h4re_f1PhaseToContact_smul _ hc] using hq.1.2.1, by simpa [h4re_f1PhaseToContact_smul _ hc] using hq.1.2.2.1, by rw [h4re_opCompPhaseMap_smul _ _ _ _ q hc]; exact (hU1 i).2 _ hq.1.2.2.2 c hc⟩, by simpa [h4re_f1PhaseToContact_smul _ hc] using hq.2⟩,
    hOp_cont.mono fun q hq => by rw [hDg_eq] at hq; exact hq.1,
    fun q hq => ⟨(hBt_fwd _ ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩).1, (hBt_fwd _ ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩).2.1, (hunit_c i _ j hq.2 (hBt_fwd _ ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩).1).1⟩, fun W hWo hWc hWs q1 hq1 => ?_⟩
  have hq1g := hWs hq1; have hy1_bt : f1PhaseToContact q1 ∈ B_t := ⟨⟨hq1g.1.2.1, hq1g.1.2.2.1⟩, hq1g.2⟩; have hy1_bs := (hBt_fwd _ hy1_bt).2.2; have hq1_0 := (hU2 j).2.2 hq1g.1.1
  have hW_emb : f1ContactToPhase (f1PhaseToContact q1) 1 ∈ W := by have hsc := hWc _ hq1 (q1.2 0)⁻¹ (inv_ne_zero hq1_0); have h1 := h4re_f1ContactToPhase_smul (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹; rw [h4re_f1ContactToPhase_phaseToContact hq1_0, inv_mul_cancel₀ hq1_0] at h1; rwa [h1] at hsc
  have hU1_emb : f1ContactToPhase (Phi_c (f1PhaseToContact q1)) 1 ∈ O1.UOp i := by
    have hne := mul_ne_zero (hunit_c i _ j hy1_bt.2 (hBt_fwd _ hy1_bt).1).1 hq1_0; have hsc := (hU1 i).2 _ hq1g.1.2.2.2 _ (inv_ne_zero hne)
    change ((f1ContactToPhase (Phi_c (f1PhaseToContact q1)) _).1, _ • (f1ContactToPhase (Phi_c (f1PhaseToContact q1)) _).2) ∈ O1.UOp i at hsc; rwa [h4re_f1ContactToPhase_smul, inv_mul_cancel₀ hne] at hsc
  obtain ⟨r_bt, hr_bt, hbt_s⟩ := Metric.isOpen_iff.mp hBto _ hy1_bt; obtain ⟨r_bs, hr_bs, hbs_s⟩ := Metric.isOpen_iff.mp hBso _ hy1_bs
  obtain ⟨r_w, hr_w, hw_s⟩ := Metric.isOpen_iff.mp (hWo.preimage (h4re_cont_f1ContactToPhase.comp (continuous_id.prodMk (continuous_const (y := (1 : ℂ)))))) (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hu_s⟩ := Metric.isOpen_iff.mp ((hU1 i).1.preimage (h4re_cont_f1ContactToPhase.comp (continuous_id.prodMk (continuous_const (y := (1 : ℂ)))))) (Phi_c (f1PhaseToContact q1)) hU1_emb
  let r1 := min (min r_bt r_bs) (min r_w r_u)
  have hr_bt1 : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hbt_s
  have hr_bs1 : Metric.ball (Phi_c (f1PhaseToContact q1)) r1 ⊆ B_s := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hbs_s
  refine ⟨r1, by positivity, hPhi_an.mono hr_bt1, hPhiInv_an.mono hr_bs1, hc_an.mono hr_bt1, hc_ne _ hy1_bt, fun y hy v => ?_,
    Filter.eventually_of_mem (hBto.mem_nhds hy1_bt) fun y hy => (hBt_fwd y hy).2.1, Filter.eventually_of_mem (hBso.mem_nhds hy1_bs) fun z hz => (hBs_inv z hz).2.1,
    fun q hq => by have hsc := hWc _ (hw_s (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_le_of_lt (h4re_p9ToH2_norm _ _) (hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))) (q.2 0) hq.1; dsimp only [Function.comp_apply, id_eq] at hsc; rwa [h4re_f1ContactToPhase_smul, mul_one, h4re_f1ContactToPhase_phaseToContact hq.1] at hsc,
    fun q hq => by have hsc := (hU1 i).2 _ (hu_s (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_le_of_lt (h4re_p9ToH2_norm _ _) (hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))) (q.2 0) hq.1; dsimp only [Function.comp_apply, id_eq] at hsc; rwa [h4re_f1ContactToPhase_smul, mul_one, h4re_f1ContactToPhase_phaseToContact hq.1] at hsc,
    fun q _ => hOp_eq q⟩
  have hybt := hr_bt1 hy; have ⟨hIn, hlr, hms⟩ := hBt_fwd y hybt; have ⟨hu_ne, hu_c⟩ := hunit_c i (Phi_c y) j hybt.2 hIn
  have hfd : fderiv ℂ PhiInv_c (Phi_c y) (fderiv ℂ Phi_c y v) = v := congrFun (congrArg DFunLike.coe (((hPhiInv_an _ hms).differentiableAt.hasFDerivAt.comp y (hPhi_an y hybt).differentiableAt.hasFDerivAt).unique ((hasFDerivAt_id y).congr_of_eventuallyEq (Filter.eventually_of_mem (hBto.mem_nhds hybt) fun w hw => (hBt_fwd w hw).2.1)))) v
  have h2 := hu_c (fderiv ℂ Phi_c y v); change O2.alphaY j (PhiInv_c (Phi_c y)) (fderiv ℂ PhiInv_c (Phi_c y) (fderiv ℂ Phi_c y v)) = h.unit i j (Phi_c y) * O1.alphaY i (Phi_c y) (fderiv ℂ Phi_c y v) at h2
  rw [hlr, hfd, hD2 j y ((hVtgt j).2 hybt.1.1), hD1 i (Phi_c y) ((hVsrc i).2 hybt.2)] at h2; dsimp [c_c]; rw [h2]; field_simp [hu_ne]

private abbrev h4re_WopSpec {ι : Type} (O : IndependentOperatorTuple ι) (c : ι → ι) (J1 J2 : CalibratedAffineHom ι ι) (W : ι → Set F1PhasePt) : Prop :=
  ∀ i, IsOpen (W i) ∧ f1IsConic (W i) ∧ W i ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J1) i (c i) ∩ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J2) i (c i) ∧ ∀ q ∈ W i, opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J1) i (c i) q = opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J2) i (c i) q
private abbrev h4re_WcovSpec {ι : Type} (O : IndependentOperatorTuple ι) (c : ι → ι) (J1 J2 : CalibratedAffineHom ι ι) (W : ι → Set F1PhasePt) : Prop :=
  ∀ (i : ι) (a1 a2 : Bool) (z : ℂ × ℂ) (a1' a2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → AtlasInChart (conjOpTuple O).OY ((conjOpTuple O).Q 0 a1 a2 z) i → AtlasInChart O.OY (O.Q 0 a1' a2' z') (c i) →
    atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 a1 a2 z) i ∈ (conjCalibratedAffineHom J1).Vsrc i → atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 a1 a2 z) i ∈ (conjCalibratedAffineHom J2).Vsrc i →
    atlasCoord O.phiY (O.Q 0 a1' a2' z') (c i) ∈ (conjCalibratedAffineHom J1).Vtgt (c i) → atlasCoord O.phiY (O.Q 0 a1' a2' z') (c i) ∈ (conjCalibratedAffineHom J2).Vtgt (c i) →
    AtlasMapsTo (conjOpTuple O).OY (conjOpTuple O).phiY O.OY O.phiY (conjCalibratedAffineHom J1).Vsrc (conjCalibratedAffineHom J1).f ((conjOpTuple O).Q 0 a1 a2 z) (O.Q 0 a1' a2' z') →
    AtlasMapsTo (conjOpTuple O).OY (conjOpTuple O).phiY O.OY O.phiY (conjCalibratedAffineHom J2).Vsrc (conjCalibratedAffineHom J2).f ((conjOpTuple O).Q 0 a1 a2 z) (O.Q 0 a1' a2' z') → f1ContactToPhase (atlasCoord O.phiY (O.Q 0 a1' a2' z') (c i)) t' ∈ W i
private abbrev h4re_WsqSpec {ι : Type} (O : IndependentOperatorTuple ι) (c : ι → ι) (J1 J2 : CalibratedAffineHom ι ι) (W W_sq : ι → Set F1PhasePt) : Prop :=
  ∀ i, IsOpen (W_sq i) ∧ f1IsConic (W_sq i) ∧ W_sq i ⊆ opRealDsqV2 O J1 c i ∩ opRealDsqV2 O J2 c i ∧ W_sq i ⊆ W (c i) ∧
    Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J1) (c i) i) (W_sq i) (f1ConjPhaseSet (W i ∩ h4re_Dgood (conjOpTuple O) O (conjCalibratedAffineHom J1) i (c i)))
private abbrev h4re_PConjSpec {ι : Type} (O : IndependentOperatorTuple ι) (c : ι → ι) (J1 J2 : CalibratedAffineHom ι ι) (W : ι → Set F1PhasePt) (JOp1 JOp2 : ι → F1ZSym → F1ZSym) (P : ι → F1ZSym) : Prop :=
  ∀ i, g5IsNormalizedUnitary (W i) (P i) ∧ ∀ (Vs Vt : Set F1PhasePt), IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ W i →
    Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J1) i (c i)) Vt Vs → Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J2) i (c i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp2 i A) (g5Ad (P i) m (JOp1 i A))

section RealOps
variable {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {chartSwap : ι → ι} {rbar r : MPt → ι → H3ModQ → Prop}
  {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar}
  {J_aff J_aff1 J_aff2 J_aff3 : CalibratedAffineHom ι ι} {JOp JOp' JOp1 JOp2 JOp3 : ι → F1ZSym → F1ZSym} {TOp TOp1 TOp2 TOp3 : ι → ι → F1ZSym}
  {ZOp ZOp1 ZOp2 ZOp3 : ι → F1ZSym} {jMod jMod1 jMod2 jMod3 : ι → OpModSec → OpModSec} {P P' P12 P23 : ι → F1ZSym} {W_op W_sq : ι → Set F1PhasePt}
  {C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r}
  {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r}
  {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r}
  {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff3).base 0) r}

private lemma h4re_R_J0 (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    (conjCalibratedAffineHom J_aff).base 0 = 0 := hR.1.2.1.2.1
private lemma h4re_R_Vtgt (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ i, IsOpen ((conjCalibratedAffineHom J_aff).Vtgt i) ∧
      (conjCalibratedAffineHom J_aff).Vtgt i ⊆ (opToCalibratedAffine O).U i := hR.1.2.1.2.2.2.2.1.1
private lemma h4re_R_f (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ p q : ι × (Fin 5 → ℂ),
      p.2 ∈ (conjCalibratedAffineHom J_aff).Vsrc p.1 → q.2 ∈ (conjCalibratedAffineHom J_aff).Vsrc q.1 →
      AtlasSame (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi p q →
      AtlasSame (opToCalibratedAffine O).O (opToCalibratedAffine O).phi
        ((conjCalibratedAffineHom J_aff).f p) ((conjCalibratedAffineHom J_aff).f q) := hR.1.2.1.2.2.2.2.2.1.1
private lemma h4re_R_fInv (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ p q : ι × (Fin 5 → ℂ),
      p.2 ∈ (conjCalibratedAffineHom J_aff).Vtgt p.1 → q.2 ∈ (conjCalibratedAffineHom J_aff).Vtgt q.1 →
      AtlasSame (opToCalibratedAffine O).O (opToCalibratedAffine O).phi p q →
      AtlasSame (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
        ((conjCalibratedAffineHom J_aff).fInv p) ((conjCalibratedAffineHom J_aff).fInv q) := hR.1.2.1.2.2.2.2.2.2.1.1
private lemma h4re_R_toInv (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ p q,
      AtlasMapsTo (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
        (opToCalibratedAffine O).O (opToCalibratedAffine O).phi
        (conjCalibratedAffineHom J_aff).Vsrc (conjCalibratedAffineHom J_aff).f p q →
      AtlasMapsTo (opToCalibratedAffine O).O (opToCalibratedAffine O).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
        (conjCalibratedAffineHom J_aff).Vtgt (conjCalibratedAffineHom J_aff).fInv q p := hR.1.2.1.2.2.2.2.2.2.2.1
private lemma h4re_R_ofInv (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ p q,
      AtlasMapsTo (opToCalibratedAffine O).O (opToCalibratedAffine O).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
        (conjCalibratedAffineHom J_aff).Vtgt (conjCalibratedAffineHom J_aff).fInv q p →
      AtlasMapsTo (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
        (opToCalibratedAffine O).O (opToCalibratedAffine O).phi
        (conjCalibratedAffineHom J_aff).Vsrc (conjCalibratedAffineHom J_aff).f p q := hR.1.2.1.2.2.2.2.2.2.2.2.1
private lemma h4re_R_unit (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ (i : ι) (y : Fin 5 → ℂ) (j : ι),
      y ∈ (conjCalibratedAffineHom J_aff).Vsrc i →
      AtlasInChart (opToCalibratedAffine O).O ((conjCalibratedAffineHom J_aff).f (i, y)) j →
      (conjCalibratedAffineHom J_aff).unit i j y ≠ 0 ∧
      ∀ w : Fin 5 → ℂ,
        (opToCalibratedAffine O).alpha j (atlasCoord (opToCalibratedAffine O).phi ((conjCalibratedAffineHom J_aff).f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord (opToCalibratedAffine O).phi ((conjCalibratedAffineHom J_aff).f (i, y')) j) y w) =
        (conjCalibratedAffineHom J_aff).unit i j y * (conjCalibratedAffineTuple (opToCalibratedAffine O)).alpha i y w := hR.1.2.1.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_R_uc (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ (i i2 j j2 : ι) (y y2 : Fin 5 → ℂ),
      y ∈ (conjCalibratedAffineHom J_aff).Vsrc i → y2 ∈ (conjCalibratedAffineHom J_aff).Vsrc i2 →
      AtlasSame (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi (i, y) (i2, y2) →
      AtlasInChart (opToCalibratedAffine O).O ((conjCalibratedAffineHom J_aff).f (i, y)) j →
      AtlasInChart (opToCalibratedAffine O).O ((conjCalibratedAffineHom J_aff).f (i2, y2)) j2 →
      let y' := atlasCoord (opToCalibratedAffine O).phi ((conjCalibratedAffineHom J_aff).f (i, y)) j
      (conjCalibratedAffineHom J_aff).unit i2 j2 y2 * (conjCalibratedAffineTuple (opToCalibratedAffine O)).c i i2 y =
        (opToCalibratedAffine O).c j j2 y' * (conjCalibratedAffineHom J_aff).unit i j y ∧
      ((conjCalibratedAffineHom J_aff).unit i2 j2 y2)⁻¹ * (conjCalibratedAffineTuple (opToCalibratedAffine O)).a i i2 y +
          (conjCalibratedAffineHom J_aff).shift i2 j2 y2 =
        ((opToCalibratedAffine O).c j j2 y')⁻¹ * (conjCalibratedAffineHom J_aff).shift i j y + (opToCalibratedAffine O).a j j2 y' := hR.1.2.1.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_R_op (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ i,
      f1IsSheafLocalOpMap ((conjOpTuple O).UOp i) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i))
        (JOp i) (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      f1ZIsAnalytic 0 (opRealDsqV2 O J_aff chartSwap i) (ZOp i) ∧
      f1FirstUnitClass (opRealDsqV2 O J_aff chartSwap i) (ZOp i) ∧
      f1ZEqOn (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (f1ZAdjoint 0 (ZOp i)) (ZOp i)) f1ZOne ∧
      f1ZEqOn (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (ZOp i) (f1ZAdjoint 0 (ZOp i))) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opRealDsqV2 O J_aff chartSwap i →
        V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt
            (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P))))
            (f1ZProd m 0 (f1ZProd 0 m (ZOp i) P) (f1ZAdjoint 0 (ZOp i)))) ∧
      f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i)) := hR.2.2.2.2.2.1
private lemma h4re_R_ov (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ i j,
      let Dov := opCompDov (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i j (chartSwap i) (chartSwap j)
      f1ZIsAnalytic 0 Dov (TOp i j) ∧
      f1FirstUnitClass Dov (TOp i j) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i j)) (TOp i j)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i j) (f1ZAdjoint 0 (TOp i j))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ (conjOpTuple O).UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q =>
          opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) j (chartSwap j)
            (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j))
              (O.cY (chartSwap i) (chartSwap j)) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt
            (JOp i ((conjOpTuple O).phiOp i j P))
            (f1ZProd m 0
              (f1ZProd 0 m (TOp i j) (O.phiOp (chartSwap i) (chartSwap j) (JOp j P)))
              (f1ZAdjoint 0 (TOp i j))) := hR.2.2.2.2.2.2.1
private lemma h4re_R_d3 (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ i j k,
      let D3 := opCompD3 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i j k (chartSwap i) (chartSwap j) (chartSwap k)
      f1ZEqOn D3
        (f1ZProd 0 0
          (f1ZProd 0 0 (TOp i j) (O.phiOp (chartSwap i) (chartSwap j) (TOp j k)))
          (O.COp (chartSwap i) (chartSwap j) (chartSwap k)))
        (f1ZProd 0 0 (JOp i ((conjOpTuple O).COp i j k)) (TOp i k)) := hR.2.2.2.2.2.2.2.1
private lemma h4re_R_mod (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ i,
      (∀ W_src W_tgt, OpCompModPair (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod i m1) (jMod i m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (jMod i (opModAdd m1 m2)) (opModAdd (jMod i m1) (jMod i m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod i (opModSmul c v)) (opModSmul c (jMod i v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod i v))) ∧
      (∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpCompModBiPair (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (jMod i v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (jMod i (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt,
        OpCompModPair (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) W_src W_tgt →
        OpModDomLiftsInto (conjOpTuple O) 0 i U_src W_src →
        OpModDomLiftsInto O 0 (chartSwap i) U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
        Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt
            (jMod i ((conjOpTuple O).modAct 0 i P v))
            (O.modAct 0 (chartSwap i) (JOp i P) (jMod i v))) ∧
      (∀ W_sq,
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opRealDmodSqV2 O J_aff chartSwap i →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq
            (jMod (chartSwap i) (opModSecConj (jMod i (opModSecConj v))))
            (O.modAct 0 i (ZOp i) v)) := hR.2.2.2.2.2.2.2.2.1
private lemma h4re_R_modOv (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∀ i j W_src W_ov,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) j (chartSwap j) ∩ opModDomOv (conjOpTuple O) 0 j i →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i j (chartSwap i) (chartSwap j) →
      (∀ pt' ∈ W_ov,
        ∀ q1 : ℂ × ℂ,
          AtlasMapsTo (conjOpTuple O).OY (conjOpTuple O).phiY O.OY O.phiY
            (conjCalibratedAffineHom J_aff).Vsrc (conjCalibratedAffineHom J_aff).f
            ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q1)
            (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt'.1) →
          (p1p1Coord ((conjOpTuple O).modPatch i) ((conjOpTuple O).modPatch j) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov
          (jMod i ((conjOpTuple O).tauMod 0 i j v))
          (O.modAct 0 (chartSwap i) (TOp i j) (O.tauMod 0 (chartSwap i) (chartSwap j) (jMod j v))) := hR.2.2.2.2.2.2.2.2.2.1
private lemma h4re_R_modSq (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt),
        (conjOpTuple O).coneFrame x ≠ 0 ∧ O.coneFrame ((conjCalibratedAffineHom J_aff).base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O.coneLocSys ((conjCalibratedAffineHom J_aff).base x)) ((conjOpTuple O).coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * (conjOpTuple O).coneFrame x =
          O.coneFrame ((conjCalibratedAffineHom J_aff).base x) := hR.2.2.2.2.2.2.2.2.2.2.1
private lemma h4re_R_cover (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    ∃ cover : Finset (H4RootedPhysicalSliceWindowV1
          (h := conjCalibratedAffineHom J_aff) (k := fun i _ => JOp i) Cbar C),
      (∀ R ∈ cover, R.P.j = chartSwap R.P.i) ∧
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (O.modPatch R.P.j).1 (O.modPatch R.P.j).2 w ∧
        (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i) := hR.2.2.2.2.2.2.2.2.2.2.2

private lemma h4re_rebuild_W_sq (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) (hO : IsIndependentOperatorObjectV2 Lam O)
    (hR1 : IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1) (hR2 : IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2)
    (hGe : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff1 J_aff2) (hWop : h4re_WopSpec O chartSwap J_aff1 J_aff2 W_op) (hWcov : h4re_WcovSpec O chartSwap J_aff1 J_aff2 W_op) :
    ∃ W_sq : ι → Set F1PhasePt, h4re_WsqSpec O chartSwap J_aff1 J_aff2 W_op W_sq ∧ ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∃ i : ι, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧ f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ W_sq i := by
  let Obar := conjOpTuple O; let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1; have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1; have hswap := hR1.2.1
  have hDg1 := fun i => h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR1.1.2.1 (chartSwap i) i
  have hDg1' := fun i => h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR1.1.2.1 i (chartSwap i)
  let W_sq : ι → Set F1PhasePt := fun i => (opRealDsqV2 O J_aff1 chartSwap i ∩ W_op (chartSwap i) ∩ h4re_Dgood Obar O J_rev1 (chartSwap i) i) ∩ (opCompPhaseMap Obar J_rev1 (chartSwap i) i) ⁻¹' (f1ConjPhaseSet (W_op i ∩ h4re_Dgood Obar O J_rev1 i (chartSwap i)))
  have hWsq_o : ∀ i, IsOpen (W_sq i) := fun i => ((hDg1 i).2.2.1.mono fun _ h => h.2).isOpen_inter_preimage ((isOpen_interior.inter (hWop (chartSwap i)).1).inter (hDg1 i).1) (h4re_conjPhase_open ((hWop i).1.inter (hDg1' i).1))
  have hWsq_c : ∀ i, f1IsConic (W_op i ∩ h4re_Dgood Obar O J_rev1 i (chartSwap i)) := fun i x hx s hs => ⟨(hWop i).2.1 x hx.1 s hs, (hDg1' i).2.1 x hx.2 s hs⟩
  refine ⟨W_sq, fun i => ⟨hWsq_o i, fun q ⟨⟨⟨hq1, hqW⟩, hqD⟩, hqM⟩ c hc => ⟨⟨⟨((h4re_R_op hR1) i).2.1.2.2.1 q hq1 c hc, (hWop (chartSwap i)).2.1 q hqW c hc⟩, (hDg1 i).2.1 q hqD c hc⟩, by rw [Set.mem_preimage, h4re_opCompPhaseMap_smul _ _ _ _ q hc]; exact h4re_conjPhase_conic (hWsq_c i) _ hqM c hc⟩,
    fun q hq => ⟨hq.1.1.1, interior_maximal (fun x hx => by
      have hpeq := (hWop (chartSwap i)).2.2.2 x hx.1.1.2; rw [hswap i] at hpeq
      exact ⟨by simpa [hswap i] using ((hWop (chartSwap i)).2.2.1 hx.1.1.2).2, by rw [← hpeq]; exact ((hWop i).2.2.1 hx.2.1).2, by rw [← hpeq, ← (hWop i).2.2.2 _ hx.2.1]; exact (interior_subset hx.1.1.1).2.2⟩) (hWsq_o i) hq⟩,
    fun _ h => h.1.1.2, fun _ h => h.2⟩, fun ab1 ab2 z t ht => ?_⟩
  obtain ⟨i, hIn, hqDsq⟩ := hR1.2.2.2.2.1 ab1 ab2 z t ht; let p' := O.Q 0 ab1 ab2 z; let y' := atlasCoord O.phiY p' i; let q := f1ContactToPhase y' t; have hqs := interior_subset hqDsq
  have hy' : f1PhaseToContact q = y' := h4re_f1PhaseToContact_contactToPhase y' ht; have hy'V1 : y' ∈ J_rev1.Vtgt i := hy' ▸ hqs.1.2.1; have hInvIn : AtlasInChart Obar.OY (J_rev1.fInv (i, y')) (chartSwap i) := hy' ▸ hqs.1.2.2.1
  let y := atlasCoord Obar.phiY (J_rev1.fInv (i, y')) (chartSwap i); let q1 := opCompPhaseMap Obar J_rev1 (chartSwap i) i q
  have hq1_0 : q1.2 0 ≠ 0 := fun hz => ((h4re_O_p0 hO) (chartSwap i)).1 hqs.2.1.1 (show (conjVec q1.2) 0 = 0 by simp [conjVec, hz])
  have hq1_c : f1PhaseToContact q1 = y := by have h1 : q1 = f1ContactToPhase y (J_rev1.unit (chartSwap i) i y * t) := (by dsimp [q1, opCompPhaseMap, y]; rw [hy']; simp [q, f1ContactToPhase]); rw [h1]; exact h4re_f1PhaseToContact_contactToPhase y (by simpa [h1, f1ContactToPhase] using hq1_0)
  have hcq1_c : f1PhaseToContact (conjVec q1.1, conjVec q1.2) = conjVec y := by rw [← hq1_c]; funext a; fin_cases a <;> simp [f1PhaseToContact, conjVec]
  have hcq_c : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec y' := by rw [← hy']; funext a; fin_cases a <;> simp [f1PhaseToContact, conjVec]
  have hcy_V : conjVec y ∈ J_rev1.Vtgt (chartSwap i) := hcq1_c ▸ hqs.2.1.2.1; have hcy_In : AtlasInChart Obar.OY (J_rev1.fInv (chartSwap i, conjVec y)) i := hcq1_c ▸ hqs.2.1.2.2.1
  have hcy_coord : atlasCoord Obar.phiY (J_rev1.fInv (chartSwap i, conjVec y)) i = conjVec y' := by
    have h0 : f1PhaseToContact (opCompPhaseMap Obar J_rev1 i (chartSwap i) (conjVec q1.1, conjVec q1.2)) = conjVec y' := by rw [hqs.2.2, hcq_c]
    have hne : (opCompPhaseMap Obar J_rev1 i (chartSwap i) (conjVec q1.1, conjVec q1.2)).2 0 ≠ 0 := by rw [hqs.2.2]; exact fun hz => ht (by simpa [q, f1ContactToPhase, conjVec] using hz)
    have hne' : J_rev1.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev1.fInv (chartSwap i, conjVec y)) i) * (conjVec q1.2 0) ≠ 0 := by simpa [opCompPhaseMap, hcq1_c, f1ContactToPhase] using hne
    have hph := h4re_f1PhaseToContact_contactToPhase (atlasCoord Obar.phiY (J_rev1.fInv (chartSwap i, conjVec y)) i) hne'
    dsimp only [opCompPhaseMap] at h0; rw [hcq1_c] at h0; exact hph.symm.trans h0
  have hm_bar := (h4re_R_ofInv hR1) (i, conjVec y') (chartSwap i, conjVec y) ⟨(chartSwap i, conjVec y), h4re_atlasSame_refl hAt2 (((h4re_R_Vtgt hR1) _).2 hcy_V), hcy_V, ⟨hcy_In, hcy_coord⟩⟩
  obtain ⟨r1, r2, hr⟩ := hR1.1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds; let p_bar := Obar.Q 0 ab2 ab1 (conjAngular z)
  have hp_bar_same : AtlasSame Obar.OY Obar.phiY p_bar (i, conjVec y') := by
    rw [show p_bar = conjAtlasPt p' by simp [p_bar, p', Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4re_sigma_zero, h4re_conjAngular_invol]]; exact (h4re_conj_atlasSame (C := opToCalibratedAffine O)).mpr (h4re_atlasSame_chart hIn)
  let a'' := (r1 ab2 (conjAngular z).1).1; let b'' := (r2 ab1 (conjAngular z).2).1; let z'' := ((r1 ab2 (conjAngular z).1).2, (r2 ab1 (conjAngular z).2).2)
  have hm_sky : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev1.Vsrc J_rev1.f p_bar (O.Q 0 a'' b'' z'') := by have h0 := (hr ab2 ab1 (conjAngular z)).1; rw [(h4re_R_J0 hR1)] at h0; exact h0
  have hcy_sky : AtlasSame O.OY O.phiY (O.Q 0 a'' b'' z'') (chartSwap i, conjVec y) :=
    let ⟨_, hp0, hp0V, hf0⟩ := hm_sky; let ⟨_, hp1, hp1V, hf1⟩ := hm_bar; h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 hf0) (h4re_atlasSame_trans hAt2 ((h4re_R_f hR1) _ _ hp0V hp1V (h4re_atlasSame_trans hAt1 (h4re_atlasSame_symm hAt1 hp0) (h4re_atlasSame_trans hAt1 hp_bar_same hp1))) hf1)
  let p_mid_bar := Obar.Q 0 b'' a'' (conjAngular z'')
  have hy_sky : AtlasSame Obar.OY Obar.phiY p_mid_bar (chartSwap i, y) := by
    rw [show p_mid_bar = conjAtlasPt (O.Q 0 a'' b'' z'') by simp [p_mid_bar, Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4re_sigma_zero, h4re_conjAngular_invol]]
    exact show AtlasSame (conjCalibratedAffineTuple (opToCalibratedAffine O)).O (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi _ _ by simpa only [conjAtlasPt, h4re_conjVec_invol] using (h4re_conj_atlasSame (C := opToCalibratedAffine O)).mpr hcy_sky
  have hy_eq : atlasCoord Obar.phiY p_mid_bar (chartSwap i) = y := hy_sky.2; have hy_V1 : y ∈ J_rev1.Vsrc (chartSwap i) := by rw [← hy_eq]; exact hR1.2.2.1 b'' a'' (conjAngular z'') (chartSwap i) hy_sky.1
  have hm1_fwd : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev1.Vsrc J_rev1.f p_mid_bar p' := (h4re_R_ofInv hR1) p_mid_bar p' ⟨(i, y'), h4re_atlasSame_chart hIn, hy'V1, h4re_atlasSame_trans hAt1 (h4re_atlasSame_chart hInvIn) (h4re_atlasSame_symm hAt1 hy_sky)⟩
  have hGe_rev : CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple (opToCalibratedAffine O)) (opToCalibratedAffine O) J_rev1 J_rev2 := by simpa only [((h4re_G5d_conjObj hG5d) Lam ι O hO).2.1] using h4re_germEq_conj hGe
  obtain ⟨_, Wg, hWg, _, hmapg, _⟩ := hGe_rev
  have hq_Wop : q ∈ W_op (chartSwap i) := by
    simpa [hswap i, q, y', p'] using hWcov (chartSwap i) b'' a'' (conjAngular z'') ab1 ab2 z t ht hy_sky.1 (by simpa [hswap i] using hIn) (hR1.2.2.1 b'' a'' (conjAngular z'') (chartSwap i) hy_sky.1) (hR2.2.2.1 b'' a'' (conjAngular z'') (chartSwap i) hy_sky.1)
      (by simpa [hswap i] using hR1.2.2.2.1 ab1 ab2 z i hIn) (by simpa [hswap i] using hR2.2.2.2.1 ab1 ab2 z i hIn) hm1_fwd ((hmapg p_mid_bar p' (hWg.2 p_mid_bar ⟨b'', a'', conjAngular z'', rfl⟩)).mp hm1_fwd)
  have hcq1_Wop : (conjVec q1.1, conjVec q1.2) ∈ W_op i := by
    have ht1 : star (q1.2 0) ≠ 0 := star_ne_zero.mpr hq1_0
    have h1 := hWcov i ab2 ab1 (conjAngular z) a'' b'' z'' (star (q1.2 0)) ht1 hp_bar_same.1 hcy_sky.1 (hR1.2.2.1 _ _ _ i hp_bar_same.1) (hR2.2.2.1 _ _ _ i hp_bar_same.1) (hR1.2.2.2.1 _ _ _ (chartSwap i) hcy_sky.1) (hR2.2.2.2.1 _ _ _ (chartSwap i) hcy_sky.1) hm_sky ((hmapg p_bar (O.Q 0 a'' b'' z'') (hWg.2 p_bar ⟨ab2, ab1, conjAngular z, rfl⟩)).mp hm_sky)
    have hcp : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 a'' b'' z'') (chartSwap i)) (star (q1.2 0)) = (conjVec q1.1, conjVec q1.2) := by rw [show atlasCoord O.phiY (O.Q 0 a'' b'' z'') (chartSwap i) = conjVec y from hcy_sky.2, ← hcq1_c]; exact h4re_f1ContactToPhase_phaseToContact (by simpa [conjVec] using ht1)
    rwa [hcp] at h1
  have hcq1_Dg : (conjVec q1.1, conjVec q1.2) ∈ h4re_Dgood Obar O J_rev1 i (chartSwap i) :=
    ⟨((hWop i).2.2.1 hcq1_Wop).1, by have hp_eq : atlasCoord Obar.phiY p_bar i = conjVec y' := hp_bar_same.2; rw [hcq1_c, hcy_coord, ← hp_eq]; exact hR1.2.2.1 _ _ _ i hp_bar_same.1⟩
  exact ⟨i, hIn, ⟨⟨⟨hqDsq, hq_Wop⟩, ⟨hqs.1, by rw [h4re_f1PhaseToContact_contactToPhase _ ht]; exact hy_V1⟩⟩, ⟨hcq1_Wop, hcq1_Dg⟩⟩⟩

private lemma h4re_f1Z_ad_unique_c2a (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {Z1 Z2 : F1ZSym} (hUsub : U ⊆ f1ConicSector)
    (hZ1 : g5IsNormalizedUnitary U Z1) (hZ2 : g5IsNormalizedUnitary U Z2)
    (had : ∀ (Vs Vt : Set F1PhasePt), IsOpen Vs → f1IsConic Vs → Vs ⊆ U → IsOpen Vt → f1IsConic Vt → Vt ⊆ U → Vt ⊆ Vs →
      ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (g5Ad Z1 m A) (g5Ad Z2 m A)) : f1ZEqOn U Z1 Z2 := by
  have hUo := hZ1.1.2.1; have hUc := hZ1.1.2.2.1
  have hTube : ∀ q0 ∈ U, ∃ r0 : ℝ, 0 < r0 ∧ h2ConicTube (p9ToH2Pt (f1PhaseToContact q0)) r0 ⊆ U := fun q0 hq0 => by
    have hq0_0 : q0.2 0 ≠ 0 := hUsub hq0
    have hemb : f1ContactToPhase (f1PhaseToContact q0) 1 ∈ U := by
      have hsc := hUc _ hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_0); have h1 := h4re_f1ContactToPhase_smul (f1PhaseToContact q0) (q0.2 0) (q0.2 0)⁻¹
      rw [h4re_f1ContactToPhase_phaseToContact hq0_0, inv_mul_cancel₀ hq0_0] at h1; rwa [h1] at hsc
    obtain ⟨r0, hr0, hrs⟩ := Metric.isOpen_iff.mp (hUo.preimage (h4re_cont_f1ContactToPhase.comp (continuous_id.prodMk (continuous_const (y := (1 : ℂ)))))) (f1PhaseToContact q0) hemb
    exact ⟨r0, hr0, fun q hq => by
      have hsc := hUc _ (hrs (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_le_of_lt (h4re_p9ToH2_norm _ _) hq.2))) (q.2 0) hq.1
      dsimp only [Function.comp_apply, id_eq] at hsc; rwa [h4re_f1ContactToPhase_smul, mul_one, h4re_f1ContactToPhase_phaseToContact hq.1] at hsc⟩
  exact hC2a.2.2.2.2.1 U U id id Z1 Z2 hUo hUc hUsub hUo hUc hUsub
    (fun q0 hq0 => let ⟨r0, hr0, hsub⟩ := hTube q0 hq0
      ⟨r0, id, id, fun _ => 1, hr0, analyticOnNhd_id, analyticOnNhd_id, analyticOnNhd_const, one_ne_zero,
        fun y _ v => by simp [fderiv_id], Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl, hsub, hsub,
        fun q hq => by simp [f1ContactSymplect, h4re_f1ContactToPhase_phaseToContact hq.1]⟩)
    (fun Vs Vt _ _ _ hVto hVtc _ hM => ⟨fun _ _ h d q hq => h d q (hM hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun m A hA => ⟨h4re_an_mono hVto hVtc hM hA, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩)
    hZ1.1 hZ1.2.1 hZ1.2.2.1 hZ1.2.2.2 hZ2.1 hZ2.2.1 hZ2.2.2.1 had

private lemma h4re_ZOp_cocycle (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR1 : IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1) (hR2 : IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2)
    (hWop : h4re_WopSpec O chartSwap J_aff1 J_aff2 W_op) (hWsq : h4re_WsqSpec O chartSwap J_aff1 J_aff2 W_op W_sq) (hP : h4re_PConjSpec O chartSwap J_aff1 J_aff2 W_op JOp1 JOp2 P) (i : ι) :
    f1ZEqOn (W_sq i) (ZOp2 i) (f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp1 (chartSwap i) (f1ZConj (P i)))) (ZOp1 i)) := by
  let Obar := conjOpTuple O; let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1; have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hDg1 := h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR1.1.2.1 i (chartSwap i)
  have hswap := hR1.2.1; have hsq := hWsq i; have hsq_o := hsq.1; have hsq_c := hsq.2.1; have hM1 : Set.MapsTo (opCompPhaseMap Obar J_rev1 (chartSwap i) i) (W_sq i) (f1ConjPhaseSet (W_op i)) := fun _ h => (hsq.2.2.2.2 h).1
  have hM2 : Set.MapsTo (opCompPhaseMap Obar J_rev2 (chartSwap i) i) (W_sq i) (f1ConjPhaseSet (W_op i)) := fun q hq => by have hpeq := (hWop (chartSwap i)).2.2.2 q (hsq.2.2.2.1 hq); rw [hswap i] at hpeq; rw [← hpeq]; exact hM1 hq
  have hJ1c : f1IsLocalOpMap (f1ConjPhaseSet (W_op i)) (W_sq i) (JOp1 (chartSwap i)) (fun f q => f (opCompPhaseMap Obar J_rev1 (chartSwap i) i q)) := by
    simpa [hswap i] using ((h4re_R_op hR1) (chartSwap i)).1 (f1ConjPhaseSet (W_op i)) (W_sq i) (h4re_conjPhase_open (hWop i).1) (h4re_conjPhase_conic (hWop i).2.1) (fun q hq => ((hWop i).2.2.1 hq).1.1) hsq_o hsq_c (fun q hq => by simpa [hswap i] using (interior_subset (hsq.2.2.1 hq).1).1) (by simpa [hswap i] using hM1)
  have hPc_u := h4re_unit_mono hsq_o hsq_c hsq.2.2.2.1 (hP (chartSwap i)).1; have hJP_u := h4re_unit_map hF1 hJ1c hM1 (hTrans.1.1 (W_op i) (P i) (hP i).1)
  have hZ1_u := h4re_unit_mono hsq_o hsq_c (fun _ h => (hsq.2.2.1 h).1) ⟨((h4re_R_op hR1) i).2.1, ((h4re_R_op hR1) i).2.2.1, ((h4re_R_op hR1) i).2.2.2.1, ((h4re_R_op hR1) i).2.2.2.2.1⟩
  have hZ2_u := h4re_unit_mono hsq_o hsq_c (fun _ h => (hsq.2.2.1 h).2) ⟨((h4re_R_op hR2) i).2.1, ((h4re_R_op hR2) i).2.2.1, ((h4re_R_op hR2) i).2.2.2.1, ((h4re_R_op hR2) i).2.2.2.2.1⟩
  refine h4re_f1Z_ad_unique_c2a hC2a (fun q hq => ((h4re_O_p0 hO) i).1 (interior_subset (hsq.2.2.1 hq).1).1.1) hZ2_u (h4re_unit_prod hF1 (h4re_unit_prod hF1 hPc_u hJP_u) hZ1_u) fun Vs Vt hVso hVsc hVss hVto hVtc hVts hVtVs m A hA => ?_
  have hVsU : Vs ⊆ O.UOp i := fun q hq => (interior_subset (hsq.2.2.1 (hVss hq)).1).1.1
  let W_mid : Set F1PhasePt := (W_op i ∩ h4re_Dgood Obar O J_rev1 i (chartSwap i)) ∩ (opCompPhaseMap Obar J_rev1 i (chartSwap i)) ⁻¹' (f1ConjPhaseSet Vs)
  have hWmo : IsOpen W_mid := ((hDg1.2.2.1.mono fun _ h => h.2).isOpen_inter_preimage ((hWop i).1.inter hDg1.1) (h4re_conjPhase_open hVso))
  have hWmc : f1IsConic W_mid := fun q hq c hc => ⟨⟨(hWop i).2.1 q hq.1.1 c hc, hDg1.2.1 q hq.1.2 c hc⟩, by rw [Set.mem_preimage, h4re_opCompPhaseMap_smul _ _ _ _ q hc]; exact h4re_conjPhase_conic hVsc _ hq.2 c hc⟩
  have hM1_mid : Set.MapsTo (opCompPhaseMap Obar J_rev1 i (chartSwap i)) W_mid (f1ConjPhaseSet Vs) := fun _ h => h.2
  have hM2_mid : Set.MapsTo (opCompPhaseMap Obar J_rev2 i (chartSwap i)) W_mid (f1ConjPhaseSet Vs) := fun q hq => by rw [← (hWop i).2.2.2 q hq.1.1]; exact hq.2
  have hVt_M1 : Set.MapsTo (opCompPhaseMap Obar J_rev1 (chartSwap i) i) Vt (f1ConjPhaseSet W_mid) := fun q hq =>
    ⟨hsq.2.2.2.2 (hVts hq), by change opCompPhaseMap Obar J_rev1 i (chartSwap i) (conjVec _ , conjVec _) ∈ f1ConjPhaseSet Vs; rw [(interior_subset (hsq.2.2.1 (hVts hq)).1).2.2]; simpa [f1ConjPhaseSet, h4re_conjVec_invol] using hVtVs hq⟩
  have hVt_M2 : Set.MapsTo (opCompPhaseMap Obar J_rev2 (chartSwap i) i) Vt (f1ConjPhaseSet W_mid) := fun q hq => by have hpeq := (hWop (chartSwap i)).2.2.2 q (hsq.2.2.2.1 (hVts hq)); rw [hswap i] at hpeq; rw [← hpeq]; exact hVt_M1 hq
  have hAbar := hC2a.2.1.1 m Vs A hA
  have hJ1A := (((h4re_R_op hR1) i).1 (f1ConjPhaseSet Vs) W_mid (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc) (fun _ h => hVsU h) hWmo hWmc (fun _ h => ((hWop i).2.2.1 h.1.1).1) hM1_mid).2.2.2.2.1 m _ hAbar |>.1
  have hJ2A := (((h4re_R_op hR2) i).1 (f1ConjPhaseSet Vs) W_mid (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc) (fun _ h => hVsU h) hWmo hWmc (fun _ h => ((hWop i).2.2.1 h.1.1).2) hM2_mid).2.2.2.2.1 m _ hAbar |>.1
  have hs1 := (hP i).2 (f1ConjPhaseSet Vs) W_mid (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc) (fun _ h => hVsU h) hWmo hWmc (fun _ h => h.1.1) hM1_mid hM2_mid m _ hAbar
  have hP_mid := h4re_an_mono hWmo hWmc (fun _ h => h.1.1) (hP i).1.1
  have hs2 := h4re_eqOn_trans (h4re_f1ZConj_eqOn hs1) (hTrans.1.2.1 W_mid m (P i) _ hP_mid hJ1A)
  have hs3 := (hP (chartSwap i)).2 (f1ConjPhaseSet W_mid) Vt (h4re_conjPhase_open hWmo) (h4re_conjPhase_conic hWmc) (fun q hq => ((hWop i).2.2.1 hq.1.1).1.1) hVto hVtc (hVts.trans hsq.2.2.2.1) (by simpa [hswap i] using hVt_M1) (by simpa [hswap i] using hVt_M2) m _ (hC2a.2.1.1 m W_mid _ hJ2A)
  have hR1sq := ((h4re_R_op hR1) i).2.2.2.2.2.1 Vs Vt hVso hVsc hVsU hVto hVtc (fun _ h => (hsq.2.2.1 (hVts h)).1) hVtVs m A hA
  have hR2sq := ((h4re_R_op hR2) i).2.2.2.2.2.1 Vs Vt hVso hVsc hVsU hVto hVtc (fun _ h => (hsq.2.2.1 (hVts h)).2) hVtVs m A hA
  have hJ1c_Vt : f1IsLocalOpMap (f1ConjPhaseSet W_mid) Vt (JOp1 (chartSwap i)) (fun f q => f (opCompPhaseMap Obar J_rev1 (chartSwap i) i q)) := by
    simpa [hswap i] using ((h4re_R_op hR1) (chartSwap i)).1 (f1ConjPhaseSet W_mid) Vt (h4re_conjPhase_open hWmo) (h4re_conjPhase_conic hWmc) (fun q hq => ((hWop i).2.2.1 hq.1.1).1.1) hVto hVtc (fun q hq => by simpa [hswap i] using (interior_subset (hsq.2.2.1 (hVts hq)).1).1) (by simpa [hswap i] using hVt_M1)
  have hs4 := h4re_eqOn_trans (hJ1c_Vt.1 _ _ hs2) (h4re_eqOn_trans (h4re_g5Ad_map hF1 hJ1c_Vt (hC2a.2.1.1 0 W_mid _ hP_mid) (hC2a.2.1.1 m W_mid _ hJ1A)) (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) hR1sq) (h4re_eqOn_refl _)))
  have hA_Vt := h4re_an_mono hVto hVtc hVtVs hA; have hZ1_Vt := h4re_an_mono hVto hVtc hVts hZ1_u.1; have hPc_Vt := h4re_an_mono hVto hVtc hVts hPc_u.1; have hJP_Vt := h4re_an_mono hVto hVtc hVts hJP_u.1
  have hAdZ1 : f1ZIsAnalytic m Vt (g5Ad (ZOp1 i) m A) := by simpa [g5Ad] using h4re_prod_an hF1 (by simpa using h4re_prod_an hF1 hZ1_Vt hA_Vt) (h4re_adj_an hF1 hZ1_Vt)
  exact h4re_eqOn_trans (h4re_eqOn_symm hR2sq) (h4re_eqOn_trans hs3 (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) hs4) (h4re_eqOn_refl _)) (h4re_eqOn_trans (h4re_g5Ad_comp hF1 hPc_Vt hJP_Vt hAdZ1) (h4re_g5Ad_comp hF1 (h4re_prod_an hF1 hPc_Vt hJP_Vt) hZ1_Vt hA_Vt))))

private lemma h4re_P_unique (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) (hO : IsIndependentOperatorObjectV2 Lam O)
    (hR1 : IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1) (hIso1 : RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P) (hIso2 : RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P') :
    let Obar := conjOpTuple O; let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2
    ∃ W_eq : ι → Set F1PhasePt, (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧ W_eq i ⊆ opCompDtgt Obar O J_rev1 i (chartSwap i) ∩ opCompDtgt Obar O J_rev2 i (chartSwap i) ∧ f1ZEqOn (W_eq i) (P' i) (P i)) ∧ h4re_WcovSpec O chartSwap J_aff1 J_aff2 W_eq := by
  intro Obar J_rev1 J_rev2; obtain ⟨_, W1, _, hW1p, hW1c, _, _, hP1, _⟩ := hIso1; obtain ⟨_, W2, _, hW2p, hW2c, _, _, hP2, _⟩ := hIso2
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1; have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hDg := fun i => h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR1.1.2.1 i (chartSwap i)
  let W_eq : ι → Set F1PhasePt := fun i => W1 i ∩ W2 i ∩ h4re_Dgood Obar O J_rev1 i (chartSwap i)
  refine ⟨W_eq, fun i => ?_, fun i ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2 => ?_⟩
  · have hWo := ((hW1p i).1.inter (hW2p i).1).inter (hDg i).1; have hWc : f1IsConic (W_eq i) := fun q hq c hc => ⟨⟨(hW1p i).2.1 q hq.1.1 c hc, (hW2p i).2.1 q hq.1.2 c hc⟩, (hDg i).2.1 q hq.2 c hc⟩
    have hsub1 : W_eq i ⊆ W1 i := fun _ h => h.1.1; have hsub2 : W_eq i ⊆ W2 i := fun _ h => h.1.2
    refine ⟨hWo, hWc, hsub1.trans (hW1p i).2.2.1, hC2a.2.2.2.2.1 (Obar.UOp i) (W_eq i) (opCompPhaseMap Obar J_rev1 i (chartSwap i)) (JOp1 i) (P' i) (P i)
      (h4re_conjPhase_open (hO.1.1 i).1) (h4re_conjPhase_conic (hO.1.1 i).2) (fun q hq h0 => ((h4re_O_p0 hO) i).1 hq (by simpa [conjVec] using h0)) hWo hWc (fun q hq => ((h4re_O_p0 hO) (chartSwap i)).1 ((hW1p i).2.2.1 (hsub1 hq)).1.1)
      (fun q0 hq0 => let ⟨r1, hr1⟩ := (hDg i).2.2.2.2 (W_eq i) hWo hWc (fun _ h => h.2) q0 hq0; ⟨r1, _, _, _, hr1⟩)
      (fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM => ((h4re_R_op hR1) i).1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => ((hW1p i).2.2.1 (hsub1 h)).1) hM)
      (h4re_an_mono hWo hWc hsub2 (hP2 i).1) ⟨fun d hd q hq => (hP2 i).2.1.1 d hd q (hsub2 hq), fun q hq => (hP2 i).2.1.2 q (hsub2 hq)⟩ (h4re_eqOn_mono hsub2 (hP2 i).2.2.1) (h4re_eqOn_mono hsub2 (hP2 i).2.2.2.1)
      (h4re_an_mono hWo hWc hsub1 (hP1 i).1) ⟨fun d hd q hq => (hP1 i).2.1.1 d hd q (hsub1 hq), fun q hq => (hP1 i).2.1.2 q (hsub1 hq)⟩ (h4re_eqOn_mono hsub1 (hP1 i).2.2.1)
      (fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM m A hA => by
        have hM2 : Set.MapsTo (opCompPhaseMap Obar J_rev2 i (chartSwap i)) Vt Vs := fun q hq => by rw [← (hW1p i).2.2.2 q (hsub1 (hVts hq))]; exact hM hq
        exact h4re_eqOn_trans (h4re_eqOn_symm ((hP2 i).2.2.2.2.1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans hsub2) hM hM2 m A hA)) ((hP1 i).2.2.2.2.1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans hsub1) hM hM2 m A hA))⟩
  · have h1 := hW1c i ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2; have hc := h4re_atlasMapsTo_coord hAt2 hAt1 (h4re_R_fInv hR1) hIn2 hy1' hIn1 ((h4re_R_toInv hR1) _ _ hm1)
    exact ⟨⟨h1, hW2c i ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2⟩, ((hW1p i).2.2.1 h1).1, by rw [h4re_f1PhaseToContact_contactToPhase _ ht', hc.2]; exact hy1⟩

/-! ### 3. Part (1): Equivalence Relation (`refl`/`symm`/`trans`) and Gauge-Change Invariance -/

private lemma h4re_Wov_props (hO : IsIndependentOperatorObjectV2 Lam O) (a b : ι) {D W1 W2 : Set F1PhasePt} (hDo : IsOpen D) (hDc : f1IsConic D) (hDsub : D ⊆ O.OOp a b) (hW1o : IsOpen W1) (hW1c : f1IsConic W1) (hW2o : IsOpen W2) (hW2c : f1IsConic W2) :
    let Wov := {q ∈ D | q ∈ W1 ∧ f1ContactSymplect (O.phiY a b) (O.cY a b) q ∈ W2}; IsOpen Wov ∧ f1IsConic Wov := by
  have hcont := (h4re_symp_cont (h4re_calObj hO) (fun u v => ⟨((h4re_O_OOp hO) u v).2.2.trans ((h4re_O_p0 hO) u).1, ((h4re_O_symp hO) u v).1⟩) a b).mono hDsub
  have heq : {q ∈ D | q ∈ W1 ∧ f1ContactSymplect (O.phiY a b) (O.cY a b) q ∈ W2} = (D ∩ W1) ∩ (f1ContactSymplect (O.phiY a b) (O.cY a b)) ⁻¹' W2 := by ext q; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
  exact ⟨by rw [heq]; exact (hcont.mono fun _ h => h.1).isOpen_inter_preimage (hDo.inter hW1o) hW2o, fun q hq c hc => ⟨hDc q hq.1 c hc, hW1c q hq.2.1 c hc, by rw [h4re_f1ContactSymplect_smul _ _ q hc]; exact hW2c _ hq.2.2 c hc⟩⟩

private lemma h4re_modLift_of_pair {J_rev : CalibratedAffineHom ι ι} {i j : ι} {U : Set F1PhasePt} {W_src W_tgt : Set ((ℂ × ℂ) × ℂ)} (h0 : J_rev.base 0 = 0) (hUo : IsOpen U) (hUc : f1IsConic U) (hUsub : U ⊆ opCompDtgt (conjOpTuple O) O J_rev i j)
    (hPair : OpCompModPair (conjOpTuple O) O J_rev i j W_src W_tgt) (hLift : ∀ pt' ∈ W_tgt, f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch j).1 (O.modPatch j).2 pt'.1) j) pt'.2 ∈ U) : OpModDomLiftsInto O 0 j U W_tgt :=
  ⟨hUo, hUc, fun _ h => (hUsub h).1, hPair.2.2.2.1, hPair.2.2.2.2.1, fun _ hpt => h0 ▸ (hPair.2.2.2.2.2.1 hpt).1.1, fun pt hpt => ⟨h0 ▸ (hPair.2.2.2.2.2.1 hpt).1.2.1, hLift pt hpt⟩⟩

private lemma h4re_self_W_op (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    let W_op := fun i => h4re_Dgood (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i); h4re_WopSpec O chartSwap J_aff J_aff W_op ∧ h4re_WcovSpec O chartSwap J_aff J_aff W_op := by
  intro W_op; let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1; have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hDg := fun i => h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR.1.2.1 i (chartSwap i)
  refine ⟨fun i => ⟨(hDg i).1, (hDg i).2.1, fun _ h => ⟨h.1, h.1⟩, fun _ _ => rfl⟩, fun i ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 _ hy1' _ hm1 _ => ?_⟩
  have hsky := hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.1.choose_spec.1); have hqU2 := (hsky ab1' ab2' z' t' ht').1 (chartSwap i) hIn2
  have hInv := h4re_atlasMapsTo_coord hAt2 hAt1 (h4re_R_fInv hR) hIn2 hy1' hIn1 ((h4re_R_toInv hR) _ _ hm1)
  have hFwd := h4re_atlasMapsTo_coord hAt1 hAt2 (h4re_R_f hR) hIn1 hy1 hIn2 hm1; have hu_ne := ((h4re_R_unit hR) i _ (chartSwap i) hy1 hFwd.1).1
  have hphase : opCompPhaseMap Obar J_rev i (chartSwap i) (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i)) t') ∈ Obar.UOp i := by
    dsimp only [opCompPhaseMap]; rw [h4re_f1PhaseToContact_contactToPhase _ ht', hInv.2]
    have hInO : AtlasInChart O.OY (O.Q 0 ab2 ab1 (conjAngular z)) i := by simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4re_sigma_zero, h4re_conjVec_invol] using hIn1
    have hcy : conjVec (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) = atlasCoord O.phiY (O.Q 0 ab2 ab1 (conjAngular z)) i := by simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4re_sigma_zero, h4re_conjVec_invol]
    have hmem := (hsky ab2 ab1 (conjAngular z) (star (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) * t')) (star_ne_zero.mpr (mul_ne_zero hu_ne ht'))).1 i hInO
    have hcp : (conjVec (f1ContactToPhase (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) * t')).1, conjVec (f1ContactToPhase (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) * t')).2) =
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab2 ab1 (conjAngular z)) i) (star (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i) * t')) := by rw [← hcy]; ext a <;> fin_cases a <;> simp [f1ContactToPhase, conjVec]
    have ht0 : (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i)) t').2 0 = t' := rfl; rw [ht0]; change (conjVec (f1ContactToPhase _ _).1, conjVec (f1ContactToPhase _ _).2) ∈ O.UOp i; rw [hcp]; exact hmem
  exact ⟨⟨hqU2, by rw [h4re_f1PhaseToContact_contactToPhase _ ht']; exact hy1', by rw [h4re_f1PhaseToContact_contactToPhase _ ht']; exact hInv.1, hphase⟩, by rw [h4re_f1PhaseToContact_contactToPhase _ ht', hInv.2]; exact hy1⟩

private lemma h4re_part1_refl (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C) :
    RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp TOp TOp ZOp ZOp jMod jMod (fun _ => f1ZOne) := by
  have hGe : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff J_aff :=
    h4re_germEq_of_diag ((h4re_G5d_conjObj hG5d) Lam ι O hO).1 (h4re_good_of_comp hR.1.1) EventuallyEq.rfl hR.1.1.2.2.2.1 (fun _ h => ⟨h, h⟩) (fun _ => Subset.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  have ⟨hWop, hWcov⟩ := h4re_self_W_op hC2a hG5d hO hR; obtain ⟨W_sq, hWsq, hWsq_cov⟩ := h4re_rebuild_W_sq hC2a hG5d hO hR hR hGe hWop hWcov
  have hP : h4re_PConjSpec O chartSwap J_aff J_aff (fun i => h4re_Dgood (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) JOp JOp (fun _ => f1ZOne) :=
    fun i => ⟨h4re_one_unit hF1 (hWop i).1 (hWop i).2.1, fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM _ m A hA => h4re_eqOn_symm (h4re_g5Ad_one hF1 ((((h4re_R_op hR) i).1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => ((hWop i).2.2.1 h).1) hM).2.2.2.2.1 m A hA).1)⟩
  refine ⟨hGe, _, W_sq, hWop, hWcov, fun i => ⟨(hWsq i).1, (hWsq i).2.1, (hWsq i).2.2.1, (hWsq i).2.2.2.1⟩, hWsq_cov, fun i =>
    ⟨(hP i).1.1, (hP i).1.2.1, (hP i).1.2.2.1, (hP i).1.2.2.2, (hP i).2, fun W_src W_tgt hP1 _ hsub d v hv =>
      h4re_modEq_symm ((h4re_modAt0 hO).2.2.2.2.2.2.1 (chartSwap i) _ W_tgt d (jMod i v) (h4re_modLift_of_pair (h4re_R_J0 hR) (hWop i).1 (hWop i).2.1 (fun _ h => ((hWop i).2.2.1 h).1) hP1 fun _ hpt => (hsub hpt).2) ((((h4re_R_mod hR) i).1 W_src W_tgt hP1).2.2.2 d v hv)),
      h4re_ZOp_cocycle hTrans hF1 hC2a hG5d hO hR hR hWop hWsq hP i⟩, fun i j => ?_⟩
  have hTd := (h4re_R_ov hR) i j; have hWov := h4re_Wov_props hO (chartSwap i) (chartSwap j) (hTd.1.2.1.inter hTd.1.2.1) (fun q hq c hc => ⟨hTd.1.2.2.1 q hq.1 c hc, hTd.1.2.2.1 q hq.2 c hc⟩) (fun _ h => h.1.1) (hWop i).1 (hWop i).2.1 (hWop j).1 (hWop j).2.1
  have hTan := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.1.1) hTd.1; have hphi1 := (hO.2.1 (chartSwap i) (chartSwap j) _ _ (hWop j).1 (hWop j).2.1 (fun _ h => ((hWop j).2.2.1 h).1.1) hWov.1 hWov.2 (fun _ h => h.1.1.1) (fun _ h => h.2.2)).2.1
  exact h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) hphi1) (h4re_eqOn_trans (h4re_prod_one_right hF1 hTan) (h4re_eqOn_symm (h4re_prod_one_left hF1 hTan)))

private lemma h4re_part1_symm (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR1 : IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1) (hR2 : IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2)
    (hIso : RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P) :
    RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff1 JOp2 JOp1 TOp2 TOp1 ZOp2 ZOp1 jMod2 jMod1 (fun i => f1ZAdjoint 0 (P i)) := by
  obtain ⟨hGe, W_op, _, hWop, hWcov, _, _, hP, hTov⟩ := hIso; have hGe' := h4re_germEq_symm (h4re_calObj hO) hGe
  have hWop' : h4re_WopSpec O chartSwap J_aff2 J_aff1 W_op := fun i => ⟨(hWop i).1, (hWop i).2.1, fun _ h => ((hWop i).2.2.1 h).symm, fun q hq => ((hWop i).2.2.2 q hq).symm⟩
  have hWcov' : h4re_WcovSpec O chartSwap J_aff2 J_aff1 W_op := fun i a1 a2 z a1' a2' z' t' ht' h1 h2 y2 y1 y2' y1' m2 m1 => hWcov i a1 a2 z a1' a2' z' t' ht' h1 h2 y1 y2 y1' y2' m1 m2
  obtain ⟨W_sq, hWsq, hWsq_cov⟩ := h4re_rebuild_W_sq hC2a hG5d hO hR2 hR1 hGe' hWop' hWcov'; have hPu := fun i => (⟨(hP i).1, (hP i).2.1, (hP i).2.2.1, (hP i).2.2.2.1⟩ : g5IsNormalizedUnitary (W_op i) (P i))
  have hP' : h4re_PConjSpec O chartSwap J_aff2 J_aff1 W_op JOp2 JOp1 (fun i => f1ZAdjoint 0 (P i)) := fun i => ⟨h4re_unit_adj hF1 (hPu i), fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM2 hM1 m A hA => by
    have hP_Vt := h4re_unit_mono hVto hVtc hVts (hPu i); have hPa_Vt := h4re_unit_adj hF1 hP_Vt; have hJ1A := ((((h4re_R_op hR1) i).1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => ((hWop i).2.2.1 h).1) hM1).2.2.2.2.1 m A hA).1
    exact h4re_eqOn_symm (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) ((hP i).2.2.2.2.1 Vs Vt hVso hVsc hVss hVto hVtc hVts hM1 hM2 m A hA)) (h4re_eqOn_refl _))
      (h4re_eqOn_trans (h4re_g5Ad_comp hF1 hPa_Vt.1 hP_Vt.1 hJ1A) (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto hP_Vt.2.2.1 (h4re_eqOn_refl _)) (h4re_adj_congr hVto hVtc hP_Vt.2.2.1)) (h4re_g5Ad_one hF1 hJ1A))))⟩
  refine ⟨hGe', W_op, W_sq, hWop', hWcov', fun i => ⟨(hWsq i).1, (hWsq i).2.1, (hWsq i).2.2.1, (hWsq i).2.2.2.1⟩, hWsq_cov, fun i =>
    ⟨(hP' i).1.1, (hP' i).1.2.1, (hP' i).1.2.2.1, (hP' i).1.2.2.2, (hP' i).2, fun W_src W_tgt hP2 hP1 hsub d v hv => by
      have hL := h4re_modLift_of_pair (h4re_R_J0 hR1) (hWop i).1 (hWop i).2.1 (fun _ h => ((hWop i).2.2.1 h).1) hP1 fun _ hpt => (hsub hpt).2
      have hj1 := (((h4re_R_mod hR1) i).1 W_src W_tgt hP1).2.2.2 d v hv; have hj2 := (((h4re_R_mod hR2) i).1 W_src W_tgt hP2).2.2.2 d v hv
      have h12 := (hP i).2.2.2.2.2.1 W_src W_tgt hP1 hP2 (fun pt hpt => ⟨(hsub hpt).1.symm, (hsub hpt).2⟩) d v hv
      have hM := h4re_modAt0 hO; have hPjv : opModIsAnalytic d W_tgt (O.modAct 0 (chartSwap i) (P i) (jMod1 i v)) := by simpa using (h4re_M_cong hM) (chartSwap i) _ W_tgt 0 d (P i) (jMod1 i v) hL (hPu i).1 hj1
      exact h4re_modEq_symm (h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_tgt 0 d _ _ _ _ hL (hP' i).1.1 (hP' i).1.1 hj2 hPjv (h4re_eqOn_refl _) h12) (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) _ W_tgt 0 0 d _ _ _ hL (hP' i).1.1 (hPu i).1 hj1))
        (h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_tgt 0 d _ _ _ _ hL (h4re_prod_an hF1 (hP' i).1.1 (hPu i).1) (h4re_one_an (hWop i).1 (hWop i).2.1) hj1 hj1 (hPu i).2.2.1 (h4re_modEq_refl _)) ((h4re_M_one hM) (chartSwap i) _ W_tgt d _ hL hj1)))),
      h4re_ZOp_cocycle hTrans hF1 hC2a hG5d hO hR2 hR1 hWop' hWsq hP' i⟩, fun i j => ?_⟩
  have hT1 := (h4re_R_ov hR1) i j; have hT2 := (h4re_R_ov hR2) i j
  have hWov := h4re_Wov_props hO (chartSwap i) (chartSwap j) (hT2.1.2.1.inter hT1.1.2.1) (fun q hq c hc => ⟨hT2.1.2.2.1 q hq.1 c hc, hT1.1.2.2.1 q hq.2 c hc⟩) (fun _ h => h.1.1) (hWop i).1 (hWop i).2.1 (hWop j).1 (hWop j).2.1
  have hPi_u := h4re_unit_mono hWov.1 hWov.2 (fun _ h => h.2.1) (hPu i); have hPia_u := h4re_unit_adj hF1 hPi_u; have hT1a := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.1.2) hT1.1; have hT2a := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.1.1) hT2.1
  have hphi := hO.2.1 (chartSwap i) (chartSwap j) (W_op j) _ (hWop j).1 (hWop j).2.1 (fun _ h => ((hWop j).2.2.1 h).1.1) hWov.1 hWov.2 (fun _ h => h.1.1.1) (fun _ h => h.2.2)
  have hphP := h4re_unit_map hF1 hphi (fun _ h => h.2.2) (hPu j); have hphPa := h4re_unit_map hF1 hphi (fun _ h => h.2.2) (hP' j).1
  have hph_r : f1ZEqOn _ (f1ZProd 0 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)) (O.phiOp (chartSwap i) (chartSwap j) (f1ZAdjoint 0 (P j)))) f1ZOne := h4re_eqOn_trans (h4re_eqOn_symm (hphi.2.2.2.2.2.1 0 0 _ _ (hPu j).1 (hP' j).1.1)) (h4re_eqOn_trans (hphi.1 _ _ (hPu j).2.2.2) hphi.2.1)
  let W_ov := {q | q ∈ opCompDov (conjOpTuple O) O (conjCalibratedAffineHom J_aff2) i j (chartSwap i) (chartSwap j) ∩ opCompDov (conjOpTuple O) O (conjCalibratedAffineHom J_aff1) i j (chartSwap i) (chartSwap j) ∧ q ∈ W_op i ∧ f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q ∈ W_op j}
  have hTov' : f1ZEqOn W_ov (f1ZProd 0 0 (TOp2 i j) (O.phiOp (chartSwap i) (chartSwap j) (P j))) (f1ZProd 0 0 (P i) (TOp1 i j)) := fun d q hq => hTov i j d q ⟨hq.1.symm, hq.2⟩
  exact h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_one_left hF1 hT1a)) (h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_symm hPi_u.2.2.1) (h4re_eqOn_refl _)) (h4re_prod_assoc hF1 hPia_u.1 hPi_u.1 hT1a))) (h4re_eqOn_refl _))
    (h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) (h4re_eqOn_symm hTov')) (h4re_eqOn_refl _)) (h4re_eqOn_trans (h4re_prod_assoc hF1 hPia_u.1 (h4re_prod_an hF1 hT2a hphP.1) hphPa.1)
      (h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) (h4re_eqOn_trans (h4re_prod_assoc hF1 hT2a hphP.1 hphPa.1) (h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) hph_r) (h4re_prod_one_right hF1 hT2a)))) (h4re_eqOn_refl _))))

private lemma h4re_part1_trans (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR1 : IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1) (hR2 : IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2) (hR3 : IsRootedOpRealStructureV1 O J_aff3 chartSwap JOp3 TOp3 ZOp3 jMod3 Cbar C3)
    (hIso12 : RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P12) (hIso23 : RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff3 JOp2 JOp3 TOp2 TOp3 ZOp2 ZOp3 jMod2 jMod3 P23) :
    RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff3 JOp1 JOp3 TOp1 TOp3 ZOp1 ZOp3 jMod1 jMod3 (fun i => f1ZProd 0 0 (P23 i) (P12 i)) := by
  let Obar := conjOpTuple O; let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2; let J_rev3 := conjCalibratedAffineHom J_aff3
  obtain ⟨hGe12, W1, _, hW1p, hW1c, _, _, hP12, hT12⟩ := hIso12; obtain ⟨hGe23, W2, _, hW2p, hW2c, _, _, hP23, hT23⟩ := hIso23
  have hGe13 := h4re_germEq_trans (h4re_calObj hO) ((h4re_G5d_conjObj hG5d) Lam ι O hO).1 (h4re_good_of_comp hR2.1.1) hGe12 hGe23
  have hGe12_rev : CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple (opToCalibratedAffine O)) (opToCalibratedAffine O) J_rev1 J_rev2 := by simpa only [((h4re_G5d_conjObj hG5d) Lam ι O hO).2.1] using h4re_germEq_conj hGe12
  obtain ⟨_, Wg12, hWg12, _, hmap12, _⟩ := hGe12_rev
  have hWop : h4re_WopSpec O chartSwap J_aff1 J_aff3 (fun i => W1 i ∩ W2 i) := fun i => ⟨(hW1p i).1.inter (hW2p i).1, fun q hq c hc => ⟨(hW1p i).2.1 q hq.1 c hc, (hW2p i).2.1 q hq.2 c hc⟩, fun _ h => ⟨((hW1p i).2.2.1 h.1).1, ((hW2p i).2.2.1 h.2).2⟩, fun q hq => ((hW1p i).2.2.2 q hq.1).trans ((hW2p i).2.2.2 q hq.2)⟩
  have hWcov : h4re_WcovSpec O chartSwap J_aff1 J_aff3 (fun i => W1 i ∩ W2 i) := fun i a1 a2 z a1' a2' z' t' ht' h1 h2 y1 y3 y1' y3' m1 m3 =>
    let y2 := hR2.2.2.1 a1 a2 z i h1; let y2' := hR2.2.2.2.1 a1' a2' z' (chartSwap i) h2; let m2 := (hmap12 _ _ (hWg12.2 _ ⟨a1, a2, z, rfl⟩)).mp m1; ⟨hW1c i a1 a2 z a1' a2' z' t' ht' h1 h2 y1 y2 y1' y2' m1 m2, hW2c i a1 a2 z a1' a2' z' t' ht' h1 h2 y2 y3 y2' y3' m2 m3⟩
  obtain ⟨W_sq, hWsq, hWsq_cov⟩ := h4re_rebuild_W_sq hC2a hG5d hO hR1 hR3 hGe13 hWop hWcov
  have hP12u := fun i => h4re_unit_mono (hWop i).1 (hWop i).2.1 (fun _ h => h.1) ⟨(hP12 i).1, (hP12 i).2.1, (hP12 i).2.2.1, (hP12 i).2.2.2.1⟩
  have hP23u := fun i => h4re_unit_mono (hWop i).1 (hWop i).2.1 (fun _ h => h.2) ⟨(hP23 i).1, (hP23 i).2.1, (hP23 i).2.2.1, (hP23 i).2.2.2.1⟩
  have hP13 : h4re_PConjSpec O chartSwap J_aff1 J_aff3 (fun i => W1 i ∩ W2 i) JOp1 JOp3 (fun i => f1ZProd 0 0 (P23 i) (P12 i)) := fun i => ⟨h4re_unit_prod hF1 (hP23u i) (hP12u i), fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM1 hM3 m A hA => by
    have hM2 : Set.MapsTo (opCompPhaseMap Obar J_rev2 i (chartSwap i)) Vt Vs := fun q hq => by rw [← (hW1p i).2.2.2 q (hVts hq).1]; exact hM1 hq
    have hJ1A := ((((h4re_R_op hR1) i).1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => ((hW1p i).2.2.1 h.1).1) hM1).2.2.2.2.1 m A hA).1
    exact h4re_eqOn_trans ((hP23 i).2.2.2.2.1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => h.2) hM2 hM3 m A hA) (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) ((hP12 i).2.2.2.2.1 Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => h.1) hM1 hM2 m A hA)) (h4re_eqOn_refl _)) (h4re_g5Ad_comp hF1 (h4re_an_mono hVto hVtc hVts (hP23u i).1) (h4re_an_mono hVto hVtc hVts (hP12u i).1) hJ1A))⟩
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1; have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hDsrc12 : ∀ i pt, pt ∈ opCompModDsrcV2 Obar O J_rev1 i (chartSwap i) → pt ∈ opCompModDsrcV2 Obar O J_rev2 i (chartSwap i) := by
    rintro i ⟨q, t⟩ ⟨⟨hdom, hIn1, hy1, _, _⟩, q', ⟨hdom', hIn2, _⟩, hm1⟩; have h01 := (h4re_R_J0 hR1); have h02 := (h4re_R_J0 hR2); rw [h01] at hdom' hIn2 hm1
    have ht0 : t ≠ 0 := ((h4re_modAt0 hO).2.1 (chartSwap i) q' t).mp hdom' |>.1; have hy2 := hR2.2.2.1 _ _ q i hIn1; have hy2' := hR2.2.2.2.1 _ _ q' (chartSwap i) hIn2; have hy1' := hR1.2.2.2.1 _ _ q' (chartSwap i) hIn2
    have hm2 := (hmap12 _ _ (hWg12.2 _ ⟨_, _, q, rfl⟩)).mp hm1; have hcf2 := h4re_atlasMapsTo_coord hAt1 hAt2 (h4re_R_f hR2) hIn1 hy2 hIn2 hm2; have hu_ne := ((h4re_R_unit hR2) i _ (chartSwap i) hy2 hcf2.1).1
    let yq := atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q) i
    have hdt2 : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q') (chartSwap i)) t ∈ opCompDtgt Obar O J_rev2 i (chartSwap i) := ((hW1p i).2.2.1 (hW1c i _ _ q _ _ q' t ht0 hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2)).2
    have hdt2s : f1ContactToPhase (atlasCoord O.phiY (J_rev2.f (i, yq)) (chartSwap i)) ((J_rev2.unit i (chartSwap i) yq)⁻¹ * t) ∈ opCompDtgt Obar O J_rev2 i (chartSwap i) := by rw [hcf2.2]; exact ((hW1p i).2.2.1 (hW1c i _ _ q _ _ q' _ (mul_ne_zero (inv_ne_zero hu_ne) ht0) hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2)).2
    exact ⟨⟨hdom, hIn1, hy2, hcf2.1, hdt2s⟩, q', ⟨by rw [h02]; exact hdom', by rw [h02]; exact hIn2, by rw [h02]; exact hdt2⟩, by rw [h02]; exact hm2⟩
  refine ⟨hGe13, fun i => W1 i ∩ W2 i, W_sq, hWop, hWcov, fun i => ⟨(hWsq i).1, (hWsq i).2.1, (hWsq i).2.2.1, (hWsq i).2.2.2.1⟩, hWsq_cov, fun i =>
    ⟨(hP13 i).1.1, (hP13 i).1.2.1, (hP13 i).1.2.2.1, (hP13 i).1.2.2.2, (hP13 i).2, fun W_src W_tgt hP1 hP3 hsub d v hv => by
      have h01 := (h4re_R_J0 hR1); have h02 := (h4re_R_J0 hR2)
      have hWt2 : W_tgt ⊆ opCompModDtgtV2 Obar O J_rev2 i (chartSwap i) := fun pt hpt => by
        obtain ⟨⟨hdom, hIn2, _⟩, _, _, _⟩ := hP1.2.2.2.2.2.1 hpt; obtain ⟨q, hqW, hm1⟩ := hP1.2.2.2.2.2.2 pt hpt; rw [h01] at hdom hIn2 hm1
        exact ⟨⟨by rw [h02]; exact hdom, by rw [h02]; exact hIn2, by rw [h02]; exact ((hW1p i).2.2.1 (hsub hpt).2.1).2⟩, q, (hDsrc12 i (q, pt.2) (hP1.2.2.1 hqW)).1, by rw [h02]; exact (hmap12 _ _ (hWg12.2 _ ⟨_, _, q, rfl⟩)).mp hm1⟩
      have hPair2 : OpCompModPair Obar O J_rev2 i (chartSwap i) W_src W_tgt := ⟨hP1.1, hP1.2.1, fun _ h => hDsrc12 i _ (hP1.2.2.1 h), hP1.2.2.2.1, hP1.2.2.2.2.1, hWt2, fun pt hpt => by obtain ⟨q, hqW, hm1⟩ := hP1.2.2.2.2.2.2 pt hpt; rw [h01] at hm1; exact ⟨q, hqW, by rw [h02]; exact (hmap12 _ _ (hWg12.2 _ ⟨_, _, q, rfl⟩)).mp hm1⟩⟩
      have hL := h4re_modLift_of_pair h01 (hWop i).1 (hWop i).2.1 (fun _ h => ((hWop i).2.2.1 h).1) hP1 fun _ hpt => (hsub hpt).2
      have hj1 := (((h4re_R_mod hR1) i).1 W_src W_tgt hP1).2.2.2 d v hv; have hj2 := (((h4re_R_mod hR2) i).1 W_src W_tgt hPair2).2.2.2 d v hv
      have h12 := (hP12 i).2.2.2.2.2.1 W_src W_tgt hP1 hPair2 (fun pt hpt => ⟨⟨(hsub hpt).1.1, hWt2 hpt⟩, (hsub hpt).2.1⟩) d v hv; have h23 := (hP23 i).2.2.2.2.2.1 W_src W_tgt hPair2 hP3 (fun pt hpt => ⟨⟨hWt2 hpt, (hsub hpt).1.2⟩, (hsub hpt).2.2⟩) d v hv
      have hM := h4re_modAt0 hO; have hP12j1 : opModIsAnalytic d W_tgt (O.modAct 0 (chartSwap i) (P12 i) (jMod1 i v)) := by simpa using (h4re_M_cong hM) (chartSwap i) _ W_tgt 0 d (P12 i) (jMod1 i v) hL (hP12u i).1 hj1
      exact h4re_modEq_trans h23 (h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_tgt 0 d _ _ _ _ hL (hP23u i).1 (hP23u i).1 hj2 hP12j1 (h4re_eqOn_refl _) h12) (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) _ W_tgt 0 0 d _ _ _ hL (hP23u i).1 (hP12u i).1 hj1))),
      h4re_ZOp_cocycle hTrans hF1 hC2a hG5d hO hR1 hR3 hWop hWsq hP13 i⟩, fun i j => ?_⟩
  have hT1 := (h4re_R_ov hR1) i j; have hT2 := (h4re_R_ov hR2) i j; have hT3 := (h4re_R_ov hR3) i j
  have hWov := h4re_Wov_props hO (chartSwap i) (chartSwap j) (hT1.1.2.1.inter hT3.1.2.1) (fun q hq c hc => ⟨hT1.1.2.2.1 q hq.1 c hc, hT3.1.2.2.1 q hq.2 c hc⟩) (fun _ h => h.1.1) (hWop i).1 (hWop i).2.1 (hWop j).1 (hWop j).2.1
  have hDov2 : ∀ q ∈ {q ∈ opCompDov Obar O J_rev1 i j (chartSwap i) (chartSwap j) ∩ opCompDov Obar O J_rev3 i j (chartSwap i) (chartSwap j) | q ∈ W1 i ∩ W2 i ∧ f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q ∈ W1 j ∩ W2 j},
      q ∈ opCompDov Obar O J_rev2 i j (chartSwap i) (chartSwap j) := fun q hq => by
    have hq2 := ((hW1p j).2.2.1 hq.2.2.1).2; have hq1 := ((hW1p i).2.2.1 hq.2.1.1).2; have hne : (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q).2 0 ≠ 0 := ((h4re_O_p0 hO) (chartSwap j)).1 hq2.1
    have hy2 : f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q) = O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact q) := h4re_f1PhaseToContact_contactToPhase _ (by simpa [f1ContactSymplect, f1ContactToPhase] using hne)
    exact ⟨hq.1.1.1, hq1.2.1, hy2 ▸ hq2.2.1, hq1.2.2.1, hy2 ▸ hq2.2.2.1, by rw [← (hW1p i).2.2.2 q hq.2.1.1]; exact hq.1.1.2.2.2.2.2.1, hq2.2.2.2⟩
  have hphi := hO.2.1 (chartSwap i) (chartSwap j) (W1 j ∩ W2 j) _ (hWop j).1 (hWop j).2.1 (fun _ h => ((hWop j).2.2.1 h).1.1) hWov.1 hWov.2 (fun _ h => h.1.1.1) (fun _ h => h.2.2)
  have hph12 := (hphi.2.2.2.2.1 0 _ (hP12u j).1).1; have hph23 := (hphi.2.2.2.2.1 0 _ (hP23u j).1).1; have hT1a := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.1.1) hT1.1; have hT2a := h4re_an_mono hWov.1 hWov.2 hDov2 hT2.1; have hT3a := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.1.2) hT3.1
  have hP12i := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.2.1) (hP12u i).1; have hP23i := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.2.1) (hP23u i).1
  have ht12 : f1ZEqOn _ (f1ZProd 0 0 (TOp2 i j) (O.phiOp (chartSwap i) (chartSwap j) (P12 j))) (f1ZProd 0 0 (P12 i) (TOp1 i j)) := fun d q hq => hT12 i j d q ⟨⟨hq.1.1, hDov2 q hq⟩, hq.2.1.1, hq.2.2.1⟩
  have ht23 : f1ZEqOn _ (f1ZProd 0 0 (TOp3 i j) (O.phiOp (chartSwap i) (chartSwap j) (P23 j))) (f1ZProd 0 0 (P23 i) (TOp2 i j)) := fun d q hq => hT23 i j d q ⟨⟨hDov2 q hq, hq.1.2⟩, hq.2.1.2, hq.2.2.2⟩
  exact h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) (hphi.2.2.2.2.2.1 0 0 _ _ (hP23u j).1 (hP12u j).1)) (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_assoc hF1 hT3a hph23 hph12))
    (h4re_eqOn_trans (h4re_prod_congr hWov.1 ht23 (h4re_eqOn_refl _)) (h4re_eqOn_trans (h4re_prod_assoc hF1 hP23i hT2a hph12) (h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) ht12) (h4re_eqOn_symm (h4re_prod_assoc hF1 hP23i hP12i hT1a))))))

private lemma h4re_p1p1Coord_inv {a1 a2 b1 b2 : Bool} {z : ℂ × ℂ} (h1 : a1 ≠ b1 → z.1 ≠ 0) (h2 : a2 ≠ b2 → z.2 ≠ 0) :
    p1p1Coord (b1, b2) (a1, a2) (p1p1Coord (a1, a2) (b1, b2) z) = z ∧
    ((b1 ≠ a1 → (p1p1Coord (a1, a2) (b1, b2) z).1 ≠ 0) ∧ (b2 ≠ a2 → (p1p1Coord (a1, a2) (b1, b2) z).2 ≠ 0)) ∧
    P1P1Same a1 a2 z b1 b2 (p1p1Coord (a1, a2) (b1, b2) z) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp_all [p1p1Coord, p1FactorCoord, P1P1Same, P1Same]

private lemma h4re_p1_of_same {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    (a ≠ b → z ≠ 0) ∧ (b ≠ a → w ≠ 0) ∧ p1FactorCoord a b z = w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, by simp [p1FactorCoord]⟩
  · exact ⟨fun _ => hz, fun _ => inv_ne_zero hz, by simp [p1FactorCoord, hne]⟩

private lemma h4re_p1p1_of_same {a1 a2 b1 b2 : Bool} {z w : ℂ × ℂ} (h : P1P1Same a1 a2 z b1 b2 w) :
    ((a1 ≠ b1 → z.1 ≠ 0) ∧ (a2 ≠ b2 → z.2 ≠ 0)) ∧
    ((b1 ≠ a1 → w.1 ≠ 0) ∧ (b2 ≠ a2 → w.2 ≠ 0)) ∧
    p1p1Coord (a1, a2) (b1, b2) z = w :=
  let h1 := h4re_p1_of_same h.1; let h2 := h4re_p1_of_same h.2
  ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, Prod.ext h1.2.2 h2.2.2⟩

private lemma h4re_p1Factor_invol (a b : Bool) (z : ℂ) : p1FactorCoord b a (p1FactorCoord a b z) = z := by
  by_cases h : a = b
  · subst h; simp [p1FactorCoord]
  · simp [p1FactorCoord, h, Ne.symm h]

private lemma h4re_p1p1Coord_invol (σ τ : P1P1Chart) (z : ℂ × ℂ) : p1p1Coord τ σ (p1p1Coord σ τ z) = z :=
  Prod.ext (h4re_p1Factor_invol σ.1 τ.1 z.1) (h4re_p1Factor_invol σ.2 τ.2 z.2)

private lemma h4re_an_cast {m n : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (h : m = n) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic n U P := h ▸ hP

private lemma h4re_mul_inv_eq {a b c d : ℂ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a * b⁻¹ = c * d⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul₀ hb, mul_right_comm, eq_mul_inv_iff_mul_eq₀ hd, h]

private lemma h4re_f1ContactToPhase_p0 (y : Fin 5 → ℂ) (t : ℂ) : (f1ContactToPhase y t).2 0 = t := rfl

private lemma h4re_contactToPhase_eq {y1 y2 : Fin 5 → ℂ} {t1 t2 : ℂ} (hy : y1 = y2) (ht : t1 = t2) :
    f1ContactToPhase y1 t1 = f1ContactToPhase y2 t2 := by rw [hy, ht]

private lemma h4re_f1PhaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext r; fin_cases r <;> simp [f1PhaseToContact, conjVec]

private lemma h4re_contactToPhase_conj (y : Fin 5 → ℂ) (t : ℂ) :
    (conjVec (f1ContactToPhase y t).1, conjVec (f1ContactToPhase y t).2) = f1ContactToPhase (conjVec y) (star t) := by
  apply Prod.ext <;> (funext r; fin_cases r <;> simp [f1ContactToPhase, conjVec])

private lemma h4re_obar_symp {ι : Type} (O : IndependentOperatorTuple ι) (a b : ι) (x : F1PhasePt) :
    f1ContactSymplect ((conjOpTuple O).phiY a b) ((conjOpTuple O).cY a b) x =
      (conjVec (f1ContactSymplect (O.phiY a b) (O.cY a b) (conjVec x.1, conjVec x.2)).1,
       conjVec (f1ContactSymplect (O.phiY a b) (O.cY a b) (conjVec x.1, conjVec x.2)).2) := by
  dsimp only [f1ContactSymplect, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
  rw [h4re_f1PhaseToContact_conj, h4re_contactToPhase_conj]; congr 1
  rw [star_mul', star_inv₀]; change _ = _ * star (star (x.2 0)); rw [star_star]

private lemma h4re_obar_modDom {ι : Type} (O : IndependentOperatorTuple ι) (i : ι) (pt : (ℂ × ℂ) × ℂ) :
    pt ∈ (conjOpTuple O).modDom 0 i ↔ (conjAngular pt.1, star pt.2) ∈ O.modDom 0 i := by
  simp only [conjOpTuple, h4re_sigma_zero, opConjModDom, Set.mem_ofPred_eq]

private lemma h4re_obar_Q {ι : Type} (O : IndependentOperatorTuple ι) (a b : Bool) (q : ℂ × ℂ) :
    (conjOpTuple O).Q 0 a b q = conjAtlasPt (O.Q 0 b a (conjAngular q)) := by
  simp only [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4re_sigma_zero]

private lemma h4re_obar_Q_patch {ι : Type} (O : IndependentOperatorTuple ι) (i : ι) (q : ℂ × ℂ) :
    (conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q =
      conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q)) :=
  h4re_obar_Q O (O.modPatch i).2 (O.modPatch i).1 q

private lemma h4re_obar_inChart {ι : Type} (O : IndependentOperatorTuple ι) (p : ι × (Fin 5 → ℂ)) (i : ι) :
    AtlasInChart (conjOpTuple O).OY (conjAtlasPt p) i ↔ AtlasInChart O.OY p i := by
  simp only [AtlasInChart, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, Set.mem_preimage, h4re_conjVec_invol]

private lemma h4re_obar_coord {ι : Type} (O : IndependentOperatorTuple ι) (p : ι × (Fin 5 → ℂ)) (i : ι) :
    atlasCoord (conjOpTuple O).phiY (conjAtlasPt p) i = conjVec (atlasCoord O.phiY p i) := by
  simp only [atlasCoord, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4re_conjVec_invol]

private lemma h4re_p1p1Coord_contAt {a1 a2 b1 b2 : Bool} {z : ℂ × ℂ} (h1 : a1 ≠ b1 → z.1 ≠ 0) (h2 : a2 ≠ b2 → z.2 ≠ 0) :
    ContinuousAt (p1p1Coord (a1, a2) (b1, b2)) z := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> unfold p1p1Coord p1FactorCoord <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  all_goals first
    | exact continuousAt_fst.prodMk continuousAt_snd
    | exact (continuousAt_fst.inv₀ (h1 (by decide))).prodMk continuousAt_snd
    | exact continuousAt_fst.prodMk (continuousAt_snd.inv₀ (h2 (by decide)))
    | exact (continuousAt_fst.inv₀ (h1 (by decide))).prodMk (continuousAt_snd.inv₀ (h2 (by decide)))

private lemma h4re_an_of_modEq {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (hu : opModIsAnalytic d W u) (heq : opModEqOn W u v) : opModIsAnalytic d W v := by
  have hcont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) := (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun k hk pt hpt => (heq k pt hpt).symm.trans (hu.1 k hk pt hpt), hu.2.1, hu.2.2.1, hu.2.2.2.1, fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩, fun K hK hKW => ?_⟩
  · exact ((hu.2.2.2.2.1 r).1 qt hqt).congr (Filter.eventually_of_mem (hu.2.1.mem_nhds hqt) fun z hz => by change u (d - r) (z.1 0, z.1 1) z.2 = v (d - r) (z.1 0, z.1 1) z.2; exact heq (d - r) ((z.1 0, z.1 1), z.2) hz)
  · have h1 := heq (d - r) ((qt.1 0, qt.1 1), c * qt.2) (hu.2.2.1 qt hqt c hc); have h2 := heq (d - r) ((qt.1 0, qt.1 1), qt.2) hqt
    change v (d - r) (qt.1 0, qt.1 1) (c * qt.2) = c ^ (d - (r : ℤ)) * v (d - r) (qt.1 0, qt.1 1) qt.2; rw [← h1, ← h2]; exact (hu.2.2.2.2.1 r).2 qt hqt c hc
  · obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hK hKW; exact ⟨M, A, hM, hA, fun r qt hqt => by change ‖v (d - r) (qt.1 0, qt.1 1) qt.2‖ ≤ _; rw [← heq (d - r) ((qt.1 0, qt.1 1), qt.2) (hKW hqt)]; exact hG r qt hqt⟩

private lemma h4re_mod_an_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {u : OpModSec}
    (hWo : IsOpen W') (hWc : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W') (hSub : W' ⊆ W) (hu : opModIsAnalytic d W u) : opModIsAnalytic d W' u := by
  have hcont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) := (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  exact ⟨fun k hk pt hpt => hu.1 k hk pt (hSub hpt), hWo.preimage hcont, fun qt hqt c hc => (hWc _ hqt).2 c hc, fun qt hqt => (hWc _ hqt).1,
    fun r => ⟨fun qt hqt => (hu.2.2.2.2.1 r).1 qt (hSub hqt), fun qt hqt c hc => (hu.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
    fun K hK hKW => hu.2.2.2.2.2 K hK fun qt hqt => hSub (hKW hqt)⟩

private lemma h4re_modAdd_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModAdd u v) :=
  ⟨fun k hk pt hpt => by simp [opModAdd, hu.1 k hk pt hpt, hv.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
   fun r => ⟨fun qt hqt => ((hu.2.2.2.2.1 r).1 qt hqt).add ((hv.2.2.2.2.1 r).1 qt hqt), fun qt hqt c hc => by
     change h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) + h3ModPiece (opModToH3Form d v) r (qt.1, c * qt.2) = _
     rw [(hu.2.2.2.2.1 r).2 qt hqt c hc, (hv.2.2.2.2.1 r).2 qt hqt c hc, ← mul_add]; rfl⟩,
   fun K hK hKW => let ⟨M1, A1, hM1, hA1, hG1⟩ := hu.2.2.2.2.2 K hK hKW; let ⟨M2, A2, hM2, hA2, hG2⟩ := hv.2.2.2.2.2 K hK hKW
     ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => (norm_add_le _ _).trans (by
       have h1 : ‖u (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ ≤ M1 * max A1 A2 ^ r * ↑r ! := (hG1 r qt hqt).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
       have h2 : ‖v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ ≤ M2 * max A1 A2 ^ r * ↑r ! := (hG2 r qt hqt).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
       linarith)⟩⟩

private lemma h4re_modSmul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec} (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) :=
  ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt], hv.2.1, hv.2.2.1, hv.2.2.2.1,
   fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt), fun qt hqt s hs => by
     change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) = _
     rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; change _ = s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt); ring⟩,
   fun K hK hKW => let ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKW
     ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => by change ‖c * v (d - r) _ _‖ ≤ _; rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hG r qt hqt) (norm_nonneg _)).trans_eq (by ring)⟩⟩

private lemma h4re_conjModAt0_act (hTrans : T_h_4c2d_real_structure_transport_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (m d : ℤ) (A : F1ZSym) (v : OpModSec)
    (hL : OpModDomLiftsInto (conjOpTuple O) 0 i U W) (hA : f1ZIsAnalytic m U A) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic (m + d) W ((conjOpTuple O).modAct 0 i A v) := by
  have hLc : OpModDomLiftsInto O 0 i (f1ConjPhaseSet U) (opConjModDom W) := by
    refine ⟨h4re_conjPhase_open hL.1, h4re_conjPhase_conic hL.2.1, fun q hq => by simpa [conjOpTuple, f1ConjPhaseSet, h4re_conjVec_invol] using hL.2.2.1 hq, h4re_conjModDom_open hL.2.2.2.1, h4re_conjModDom_conic hL.2.2.2.2.1, fun pt hpt => by simpa [conjOpTuple, opConjModDom, h4re_sigma_zero, h4re_conjAngular_invol] using hL.2.2.2.2.2.1 hpt, fun pt hpt => ?_⟩
    have ⟨hIn, hlift⟩ := hL.2.2.2.2.2.2 (conjAngular pt.1, star pt.2) hpt
    have hcoord : atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i = conjVec (atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i) := by
      simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, h4re_sigma_zero, h4re_conjAngular_invol, h4re_conjVec_invol]
    refine ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4re_sigma_zero, h4re_conjAngular_invol, h4re_conjVec_invol] using hIn, ?_⟩; rw [hcoord]
    have hcp : (conjVec (f1ContactToPhase (conjVec (atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i)) pt.2).1, conjVec (f1ContactToPhase (conjVec (atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i)) pt.2).2) =
        f1ContactToPhase (atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i) (star pt.2) := by ext a <;> fin_cases a <;> simp [f1ContactToPhase, conjVec]
    simpa [f1ConjPhaseSet, hcp] using hlift
  have h1 := (h4re_modAt0 hO).2.2.2.2.2.1 i _ _ m d (f1ZConj A) (opModSecConj v) hLc (hC2a.2.1.1 m U A hA) (hTrans.1.2.2.1 d W v hv)
  have hW_inv : opConjModDom (opConjModDom W) = W := by ext ⟨q, t⟩; simp [opConjModDom, h4re_conjAngular_invol]
  rw [hTrans.1.2.2.2 O i A v]; simpa [hW_inv] using hTrans.1.2.2.1 (m + d) (opConjModDom W) _ h1

private lemma h4re_cone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) ∧ (∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V) := by
  have hcont : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun a => by fin_cases a <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact ⟨(hVo.preimage hcont).inter (isOpen_ne.preimage continuous_snd), fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩⟩

private lemma h4re_slit_mark_gauge_iff
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    {k : ι → ι → F1ZSym → F1ZSym} (R : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar C) (hj : R.P.j = chartSwap R.P.i) :
    let jMod' : ι → OpModSec → OpModSec := fun i v => O.modAct 0 (chartSwap i) (P i) (jMod i v)
    h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i) ↔ h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod' i) := by
  intro jMod'; let J_rev := conjCalibratedAffineHom J_aff; have hJ0 : J_rev.base 0 = 0 := (h4re_R_J0 hR); have hModx : OpIsLocallyStandardModuleAtV2 O (J_rev.base 0) := hJ0.symm ▸ h4re_modAt0 hO
  constructor
  · intro hSlit; refine ⟨hSlit.1, fun q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
    obtain ⟨hf, hmul, hnorm⟩ := hSlit.2 q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v
    have hPu := h4re_unit_mono Lt.1 Lt.2.1 (hj ▸ Lt.2.2.1) (hP R.P.i); obtain ⟨hw', hq_eq, _⟩ := h4re_rootGerm_unit_eq hModx Lt hPu.1 hPu.2.1 (h1RootOpMarkV1 It zt) ht ⟨jMod R.P.i v.val, hf⟩
    have hact : O.modAct (J_rev.base 0) R.P.j (P R.P.i) (jMod R.P.i v.val) = jMod' R.P.i v.val := by simp only [jMod', hJ0, hj]
    have hw'' : opModIsAnalytic 0 (h1SymbolCone Vt) (jMod' R.P.i v.val) := hact ▸ hw'
    have hq_eq' : (Quot.mk (H1RootGermRelV1 (O := O) (x := J_rev.base 0) (i := R.P.j) (p := h1RootOpMarkV1 It zt)) ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨jMod' R.P.i v.val, hw''⟩⟩ : H1RootGermV1 O (J_rev.base 0) R.P.j (h1RootOpMarkV1 It zt)) = Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨jMod R.P.i v.val, hf⟩⟩ := by
      convert hq_eq using 2; exact congrArg (fun s : H1SymbolSection (h1SymbolCone Vt) => (⟨Ut, h1SymbolCone Vt, Lt, ht, s⟩ : H1RootGermRepV1 O (J_rev.base 0) R.P.j (h1RootOpMarkV1 It zt))) (Subtype.ext hact.symm)
    exact ⟨hw'', by simpa only [hq_eq'] using ⟨hmul, hnorm⟩⟩
  · intro hSlit; refine ⟨hSlit.1, fun q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
    obtain ⟨hf', hmul, hnorm⟩ := hSlit.2 q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v
    have hPair : OpCompModPair (conjOpTuple O) O J_rev R.P.i (chartSwap R.P.i) (h1SymbolCone Vs) (h1SymbolCone Vt) := by
      have hsp := R.P.spec; have hCs := h4re_cone_open hVso; have hCt := h4re_cone_open hVto
      refine ⟨hCs.1, hCs.2, fun pt hpt => hj ▸ hsp.2.2.2.1 ⟨(hVs hpt.1).1, hpt.2⟩, hCt.1, hCt.2, fun pt hpt => hj ▸ hsp.2.2.2.2.1 ⟨R.in_parent (hVt hpt.1), hpt.2⟩, fun pt' hpt' => ?_⟩
      have hq' := hsp.2.2.2.2.2.2.2.1 ![pt'.1.1, pt'.1.2] (R.in_parent (hVt hpt'.1))
      refine ⟨(R.P.angle ![pt'.1.1, pt'.1.2] 0, R.P.angle ![pt'.1.1, pt'.1.2] 1), ⟨?_, hpt'.2⟩, hj ▸ hq'.2.2⟩
      change (![R.P.angle ![pt'.1.1, pt'.1.2] 0, R.P.angle ![pt'.1.1, pt'.1.2] 1] : H3ModQ) ∈ Vs
      have heq : (![R.P.angle ![pt'.1.1, pt'.1.2] 0, R.P.angle ![pt'.1.1, pt'.1.2] 1] : H3ModQ) = R.P.angle ![pt'.1.1, pt'.1.2] := by ext a; fin_cases a <;> rfl
      rw [heq]; exact hM1 hpt'.1
    have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (jMod R.P.i v.val) := (((h4re_R_mod hR) R.P.i).1 _ _ hPair).2.2.2 0 v.val v.property
    have hPu := h4re_unit_mono Lt.1 Lt.2.1 (hj ▸ Lt.2.2.1) (hP R.P.i); obtain ⟨hw', hq_eq, _⟩ := h4re_rootGerm_unit_eq hModx Lt hPu.1 hPu.2.1 (h1RootOpMarkV1 It zt) ht ⟨jMod R.P.i v.val, hf⟩
    have hact : O.modAct (J_rev.base 0) R.P.j (P R.P.i) (jMod R.P.i v.val) = jMod' R.P.i v.val := by simp only [jMod', hJ0, hj]
    have hq_eq' : (Quot.mk (H1RootGermRelV1 (O := O) (x := J_rev.base 0) (i := R.P.j) (p := h1RootOpMarkV1 It zt)) ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨jMod R.P.i v.val, hf⟩⟩ : H1RootGermV1 O (J_rev.base 0) R.P.j (h1RootOpMarkV1 It zt)) = Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨jMod' R.P.i v.val, hf'⟩⟩ := by
      refine hq_eq.symm.trans ?_; congr 1; exact congrArg (fun s : H1SymbolSection (h1SymbolCone Vt) => (⟨Ut, h1SymbolCone Vt, Lt, ht, s⟩ : H1RootGermRepV1 O (J_rev.base 0) R.P.j (h1RootOpMarkV1 It zt))) (Subtype.ext hact)
    exact ⟨hf, by simpa only [hq_eq'] using ⟨hmul, hnorm⟩⟩

private lemma h4re_opStdModAct_principal_unit {Q : F1ZSym} {u : OpModSec} {q : ℂ × ℂ} {t : ℂ} (hQ : f1Principal 0 Q (![0, q.1, q.2], ![1, 0, 0]) = 1) :
    opModPrincipal 0 (opStdModAct 0 0 Q u) q t = opModPrincipal 0 u q t := by
  have h1 : Q 0 ![0, q.1, q.2] ![1, 0, 0] = 1 := hQ
  simp [opModPrincipal, opStdModAct, opModOfH3Form, opModToH3Form, h3Act, h3SymTaylorCoeff, h3ModIterQ, h3ModPiece, f1ZPiece, h1]

private lemma h4re_twist_slice_window (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hJ' : ∀ i Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i A) (g5Ad (P i) m (JOp i A)))
    (R : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := fun i _ => JOp i) Cbar C) (hj : R.P.j = chartSwap R.P.i) :
    let J_rev := conjCalibratedAffineHom J_aff; let jMod' : ι → OpModSec → OpModSec := fun i v => O.modAct 0 (chartSwap i) (P i) (jMod i v)
    ∃ R' : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => JOp' i) Cbar C,
      R'.P.i = R.P.i ∧ R'.P.j = R.P.j ∧ R'.window = R.window ∧
      (h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i) → h4GluedSliceWindowSlitMarkComparisonV1 R' (fun i _ => jMod' i)) := by
  intro J_rev jMod'; let Obar := conjOpTuple O; have hJ0 : J_rev.base 0 = 0 := (h4re_R_J0 hR); have hM := h4re_modAt0 hO; have hMx : OpIsLocallyStandardModuleAtV2 O (J_rev.base 0) := hJ0.symm ▸ hM
  let Q0 := R.P; have hsp := Q0.spec
  rcases hsp with ⟨hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9, hsp10, hsp11, hfwd_def, hrev_def, hsp14, hsp15, hsp16, hsp17, hsp18, hsp19, hsp20, hsp21, hsp22, hsp23, hsp24, hsp25⟩
  obtain ⟨S2⟩ := hsp24
  let Pu := P Q0.i; have hPu : g5IsNormalizedUnitary (O.UOp Q0.j) Pu := hj ▸ hP Q0.i; have hPau := h4re_unit_adj hF1 hPu
  let tr' : OpModSec → OpModSec := fun w => Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.iso2Inv (Q0.transport w)))
  let trInv' : OpModSec → OpModSec := fun w => Q0.transportInv (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) (Q0.iso2Inv w)))
  let fwd' : OpModSec → OpModSec := fun v => Q0.iso2Inv (tr' (Q0.iso1 v))
  let rev' : OpModSec → OpModSec := fun w => Q0.iso1Inv (trInv' (Q0.iso2 w))
  have hW_eq : ∀ {V : Set H3ModQ} (_hV : V ⊆ Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius),
      {pt ∈ O.modDom (J_rev.base 0) Q0.j | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V} = h1SymbolCone V := fun {V} hV => by
    ext pt; constructor
    · rintro ⟨hdom, hptV⟩; exact ⟨hptV, (hMx.1 Q0.j).2 pt hdom |>.1⟩
    · rintro ⟨hptV, ht⟩; exact ⟨S2.chosen.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (S2.contains (hV hptV)) pt.2 ht, hptV⟩
  have hL_cone : ∀ {V : Set H3ModQ}, IsOpen V → V ⊆ Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius → OpModDomLiftsInto O (J_rev.base 0) Q0.j (O.UOp Q0.j) (h1SymbolCone V) := fun hVo hV =>
    let hc := h4re_cone_open hVo
    ⟨(hO.1.1 Q0.j).1, (hO.1.1 Q0.j).2, Subset.rfl, hc.1, hc.2, fun pt hpt => S2.chosen.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (S2.contains (hV hpt.1)) pt.2 hpt.2,
     fun pt hpt => let hdom := S2.chosen.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (S2.contains (hV hpt.1)) pt.2 hpt.2
       ⟨((hMx.2.1 Q0.j pt.1 pt.2).mp hdom).2, hMx.2.2.1 Q0.j pt hdom⟩⟩
  have hiso2_props : ∀ {V : Set H3ModQ} (hVo : IsOpen V) (hV : V ⊆ Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius),
      let W := h1SymbolCone V
      (∀ d m1 m2, opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → opModEqOn W m1 m2 → opModEqOn W (Q0.iso2 m1) (Q0.iso2 m2) ∧ opModEqOn W (Q0.iso2Inv m1) (Q0.iso2Inv m2)) ∧
      (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (Q0.iso2 v) ∧ opModIsAnalytic d W (Q0.iso2Inv v)) ∧
      (∀ d v, opModIsAnalytic d W v → opModEqOn W (Q0.iso2Inv (Q0.iso2 v)) v ∧ opModEqOn W (Q0.iso2 (Q0.iso2Inv v)) v) ∧
      (∀ d v, opModIsAnalytic d W v → opModEqOn W (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu v)) (opStdModAct 0 d (S2.straight Pu) (Q0.iso2 v))) := fun hVo hV => by
    have hc := S2.chosen.2.2.2.2.2.2.2.2.2.2.2.2 _ hVo (hV.trans S2.contains); rw [hW_eq hV] at hc
    exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.1, fun d v hv => hc.2.2.2.2.2 (O.UOp Q0.j) S2.rZ S2.rTheta S2.chosen.2.2.2.1 le_rfl S2.chosen.2.2.2.2.1 le_rfl (hO.1.1 Q0.j).1 (hO.1.1 Q0.j).2 Subset.rfl
      (fun q hq => S2.chosen.2.2.2.2.2.2.2.1 ⟨hq.1, S2.contains (hV hq.2.1), hq.2.2⟩) 0 d Pu v hPu.1 hv⟩
  have hfwd_eq : ∀ {V1 V2 : Set H3ModQ} (hV1o : IsOpen V1) (hV1 : V1 ⊆ Q0.source) (hV2o : IsOpen V2) (hV2 : V2 ⊆ Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius)
      (hM : Set.MapsTo Q0.angle V2 V1) {d : ℤ} {v : OpModSec}, opModIsAnalytic d (h1SymbolCone V1) v →
      opModEqOn (h1SymbolCone V2) (fwd' v) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := by
    intro V1 V2 hV1o hV1 hV2o hV2 hM d v hv
    have hf := (hsp20 _ _ hV1o hV1 hV2o hV2 hM).2.2.2.1 d v hv
    have hL := hL_cone hV2o hV2; have hPfa : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d Pu _ hL hPu.1 hf
    have h2 := hiso2_props hV2o hV2
    have heq : fwd' v = Q0.iso2Inv (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v))) := by simp only [fwd', tr', hfwd_def]
    rw [heq]; exact (h2.2.2.1 d _ hPfa).1
  have hrev_eq : ∀ {V1 V2 : Set H3ModQ} (hV1o : IsOpen V1) (hV1 : V1 ⊆ Q0.source) (hV2o : IsOpen V2) (hV2 : V2 ⊆ Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius)
      (hM : Set.MapsTo Q0.angleInv V1 V2) {d : ℤ} {w : OpModSec}, opModIsAnalytic d (h1SymbolCone V2) w →
      opModEqOn (h1SymbolCone V1) (rev' w) (Q0.reverse (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) w)) := by
    intro V1 V2 hV1o hV1 hV2o hV2 hM d w hw
    have hL := hL_cone hV2o hV2; have h2 := hiso2_props hV2o hV2
    have hPaw : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) w) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d _ _ hL hPau.1 hw
    have hwi := (h2.2.2.1 d w hw).1
    have hPaw2 : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) (Q0.iso2Inv (Q0.iso2 w))) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d _ _ hL hPau.1 ((h2.2.1 d _ ((h2.2.1 d w hw).1)).2)
    have hActEq := (h4re_M_act hMx) Q0.j _ _ 0 d _ _ _ _ hL hPau.1 hPau.1 ((h2.2.1 d _ ((h2.2.1 d w hw).1)).2) hw (h4re_eqOn_refl _) hwi
    have hr1 : rev' w = Q0.reverse (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) (Q0.iso2Inv (Q0.iso2 w))) := by simp only [rev', trInv', hrev_def]
    rw [hr1]; exact (hsp21 _ _ hV1o hV1 hV2o hV2 hM).1 d _ _ hPaw2 hPaw hActEq
  have htube_oc : IsOpen (h3Tube S2.angular S2.rZ S2.rTheta) ∧ f1IsConic (h3Tube S2.angular S2.rZ S2.rTheta) := by
    have hP0 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hQ : IsOpen {pt : F1PhasePt | (![pt.1 1, pt.1 2] : H3ModQ) ∈ S2.angular} :=
      S2.chosen.1.preimage (continuous_pi fun a => by fin_cases a <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst])
    have hZ : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < S2.rZ} := isOpen_lt (((continuous_apply 0).comp continuous_fst).norm) continuous_const
    have hT1 := ((((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage hP0 (isOpen_Iio (a := S2.rTheta))
    have hT2 := ((((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage hP0 (isOpen_Iio (a := S2.rTheta))
    have hEq : h3Tube S2.angular S2.rZ S2.rTheta = (({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 1 / pt.2 0‖ < S2.rTheta}) ∩ ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 2 / pt.2 0‖ < S2.rTheta})) ∩ {pt | (![pt.1 1, pt.1 2] : H3ModQ) ∈ S2.angular} ∩ {pt | ‖pt.1 0‖ < S2.rZ} := by
      ext pt; exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩, h.2.1⟩, h.2.2.1⟩, fun h => ⟨h.1.1.1.1, h.1.2, h.2, h.1.1.1.2, h.1.1.2.2⟩⟩
    exact ⟨by rw [hEq]; exact ((hT1.inter hT2).inter hQ).inter hZ, fun pt hpt c hc => ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1,
      by change ‖(c * pt.2 1) / (c * pt.2 0)‖ < S2.rTheta; rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.1,
      by change ‖(c * pt.2 2) / (c * pt.2 0)‖ < S2.rTheta; rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.2⟩⟩
  have hst_loc := S2.chosen.2.2.2.2.2.2.2.2.2.2.2.1 (O.UOp Q0.j) (h3Tube S2.angular S2.rZ S2.rTheta) (hO.1.1 Q0.j).1 (hO.1.1 Q0.j).2 Subset.rfl htube_oc.1 htube_oc.2 Subset.rfl S2.chosen.2.2.2.2.2.2.2.1
  have hprinc_eq : ∀ {V1 V2 : Set H3ModQ} (hV1o : IsOpen V1) (hV1 : V1 ⊆ Q0.source) (hV2o : IsOpen V2) (hV2 : V2 ⊆ Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius)
      (hM : Set.MapsTo Q0.angle V2 V1) {v : OpModSec}, opModIsAnalytic 0 (h1SymbolCone V1) v →
      ∀ pt ∈ h1SymbolCone V2, opModPrincipal 0 (Q0.iso2 (fwd' v)) pt.1 pt.2 = opModPrincipal 0 (Q0.iso2 (Q0.forward v)) pt.1 pt.2 := by
    intro V1 V2 hV1o hV1 hV2o hV2 hM v hv pt hpt
    have hf := (hsp20 _ _ hV1o hV1 hV2o hV2 hM).2.2.2.1 0 v hv
    have hL := hL_cone hV2o hV2; have h2 := hiso2_props hV2o hV2
    have hPfa : opModIsAnalytic 0 (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := (h4re_M_cong hMx) Q0.j _ _ 0 0 Pu _ hL hPu.1 hf
    have hfa' : opModIsAnalytic 0 (h1SymbolCone V2) (fwd' v) := by
      have heq : fwd' v = Q0.iso2Inv (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v))) := by simp only [fwd', tr', hfwd_def]
      rw [heq]; exact (h2.2.1 0 _ (h2.2.1 0 _ hPfa).1).2
    have h1 := (h2.1 0 _ _ hfa' hPfa (hfwd_eq hV1o hV1 hV2o hV2 hM hv)).1 0 pt hpt
    have h2' := h2.2.2.2 0 _ hf 0 pt hpt
    have htube : (![0, pt.1.1, pt.1.2], ![1, 0, 0]) ∈ h3Tube S2.angular S2.rZ S2.rTheta :=
      ⟨one_ne_zero, S2.contains (hV2 hpt.1), by change ‖(0 : ℂ)‖ < S2.rZ; rw [norm_zero]; exact S2.chosen.2.2.2.1,
       by change ‖(0 : ℂ) / 1‖ < S2.rTheta; rw [zero_div, norm_zero]; exact S2.chosen.2.2.2.2.1,
       by change ‖(0 : ℂ) / 1‖ < S2.rTheta; rw [zero_div, norm_zero]; exact S2.chosen.2.2.2.2.1⟩
    have hQ1 : f1Principal 0 (S2.straight Pu) (![0, pt.1.1, pt.1.2], ![1, 0, 0]) = 1 :=
      ((hst_loc.2.2.2.2.1 0 Pu hPu.1).2 _ htube).trans (hPu.2.1.2 _ (S2.chosen.2.2.2.2.2.2.2.1 htube))
    exact (h1.trans h2').trans (h4re_opStdModAct_principal_unit hQ1)
  have hQ0_spec' :
      let x : MPt := 0; let x2 := J_rev.base x; let V_t : Set H3ModQ := Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Q0.source ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      0 < Q0.radius ∧ IsOpen Q0.source ∧ IsPreconnected Q0.source ∧ W_s ⊆ h4ModSrcAtV1 Obar O J_rev x Q0.i Q0.j ∧ W_t ⊆ h4ModTgtAtV1 Obar O J_rev x Q0.i Q0.j ∧
      AnalyticOnNhd ℂ Q0.angle V_t ∧ AnalyticOnNhd ℂ Q0.angleInv Q0.source ∧
      (∀ q ∈ V_t, Q0.angle q ∈ Q0.source ∧ Q0.angleInv (Q0.angle q) = q ∧ AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (Obar.Q x (Obar.modPatch Q0.i).1 (Obar.modPatch Q0.i).2 (Q0.angle q 0, Q0.angle q 1)) (O.Q x2 (O.modPatch Q0.j).1 (O.modPatch Q0.j).2 (q 0, q 1))) ∧
      (∀ q ∈ Q0.source, Q0.angleInv q ∈ V_t ∧ Q0.angle (Q0.angleInv q) = q) ∧ Q0.source = Q0.angle '' V_t ∧
      Q0.phase = (fun pt => Q0.phi1Inv (opCompPhaseMap Obar J_rev Q0.i Q0.j (Q0.phi2 pt))) ∧ fwd' = (fun v => Q0.iso2Inv (tr' (Q0.iso1 v))) ∧ rev' = (fun v => Q0.iso1Inv (trInv' (Q0.iso2 v))) ∧
      AnalyticOnNhd ℂ Q0.J V_t ∧ (∀ q ∈ V_t, Q0.lam q ≠ 0 ∧ Q0.J q ≠ 0 ∧ Q0.J q ^ 2 = (fderiv ℂ (fun w => Q0.angle w 0) q ![1, 0] * fderiv ℂ (fun w => Q0.angle w 1) q ![0, 1] - fderiv ℂ (fun w => Q0.angle w 0) q ![0, 1] * fderiv ℂ (fun w => Q0.angle w 1) q ![1, 0])) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 → let p_t : F1PhasePt := (![0, q 0, q 1], ![t, 0, 0]); let p_s : F1PhasePt := (![0, Q0.angle q 0, Q0.angle q 1], ![Q0.lam q * t, 0, 0])
        Q0.phase p_t = p_s ∧ opCompPhaseMap Obar J_rev Q0.i Q0.j (Q0.phi2 p_t) = Q0.phi1 p_s ∧
        (∃ t_s : ℂ, t_s ≠ 0 ∧ Q0.phi1 p_s = f1ContactToPhase (atlasCoord Obar.phiY (Obar.Q x (Obar.modPatch Q0.i).1 (Obar.modPatch Q0.i).2 (Q0.angle q 0, Q0.angle q 1)) Q0.i) t_s) ∧
        (∃ t_t : ℂ, t_t ≠ 0 ∧ Q0.phi2 p_t = f1ContactToPhase (atlasCoord O.phiY (O.Q x2 (O.modPatch Q0.j).1 (O.modPatch Q0.j).2 (q 0, q 1)) Q0.j) t_t)) ∧
      (∀ V, IsOpen V → V ⊆ Q0.source → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v → opModIsAnalytic d (h1SymbolCone V) (Q0.iso1 v)) ∧
      (∀ V, IsOpen V → V ⊆ V_t → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v → opModIsAnalytic d (h1SymbolCone V) (Q0.iso2 v)) ∧
      (let e₁ := Q0.iso1Inv opModGen0; opModIsAnalytic 0 W_s e₁ ∧ opModEqOn W_s (Q0.iso1 e₁) opModGen0 ∧ opModEqOn W_t (Q0.iso2 (fwd' e₁)) (tr' opModGen0) ∧
        (∀ pt ∈ W_t, opModPrincipal 0 (Q0.iso2 (fwd' e₁)) pt.1 pt.2 = Q0.J ![pt.1.1, pt.1.2]) ∧
        ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ Q0.source → IsOpen Vb → Vb ⊆ V_t → Set.MapsTo Q0.angle Vb Va →
          ∀ (v : OpModSec), opModIsAnalytic 0 (h1SymbolCone Va) v → ∀ pt ∈ h1SymbolCone Vb,
            let q := (![pt.1.1, pt.1.2] : H3ModQ); let m₁ := opModPrincipal 0 (Q0.iso1 v) (Q0.angle q 0, Q0.angle q 1) (Q0.lam q * pt.2)
            opModPrincipal 0 (Q0.iso2 (fwd' v)) pt.1 pt.2 = m₁ * Q0.J q ∧
            ∀ (m₂ : ℂ), m₁ ≠ 0 → m₂ ≠ 0 → let a := m₂ / (m₁ * Q0.J ![pt.1.1, pt.1.2]); a ≠ 0 ∧ opModPrincipal 0 (Q0.iso2 (opModSmul a (fwd' v))) pt.1 pt.2 = m₂) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Q0.source → IsOpen V2 → V2 ⊆ V_t → Set.MapsTo Q0.angle V2 V1 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}; let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 → opModEqOn W1 m1 m2 → opModEqOn W2 (fwd' m1) (fwd' m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 → opModEqOn W2 (fwd' (opModAdd m1 m2)) (opModAdd (fwd' m1) (fwd' m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W1 v → opModEqOn W2 (fwd' (opModSmul c v)) (opModSmul c (fwd' v))) ∧
        (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (fwd' v)) ∧
        (∀ (U1 U2 : Set F1PhasePt), OpModDomLiftsInto Obar x Q0.i U1 W1 → OpModDomLiftsInto O x2 Q0.j U2 W2 → U2 ⊆ opCompDtgt Obar O J_rev Q0.i Q0.j → Set.MapsTo (opCompPhaseMap Obar J_rev Q0.i Q0.j) U2 U1 →
          ∀ m d A v, f1ZIsAnalytic m U1 A → opModIsAnalytic d W1 v → opModEqOn W2 (fwd' (Obar.modAct x Q0.i A v)) (O.modAct x2 Q0.j (JOp' Q0.i A) (fwd' v)))) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Q0.source → IsOpen V2 → V2 ⊆ V_t → Set.MapsTo Q0.angleInv V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}; let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 → opModEqOn W2 m1 m2 → opModEqOn W1 (rev' m1) (rev' m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 → opModEqOn W1 (rev' (opModAdd m1 m2)) (opModAdd (rev' m1) (rev' m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W2 v → opModEqOn W1 (rev' (opModSmul c v)) (opModSmul c (rev' v))) ∧
        (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (rev' v))) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Q0.source → IsOpen V2 → V2 ⊆ V_t → Set.MapsTo Q0.angle V2 V1 → Set.MapsTo Q0.angleInv V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}; let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (rev' (fwd' v)) v) ∧ (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (fwd' (rev' w)) w)) ∧
      Nonempty (H1RetainedPhysicalStraighteningV1 (h4RecenterPointV1 Obar x) 0 Q0.i Q0.source Q0.phi1 Q0.phi1Inv Q0.iso1 Q0.iso1Inv) ∧
      Nonempty (H1RetainedPhysicalStraighteningV1 O x2 Q0.j V_t Q0.phi2 Q0.phi2Inv Q0.iso2 Q0.iso2Inv) ∧
      ∀ {X_s X_t : Set MPt} {Q_s Q_t : Set H3ModQ} {A_s A_t : MPt → OpModSec → OpModSec}
        (Cs0 : H1SlitProjectiveGermLineV1 (fun _ => Obar) id Q0.i X_s Q_s A_s) (Ct0 : H1SlitProjectiveGermLineV1 (fun _ => O) id Q0.j X_t Q_t A_t)
        (hs : x ∈ X_s) (ht : x2 ∈ X_t), IsOpen Q_s → IsOpen Q_t →
        (∀ W, IsOpen W → W ⊆ Q_s → (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v → opModIsAnalytic 0 (h1SymbolCone W) (A_s x v)) ∧ (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v → opModEqOn (h1SymbolCone W) (A_s x (opModSmul a v)) (opModSmul a (A_s x v)))) →
        (∀ W, IsOpen W → W ⊆ Q_t → (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v → opModIsAnalytic 0 (h1SymbolCone W) (A_t x2 v)) ∧ (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v → opModEqOn (h1SymbolCone W) (A_t x2 (opModSmul a v)) (opModSmul a (A_t x2 v)))) →
        let a_s := fun q : H3ModQ => Cs0.frame.line (x, q) 1 * opModPrincipal 0 (A_s x (Q0.iso1Inv opModGen0)) (q 0, q 1) 1
        let a_t := fun q : H3ModQ => Ct0.frame.line (x2, q) 1 * opModPrincipal 0 (A_t x2 (Q0.iso2Inv opModGen0)) (q 0, q 1) 1
        let γ := fun q => a_t q * Q0.J q / a_s (Q0.angle q); let C_s := fun q => Cs0.frame.relativeSquare (x, q) * Cs0.frame.baseFrame x
        let C_t := fun q => Ct0.frame.relativeSquare (x2, q) * Ct0.frame.baseFrame x2; let D_s := fun q => a_s q ^ 2 * C_s q; let D_t := fun q => a_t q ^ 2 * C_t q; let B := (V_t ∩ Q_t) ∩ Q0.angle ⁻¹' Q_s
        AnalyticOnNhd ℂ γ B ∧ ∀ q ∈ B, γ q ≠ 0 ∧ γ q ^ 2 = (D_t q / D_s (Q0.angle q)) * (Q0.J q ^ 2 * C_s (Q0.angle q) / C_t q) ∧
          ∀ (u : ℂ) (_hu : u ≠ 0) (p_s p_t : (ℂ × ℂ) × ℂ), p_s.1 = (Q0.angle q 0, Q0.angle q 1) → p_t = ((q 0, q 1), u) →
            ∀ (ha : p_s ∈ h1SymbolCone Q_s) (hb : p_t ∈ h1SymbolCone Q_t), ∀ Va Vb, IsOpen Va → Va ⊆ Q0.source ∩ Q_s → IsOpen Vb → Vb ⊆ V_t ∩ Q_t → Set.MapsTo Q0.angle Vb Va →
              let Wa := h1SymbolCone Va; let Wb := h1SymbolCone Vb
              ∀ (U_s U_t : Set F1PhasePt) (Ls : OpModDomLiftsInto Obar x Q0.i U_s Wa) (Lt : OpModDomLiftsInto O x2 Q0.j U_t Wb) (hps : p_s ∈ Wa) (hpt : p_t ∈ Wb) (v : H1SymbolSection Wa) (hv : opModIsAnalytic 0 Wb (fwd' v.val)),
                h1GermAngularReadV1 Ct0 x2 ht p_t hb (Quot.mk _ ⟨U_t, Wb, Lt, hpt, ⟨fwd' v.val, hv⟩⟩) = γ q * h1GermAngularReadV1 Cs0 x hs p_s ha (Quot.mk _ ⟨U_s, Wa, Ls, hps, v⟩) := by
    refine ⟨hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9, hsp10, hsp11, rfl, rfl, hsp14, hsp15, hsp16, hsp17, hsp18, ?_, ?_, ?_, ?_, hsp23, ⟨S2⟩, ?_⟩
    · have hVt_o : IsOpen (Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius) := Metric.isOpen_ball
      have hM_all : Set.MapsTo Q0.angle (Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius) Q0.source := fun q hq => (hsp8 q hq).1
      have h2 := hiso2_props hVt_o Subset.rfl; have hL := hL_cone hVt_o Subset.rfl
      have hfe1 := (hsp20 _ _ hsp2 Subset.rfl hVt_o Subset.rfl hM_all).2.2.2.1 0 _ hsp19.1
      have hPfe1 : opModIsAnalytic 0 (h1SymbolCone (Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius)) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward (Q0.iso1Inv opModGen0))) := (h4re_M_cong hMx) Q0.j _ _ 0 0 Pu _ hL hPu.1 hfe1
      have htr_an : opModIsAnalytic 0 (h1SymbolCone (Metric.ball ![Q0.center.1, Q0.center.2] Q0.radius)) (Q0.transport opModGen0) :=
        h4re_an_of_modEq (h2.2.1 0 _ hfe1).1 hsp19.2.2.1
      refine ⟨hsp19.1, hsp19.2.1, ?_, fun pt hpt => (hprinc_eq hsp2 Subset.rfl hVt_o Subset.rfl hM_all hsp19.1 pt hpt).trans (hsp19.2.2.2.1 pt hpt), fun Va Vb hVao hVa hVbo hVb hMab v hv pt hpt => ?_⟩
      · have hL1 : opModEqOn _ (Q0.iso2 (fwd' (Q0.iso1Inv opModGen0))) (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward (Q0.iso1Inv opModGen0)))) :=
          (h2.1 0 _ _ (by rw [show fwd' (Q0.iso1Inv opModGen0) = Q0.iso2Inv (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward (Q0.iso1Inv opModGen0)))) by simp only [fwd', tr', hfwd_def]]; exact (h2.2.1 0 _ (h2.2.1 0 _ hPfe1).1).2) hPfe1 (hfwd_eq hsp2 Subset.rfl hVt_o Subset.rfl hM_all hsp19.1)).1
        have hti : opModEqOn _ (Q0.iso2Inv (Q0.transport opModGen0)) (Q0.forward (Q0.iso1Inv opModGen0)) :=
          h4re_modEq_trans (h2.1 0 _ _ htr_an (h2.2.1 0 _ hfe1).1 (h4re_modEq_symm hsp19.2.2.1)).2 (h2.2.2.1 0 _ hfe1).1
        have hact_eq := (h4re_M_act hMx) Q0.j _ _ 0 0 Pu Pu _ _ hL hPu.1 hPu.1 (h2.2.1 0 _ htr_an).2 hfe1 (h4re_eqOn_refl _) hti
        exact h4re_modEq_trans hL1 (h4re_modEq_symm ((h2.1 0 _ _ ((h4re_M_cong hMx) Q0.j _ _ 0 0 Pu _ hL hPu.1 (h2.2.1 0 _ htr_an).2) hPfe1 hact_eq).1))
      · have h0 := hsp19.2.2.2.2 Va Vb hVao hVa hVbo hVb hMab v hv pt hpt; refine ⟨(hprinc_eq hVao hVa hVbo hVb hMab hv pt hpt).trans h0.1, fun m2 hm1 hm2 => ?_⟩
        have h2b := hiso2_props hVbo hVb; have hfa : opModIsAnalytic 0 (h1SymbolCone Vb) (fwd' v) := by
          have hf := (hsp20 _ _ hVao hVa hVbo hVb hMab).2.2.2.1 0 v hv
          have hPfa : opModIsAnalytic 0 (h1SymbolCone Vb) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := (h4re_M_cong hMx) Q0.j _ _ 0 0 Pu _ (hL_cone hVbo hVb) hPu.1 hf
          rw [show fwd' v = Q0.iso2Inv (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v))) by simp only [fwd', tr', hfwd_def]]; exact (h2b.2.1 0 _ (h2b.2.1 0 _ hPfa).1).2
        have hsm := (S2.chosen.2.2.2.2.2.2.2.2.2.2.2.2 Vb hVbo (hVb.trans S2.contains)).2.2.1 0 (m2 / (opModPrincipal 0 (Q0.iso1 v) (Q0.angle ![pt.1.1, pt.1.2] 0, Q0.angle ![pt.1.1, pt.1.2] 1) (Q0.lam ![pt.1.1, pt.1.2] * pt.2) * Q0.J ![pt.1.1, pt.1.2])) (fwd' v) (by rwa [hW_eq hVb]) |>.1
        rw [hW_eq hVb] at hsm; refine ⟨(h0.2 m2 hm1 hm2).1, ?_⟩
        change Q0.iso2 (opModSmul _ (fwd' v)) 0 pt.1 pt.2 = m2
        rw [hsm 0 pt hpt]; change _ * opModPrincipal 0 (Q0.iso2 (fwd' v)) pt.1 pt.2 = m2
        rw [hprinc_eq hVao hVa hVbo hVb hMab hv pt hpt, h0.1]
        have hne : opModPrincipal 0 (Q0.iso1 v) (Q0.angle ![pt.1.1, pt.1.2] 0, Q0.angle ![pt.1.1, pt.1.2] 1) (Q0.lam ![pt.1.1, pt.1.2] * pt.2) * Q0.J ![pt.1.1, pt.1.2] ≠ 0 := mul_ne_zero hm1 (hsp15 _ (hVb hpt.1)).2.1
        exact div_mul_cancel₀ m2 hne
    · intro V1 V2 hV1o hV1 hV2o hV2 hM; have hF := hsp20 V1 V2 hV1o hV1 hV2o hV2 hM; have hL := hL_cone hV2o hV2; have h2 := hiso2_props hV2o hV2
      have hfan : ∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModIsAnalytic d (h1SymbolCone V2) (fwd' v) := fun d v hv => by
        have hPfa : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d Pu _ hL hPu.1 (hF.2.2.2.1 d v hv)
        rw [show fwd' v = Q0.iso2Inv (Q0.iso2 (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v))) by simp only [fwd', tr', hfwd_def]]; exact (h2.2.1 d _ (h2.2.1 d _ hPfa).1).2
      refine ⟨fun d m1 m2 hm1 hm2 heq => h4re_modEq_trans (hfwd_eq hV1o hV1 hV2o hV2 hM hm1) (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d Pu Pu _ _ hL hPu.1 hPu.1 (hF.2.2.2.1 d m1 hm1) (hF.2.2.2.1 d m2 hm2) (h4re_eqOn_refl _) (hF.1 d m1 m2 hm1 hm2 heq)) (h4re_modEq_symm (hfwd_eq hV1o hV1 hV2o hV2 hM hm2))),
        fun d m1 m2 hm1 hm2 => h4re_modEq_trans (hfwd_eq hV1o hV1 hV2o hV2 hM (h4re_modAdd_an hm1 hm2)) (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d Pu Pu _ _ hL hPu.1 hPu.1 (hF.2.2.2.1 d _ (h4re_modAdd_an hm1 hm2)) (h4re_modAdd_an (hF.2.2.2.1 d m1 hm1) (hF.2.2.2.1 d m2 hm2)) (h4re_eqOn_refl _) (hF.2.1 d m1 m2 hm1 hm2))
          (h4re_modEq_trans ((h4re_M_add hMx) Q0.j _ _ 0 d Pu _ _ hL hPu.1 (hF.2.2.2.1 d m1 hm1) (hF.2.2.2.1 d m2 hm2)) (fun k pt hpt => by simp only [opModAdd]; rw [← hfwd_eq hV1o hV1 hV2o hV2 hM hm1 k pt hpt, ← hfwd_eq hV1o hV1 hV2o hV2 hM hm2 k pt hpt]))),
        fun d c v hv => h4re_modEq_trans (hfwd_eq hV1o hV1 hV2o hV2 hM (h4re_modSmul_an c hv)) (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d Pu Pu _ _ hL hPu.1 hPu.1 (hF.2.2.2.1 d _ (h4re_modSmul_an c hv)) (h4re_modSmul_an c (hF.2.2.2.1 d v hv)) (h4re_eqOn_refl _) (hF.2.2.1 d c v hv))
          (h4re_modEq_trans ((h4re_M_smul hMx) Q0.j _ _ 0 d c Pu _ hL hPu.1 (hF.2.2.2.1 d v hv)) (fun k pt hpt => by simp only [opModSmul]; rw [← hfwd_eq hV1o hV1 hV2o hV2 hM hv k pt hpt]))),
        hfan, fun U1 U2 hL1 hL2 hU2t hM12 m d A v hA hv => ?_⟩
      have hSemi := hF.2.2.2.2 U1 U2 hL1 hL2 hU2t hM12 m d A v hA hv
      have hAv : opModIsAnalytic (m + d) (h1SymbolCone V1) (Obar.modAct 0 Q0.i A v) := h4re_conjModAt0_act hTrans hC2a hO Q0.i U1 _ m d A v hL1 hA hv
      have hU2t' : U2 ⊆ opCompDtgt Obar O J_rev Q0.i (chartSwap Q0.i) := hj ▸ hU2t
      have hM12' : Set.MapsTo (opCompPhaseMap Obar J_rev Q0.i (chartSwap Q0.i)) U2 U1 := hj ▸ hM12
      have hJA : f1ZIsAnalytic m U2 (JOp Q0.i A) := (((h4re_R_op hR) Q0.i).1 U1 U2 hL1.1 hL1.2.1 hL1.2.2.1 hL2.1 hL2.2.1 hU2t' hM12').2.2.2.2.1 m A hA |>.1
      have hPu2 := h4re_unit_mono hL2.1 hL2.2.1 hL2.2.2.1 hPu; have hfv := hF.2.2.2.1 d v hv
      have hJ'eq : f1ZEqOn U2 (JOp' Q0.i A) (g5Ad Pu m (JOp Q0.i A)) := hJ' Q0.i U1 U2 hL1.1 hL1.2.1 hL1.2.2.1 hL2.1 hL2.2.1 hU2t' hM12' m A hA
      have hPJA : f1ZIsAnalytic m U2 (f1ZProd 0 m Pu (JOp Q0.i A)) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hPu2.1 hJA)
      have hAdA : f1ZIsAnalytic m U2 (g5Ad Pu m (JOp Q0.i A)) := h4re_an_cast (add_zero m) (h4re_prod_an hF1 hPJA (h4re_adj_an hF1 hPu2.1))
      have hJ'A : f1ZIsAnalytic m U2 (JOp' Q0.i A) := h4re_an_of_eqOn hAdA (h4re_eqOn_symm hJ'eq)
      have hPfva : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d Pu _ hL2 hPu2.1 hfv
      have hPJA_eq : f1ZEqOn U2 (f1ZProd m 0 (g5Ad Pu m (JOp Q0.i A)) Pu) (f1ZProd 0 m Pu (JOp Q0.i A)) :=
        h4re_eqOn_trans (by simpa only [g5Ad, add_zero] using h4re_prod_assoc hF1 hPJA (h4re_adj_an hF1 hPu2.1) hPu2.1)
          (h4re_eqOn_trans (h4re_prod_congr hL2.1 (h4re_eqOn_refl _) hPu2.2.2.1) (h4re_prod_one_right hF1 hPJA))
      exact h4re_modEq_trans (hfwd_eq hV1o hV1 hV2o hV2 hM hAv)
        (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 (m + d) Pu Pu _ _ hL2 hPu2.1 hPu2.1 (hF.2.2.2.1 (m + d) _ hAv) ((h4re_M_cong hMx) Q0.j _ _ m d _ _ hL2 hJA hfv) (h4re_eqOn_refl _) hSemi)
        (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hMx) Q0.j _ _ 0 m d Pu (JOp Q0.i A) (Q0.forward v) hL2 hPu2.1 hJA hfv))
        (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ m d _ _ _ _ hL2 hPJA (h4re_an_cast (add_zero m) (h4re_prod_an hF1 hAdA hPu2.1)) hfv hfv (h4re_eqOn_symm hPJA_eq) (h4re_modEq_refl _))
        (h4re_modEq_trans ((h4re_M_mul hMx) Q0.j _ _ m 0 d (g5Ad Pu m (JOp Q0.i A)) Pu (Q0.forward v) hL2 hAdA hPu2.1 hfv)
          ((h4re_M_act hMx) Q0.j _ _ m d _ _ _ _ hL2 hAdA hJ'A hPfva (hfan d v hv) (h4re_eqOn_symm hJ'eq) (h4re_modEq_symm (hfwd_eq hV1o hV1 hV2o hV2 hM hv)))))))
    · intro V1 V2 hV1o hV1 hV2o hV2 hM; have hRv := hsp21 V1 V2 hV1o hV1 hV2o hV2 hM; have hL := hL_cone hV2o hV2
      have hPa_an : ∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) w) := fun d w hw => (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d _ _ hL hPau.1 hw
      refine ⟨fun d m1 m2 hm1 hm2 heq => h4re_modEq_trans (hrev_eq hV1o hV1 hV2o hV2 hM hm1) (h4re_modEq_trans (hRv.1 d _ _ (hPa_an d m1 hm1) (hPa_an d m2 hm2) ((h4re_M_act hMx) Q0.j _ _ 0 d _ _ _ _ hL hPau.1 hPau.1 hm1 hm2 (h4re_eqOn_refl _) heq)) (h4re_modEq_symm (hrev_eq hV1o hV1 hV2o hV2 hM hm2))),
        fun d m1 m2 hm1 hm2 => h4re_modEq_trans (hrev_eq hV1o hV1 hV2o hV2 hM (h4re_modAdd_an hm1 hm2)) (h4re_modEq_trans (hRv.1 d _ _ (hPa_an d _ (h4re_modAdd_an hm1 hm2)) (h4re_modAdd_an (hPa_an d m1 hm1) (hPa_an d m2 hm2)) ((h4re_M_add hMx) Q0.j _ _ 0 d _ _ _ hL hPau.1 hm1 hm2))
          (h4re_modEq_trans (hRv.2.1 d _ _ (hPa_an d m1 hm1) (hPa_an d m2 hm2)) (fun k pt hpt => by simp only [opModAdd]; rw [← hrev_eq hV1o hV1 hV2o hV2 hM hm1 k pt hpt, ← hrev_eq hV1o hV1 hV2o hV2 hM hm2 k pt hpt]))),
        fun d c v hv => h4re_modEq_trans (hrev_eq hV1o hV1 hV2o hV2 hM (h4re_modSmul_an c hv)) (h4re_modEq_trans (hRv.1 d _ _ (hPa_an d _ (h4re_modSmul_an c hv)) (h4re_modSmul_an c (hPa_an d v hv)) ((h4re_M_smul hMx) Q0.j _ _ 0 d c _ _ hL hPau.1 hv))
          (h4re_modEq_trans (hRv.2.2.1 d c _ (hPa_an d v hv)) (fun k pt hpt => by simp only [opModSmul]; rw [← hrev_eq hV1o hV1 hV2o hV2 hM hv k pt hpt]))),
        fun d w hw => h4re_an_of_modEq (hRv.2.2.2 d _ (hPa_an d w hw)) (h4re_modEq_symm (hrev_eq hV1o hV1 hV2o hV2 hM hw))⟩
    · intro V1 V2 hV1o hV1 hV2o hV2 hM1 hM2; have hInv := hsp22 V1 V2 hV1o hV1 hV2o hV2 hM1 hM2
      have hF := hsp20 V1 V2 hV1o hV1 hV2o hV2 hM1; have hRv := hsp21 V1 V2 hV1o hV1 hV2o hV2 hM2; have hL := hL_cone hV2o hV2
      refine ⟨fun d v hv => ?_, fun d w hw => ?_⟩
      · have hfv := hF.2.2.2.1 d v hv; have hPfv : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v)) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d Pu _ hL hPu.1 hfv
        have hfan : opModIsAnalytic d (h1SymbolCone V2) (fwd' v) := h4re_an_of_modEq hPfv (h4re_modEq_symm (hfwd_eq hV1o hV1 hV2o hV2 hM1 hv))
        have hPaP : opModEqOn (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) (fwd' v)) (Q0.forward v) :=
          h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d _ _ _ _ hL hPau.1 hPau.1 hfan hPfv (h4re_eqOn_refl _) (hfwd_eq hV1o hV1 hV2o hV2 hM1 hv))
            (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hMx) Q0.j _ _ 0 0 d _ Pu _ hL hPau.1 hPu.1 hfv))
              (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d _ _ _ _ hL (h4re_prod_an hF1 hPau.1 hPu.1) (h4re_one_an (hO.1.1 Q0.j).1 (hO.1.1 Q0.j).2) hfv hfv hPu.2.2.1 (h4re_modEq_refl _)) ((h4re_M_one hMx) Q0.j _ _ d _ hL hfv)))
        exact h4re_modEq_trans (hrev_eq hV1o hV1 hV2o hV2 hM2 hfan) (h4re_modEq_trans (hRv.1 d _ _ ((zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d _ _ hL hPau.1 hfan) hfv hPaP) (hInv.1 d v hv))
      · have hPaw : opModIsAnalytic d (h1SymbolCone V2) (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) w) := (zero_add d) ▸ (h4re_M_cong hMx) Q0.j _ _ 0 d _ _ hL hPau.1 hw
        have hrav : opModIsAnalytic d (h1SymbolCone V1) (rev' w) := h4re_an_of_modEq (hRv.2.2.2 d _ hPaw) (h4re_modEq_symm (hrev_eq hV1o hV1 hV2o hV2 hM2 hw))
        have hFrev : opModEqOn (h1SymbolCone V2) (Q0.forward (rev' w)) (O.modAct (J_rev.base 0) Q0.j (f1ZAdjoint 0 Pu) w) :=
          h4re_modEq_trans (hF.1 d _ _ hrav (hRv.2.2.2 d _ hPaw) (hrev_eq hV1o hV1 hV2o hV2 hM2 hw)) (hInv.2 d _ hPaw)
        exact h4re_modEq_trans (hfwd_eq hV1o hV1 hV2o hV2 hM1 hrav) (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d Pu Pu _ _ hL hPu.1 hPu.1 (hF.2.2.2.1 d _ hrav) hPaw (h4re_eqOn_refl _) hFrev)
          (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hMx) Q0.j _ _ 0 0 d Pu _ _ hL hPu.1 hPau.1 hw))
            (h4re_modEq_trans ((h4re_M_act hMx) Q0.j _ _ 0 d _ _ _ _ hL (h4re_prod_an hF1 hPu.1 hPau.1) (h4re_one_an (hO.1.1 Q0.j).1 (hO.1.1 Q0.j).2) hw hw hPu.2.2.2 (h4re_modEq_refl _)) ((h4re_M_one hMx) Q0.j _ _ d _ hL hw))))
    · intro X_s X_t Q_s Q_t A_s A_t Cs0 Ct0 hs ht hQso hQto hAs hAt
      have hG := hsp25 Cs0 Ct0 hs ht hQso hQto hAs hAt
      refine ⟨hG.1, fun q hq => ⟨(hG.2 q hq).1, (hG.2 q hq).2.1, fun u hu p_s p_t hps hpt ha hb Va Vb hVao hVa hVbo hVb hMab U_s U_t Ls Lt hps' hpt' v hv => ?_⟩⟩
      have hfv := (hsp20 Va Vb hVao (hVa.trans Set.inter_subset_left) hVbo (hVb.trans Set.inter_subset_left) hMab).2.2.2.1 0 v.val v.property
      have hPu_Ut := h4re_unit_mono Lt.1 Lt.2.1 Lt.2.2.1 hPu
      obtain ⟨hw', hq_eq, _⟩ := h4re_rootGerm_unit_eq hMx Lt hPu_Ut.1 hPu_Ut.2.1 p_t hpt' ⟨Q0.forward v.val, hfv⟩
      have hq_eq2 : (Quot.mk (H1RootGermRelV1 (O := O) (x := J_rev.base 0) (i := Q0.j) (p := p_t)) ⟨U_t, h1SymbolCone Vb, Lt, hpt', ⟨fwd' v.val, hv⟩⟩ : H1RootGermV1 O (J_rev.base 0) Q0.j p_t) = Quot.mk _ ⟨U_t, h1SymbolCone Vb, Lt, hpt', ⟨O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v.val), hw'⟩⟩ :=
        Quot.sound ⟨U_t, h1SymbolCone Vb, Lt, hpt', Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, ⟨fwd' v.val, hv⟩, ⟨O.modAct (J_rev.base 0) Q0.j Pu (Q0.forward v.val), hw'⟩,
          h4re_modEq_refl _, h4re_modEq_refl _, Quot.sound (H1SymbolFiberRel.agree (hfwd_eq hVao (hVa.trans Set.inter_subset_left) hVbo (hVb.trans Set.inter_subset_left) hMab v.property))⟩
      rw [hq_eq2.trans hq_eq]; exact (hG.2 q hq).2.2 u hu p_s p_t hps hpt ha hb Va Vb hVao hVa hVbo hVb hMab U_s U_t Ls Lt hps' hpt' v hfv
  let P' : H4FinitePhysicalParentV1 Obar O J_rev (fun i _ => JOp' i) :=
    { i := Q0.i, j := Q0.j, center := Q0.center, center_dom := Q0.center_dom, radius := Q0.radius, source := Q0.source,
      forward := fwd', reverse := rev', angle := Q0.angle, angleInv := Q0.angleInv, lam := Q0.lam, J := Q0.J,
      phi1 := Q0.phi1, phi1Inv := Q0.phi1Inv, phi2 := Q0.phi2, phi2Inv := Q0.phi2Inv, phase := Q0.phase,
      iso1 := Q0.iso1, iso1Inv := Q0.iso1Inv, iso2 := Q0.iso2, iso2Inv := Q0.iso2Inv, transport := tr', transportInv := trInv', spec := hQ0_spec' }
  let R' : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => JOp' i) Cbar C :=
    { P := P', s := R.s, t := R.t, source_index := R.source_index, target_index := R.target_index, source_base := R.source_base, target_base := R.target_base,
      center := R.center, radius := R.radius, positive_radius := R.positive_radius, in_parent := R.in_parent, in_target := R.in_target, in_source := R.in_source }
  exact ⟨R', rfl, rfl, rfl, fun hSlit => (h4re_slit_mark_gauge_iff hO hR hP R' hj).mp hSlit⟩

private lemma h4re_gc_dtgt (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hInvSrc : ∀ i y, y ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap i) → AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, y)) i →
      atlasCoord (conjOpTuple O).phiY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, y)) i ∈ (conjCalibratedAffineHom J_aff).Vsrc i) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    ∀ i, IsOpen (opCompDtgt Obar O J_rev i (chartSwap i)) ∧ f1IsConic (opCompDtgt Obar O J_rev i (chartSwap i)) ∧
      ContinuousOn (opCompPhaseMap Obar J_rev i (chartSwap i)) (opCompDtgt Obar O J_rev i (chartSwap i)) ∧
      Set.InjOn (opCompPhaseMap Obar J_rev i (chartSwap i)) (opCompDtgt Obar O J_rev i (chartSwap i)) := by
  intro Obar J_rev i
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1
  have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hDg := h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR.1.2.1 i (chartSwap i)
  have hDtgt_eq : opCompDtgt Obar O J_rev i (chartSwap i) = h4re_Dgood Obar O J_rev i (chartSwap i) :=
    Set.Subset.antisymm (fun q hq => ⟨hq, hInvSrc i (f1PhaseToContact q) hq.2.1 hq.2.2.1⟩) (fun _ h => h.1)
  refine ⟨hDtgt_eq ▸ hDg.1, hDtgt_eq ▸ hDg.2.1, hDtgt_eq ▸ hDg.2.2.1, fun q1 hq1 q2 hq2 heq => ?_⟩
  have hg1 := hDg.2.2.2.1 q1 (hDtgt_eq ▸ hq1); have hg2 := hDg.2.2.2.1 q2 (hDtgt_eq ▸ hq2)
  have hq1_0 : q1.2 0 ≠ 0 := ((h4re_O_p0 hO) (chartSwap i)).1 hq1.1; have hq2_0 : q2.2 0 ≠ 0 := ((h4re_O_p0 hO) (chartSwap i)).1 hq2.1
  have ht1 : J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q1)) i) * q1.2 0 ≠ 0 := mul_ne_zero hg1.2.2 hq1_0
  have ht2 : J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q2)) i) * q2.2 0 ≠ 0 := mul_ne_zero hg2.2.2 hq2_0
  have hy : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q1)) i = atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q2)) i := by
    have hc := congrArg f1PhaseToContact heq; dsimp only [opCompPhaseMap] at hc
    rwa [h4re_f1PhaseToContact_contactToPhase _ ht1, h4re_f1PhaseToContact_contactToPhase _ ht2] at hc
  have hy' : f1PhaseToContact q1 = f1PhaseToContact q2 := by
    have h1 : atlasCoord O.phiY (J_rev.f (i, atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q1)) i)) (chartSwap i) = f1PhaseToContact q1 := hg1.2.1
    have h2 : atlasCoord O.phiY (J_rev.f (i, atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q2)) i)) (chartSwap i) = f1PhaseToContact q2 := hg2.2.1
    rw [← h1, ← h2, hy]
  have ht : q1.2 0 = q2.2 0 := by
    have h0 := congrArg (fun x : F1PhasePt => x.2 0) heq; dsimp only [opCompPhaseMap, f1ContactToPhase] at h0; rw [hy] at h0
    exact mul_left_cancel₀ hg2.2.2 h0
  rw [← h4re_f1ContactToPhase_phaseToContact hq1_0, ← h4re_f1ContactToPhase_phaseToContact hq2_0, hy', ht]

private lemma h4re_gc_zu_tu (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i)) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    (∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i))) ∧
    (∀ i j, g5IsNormalizedUnitary (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j))))) := by
  intro Obar J_rev; have hswap := hR.2.1; refine ⟨fun i => ?_, fun i j => ?_⟩
  · have hZ := (h4re_R_op hR) i; have hsq_o := hZ.2.1.2.1; have hsq_c := hZ.2.1.2.2.1
    have hPc := h4re_unit_mono hsq_o hsq_c (fun _ h => (interior_subset h).1.1) (by simpa only [hswap i] using hP (chartSwap i))
    have hM_sq : Set.MapsTo (opCompPhaseMap Obar J_rev (chartSwap i) (chartSwap (chartSwap i))) (opRealDsqV2 O J_aff chartSwap i) (Obar.UOp (chartSwap i)) := fun q hq => by rw [hswap i]; exact (interior_subset hq).2.1.1
    have hJc : f1IsLocalOpMap (Obar.UOp (chartSwap i)) (opRealDsqV2 O J_aff chartSwap i) (JOp (chartSwap i)) (fun f q => f (opCompPhaseMap Obar J_rev (chartSwap i) i q)) := by
      simpa only [hswap i] using ((h4re_R_op hR) (chartSwap i)).1 (Obar.UOp (chartSwap i)) _ (h4re_conjPhase_open (hO.1.1 (chartSwap i)).1) (h4re_conjPhase_conic (hO.1.1 (chartSwap i)).2) Subset.rfl hsq_o hsq_c (fun _ h => by simpa only [hswap i] using (interior_subset h).1) hM_sq
    exact h4re_unit_prod hF1 (h4re_unit_prod hF1 hPc (h4re_unit_map hF1 hJc (fun _ h => (interior_subset h).2.1.1) (hTrans.1.1 _ _ (hP i)))) ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1⟩
  · have hT := (h4re_R_ov hR) i j; have hDo := hT.1.2.1; have hDc := hT.1.2.2.1; have hPi := h4re_unit_mono hDo hDc (fun _ h => ((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 h.1) (hP i)
    have hM' : Set.MapsTo (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j))) (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (O.UOp (chartSwap j)) := fun _ h => ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.2 (((h4re_O_symp hO) (chartSwap i) (chartSwap j)).2 h.1)
    have hphi := hO.2.1 (chartSwap i) (chartSwap j) (O.UOp (chartSwap j)) _ (hO.1.1 (chartSwap j)).1 (hO.1.1 (chartSwap j)).2 Subset.rfl hDo hDc (fun _ h => h.1) hM'
    exact h4re_unit_prod hF1 (h4re_unit_prod hF1 hPi ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩) (h4re_unit_adj hF1 (h4re_unit_map hF1 hphi hM' (hP j)))

private lemma h4re_gc_comm_pair (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hInvSrc : ∀ i y, y ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap i) → AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, y)) i →
      atlasCoord (conjOpTuple O).phiY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, y)) i ∈ (conjCalibratedAffineHom J_aff).Vsrc i) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    ∀ (i b : ι) (q : F1PhasePt), q ∈ O.OOp (chartSwap i) (chartSwap b) → f1PhaseToContact q ∈ J_rev.Vtgt (chartSwap i) →
      O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q) ∈ J_rev.Vtgt (chartSwap b) → AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i →
      AtlasInChart Obar.OY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b →
      opCompPhaseMap Obar J_rev i (chartSwap i) q ∈ Obar.OOp i b →
      opCompPhaseMap Obar J_rev b (chartSwap b) (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q) =
        f1ContactSymplect (Obar.phiY i b) (Obar.cY i b) (opCompPhaseMap Obar J_rev i (chartSwap i) q) := by
  intro Obar J_rev i b q hqib hy1 hy2 hIn1 hIn2 hOib
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1
  have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hDg := h4re_Dgood_props hC2a hAt1 hAt2 (h4re_conj_darboux hO) (h4re_O_darboux hO) (fun k => ⟨h4re_conjPhase_open (hO.1.1 k).1, h4re_conjPhase_conic (hO.1.1 k).2⟩) (fun k => ⟨(hO.1.1 k).1, (hO.1.1 k).2, ((h4re_O_p0 hO) k).1⟩) hR.1.2.1 i (chartSwap i)
  have hq0 : q.2 0 ≠ 0 := ((h4re_O_p0 hO) (chartSwap i)).1 (((h4re_O_OOp hO) (chartSwap i) (chartSwap b)).2.2 hqib)
  have hci_ne : O.cY (chartSwap i) (chartSwap b) (f1PhaseToContact q) ≠ 0 := (h4re_c_inv (h4re_calObj hO) (j := chartSwap b) (y2 := O.phiY (chartSwap i) (chartSwap b) _) ⟨((h4re_O_symp hO) (chartSwap i) (chartSwap b)).1 hqib, rfl⟩).2.1
  have hq'_c : f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q) = O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q) := h4re_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hci_ne) hq0)
  have hy1V := hInvSrc i _ hy1 hIn1; have hy2V := hInvSrc b _ hy2 hIn2
  have hsame_t : AtlasSame O.OY O.phiY (chartSwap i, f1PhaseToContact q) (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q)) := ⟨((h4re_O_symp hO) (chartSwap i) (chartSwap b)).1 hqib, rfl⟩
  have hsame_s : AtlasSame Obar.OY Obar.phiY (i, atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) (b, atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b) :=
    h4re_atlasSame_trans hAt1 (h4re_atlasSame_symm hAt1 (h4re_atlasSame_chart hIn1)) (h4re_atlasSame_trans hAt1 ((h4re_R_fInv hR) _ _ hy1 hy2 hsame_t) (h4re_atlasSame_chart hIn2))
  have hfwd1 := hDg.2.2.2.1 q ⟨⟨((h4re_O_OOp hO) (chartSwap i) (chartSwap b)).2.2 hqib, hy1, hIn1, ((h4re_O_OOp hO) i b).2.2 hOib⟩, hy1V⟩
  have hfwd2_in : AtlasInChart O.OY (J_rev.f (b, atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b)) (chartSwap b) := by
    set y2 := atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b
    have hy2U : y2 ∈ Obar.UY b := (hR.1.2.1.2.2.2.1.1 b).2 hy2V
    have hIn_b : AtlasInChart Obar.OY (b, y2) b := by rw [AtlasInChart, (hAt1.2.2.1 b).1]; exact hy2U
    have hc2 : atlasCoord Obar.phiY (b, y2) b = y2 := (hAt1.2.2.1 b).2 y2 hy2U
    have hmaps : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (b, y2) (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q)) :=
      (h4re_R_ofInv hR) _ _ ⟨(chartSwap b, _), h4re_atlasSame_refl hAt2 (((h4re_R_Vtgt hR) (chartSwap b)).2 hy2), hy2, h4re_atlasSame_chart hIn2⟩
    have hc := h4re_atlasMapsTo_coord hAt1 hAt2 (h4re_R_f hR) hIn_b (hc2.symm ▸ hy2V) (by rw [AtlasInChart, (hAt2.2.2.1 (chartSwap b)).1]; exact ((h4re_R_Vtgt hR) (chartSwap b)).2 hy2) hmaps
    exact hc2 ▸ hc.1
  have huc := ((h4re_R_uc hR) i b (chartSwap i) (chartSwap b) _ _ hy1V hy2V hsame_s hfwd1.1 hfwd2_in).1
  have hObar_ci_ne := (h4re_c_inv ((h4re_G5d_conjObj hG5d) Lam ι O hO).1 (j := b) (y2 := Obar.phiY i b _) ⟨hsame_s.1, rfl⟩).2.1
  have h1_c : f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) q) = atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i :=
    h4re_f1PhaseToContact_contactToPhase (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) (mul_ne_zero hfwd1.2.2 hq0)
  have hf1_eq : atlasCoord O.phiY (J_rev.f (i, atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i)) (chartSwap i) = f1PhaseToContact q := hfwd1.2.1
  have huc' : J_rev.unit b (chartSwap b) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b) * Obar.cY i b (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) =
      J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) * O.cY (chartSwap i) (chartSwap b) (f1PhaseToContact q) := by
    have huc1 : J_rev.unit b (chartSwap b) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b) * Obar.cY i b (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) =
        O.cY (chartSwap i) (chartSwap b) (atlasCoord O.phiY (J_rev.f (i, atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i)) (chartSwap i)) * J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) := huc
    rw [hf1_eq, mul_comm (O.cY _ _ _)] at huc1; exact huc1
  have hmul := h4re_mul_inv_eq hci_ne hObar_ci_ne huc'
  have hscal : J_rev.unit b (chartSwap b) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b) * ((O.cY (chartSwap i) (chartSwap b) (f1PhaseToContact q))⁻¹ * q.2 0) =
      (Obar.cY i b (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i))⁻¹ * (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) * q.2 0) := by
    rw [← mul_assoc, hmul, mul_assoc, mul_left_comm]; rfl
  have hys : atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b = Obar.phiY i b (atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i) := hsame_s.2.symm
  change f1ContactToPhase (atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q))) b)
    (J_rev.unit b (chartSwap b) (atlasCoord Obar.phiY (J_rev.fInv (chartSwap b, f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q))) b) * (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q).2 0) =
    f1ContactToPhase (Obar.phiY i b (f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) q)))
    ((Obar.cY i b (f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) q)))⁻¹ * (opCompPhaseMap Obar J_rev i (chartSwap i) q).2 0)
  rw [h1_c, hq'_c]
  exact h4re_contactToPhase_eq hys hscal

private lemma h4re_gc_op_sq (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hJ'sh : ∀ i, f1IsSheafLocalOpMap ((conjOpTuple O).UOp i) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) (JOp' i) (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)))
    (hJ' : ∀ i Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i A) (g5Ad (P i) m (JOp i A)))
    (hDtgt : ∀ i, IsOpen (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧ f1IsConic (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      ContinuousOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      Set.InjOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)))
    (hZ'_u : ∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i))) (i : ι) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    let ZOp' : ι → F1ZSym := fun k => f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap k)) (JOp (chartSwap k) (f1ZConj (P k)))) (ZOp k)
    f1IsSheafLocalOpMap (Obar.UOp i) (opCompDtgt Obar O J_rev i (chartSwap i)) (JOp' i) (opCompPhaseMap Obar J_rev i (chartSwap i)) ∧
    f1ZIsAnalytic 0 (opRealDsqV2 O J_aff chartSwap i) (ZOp' i) ∧ f1FirstUnitClass (opRealDsqV2 O J_aff chartSwap i) (ZOp' i) ∧
    f1ZEqOn (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (f1ZAdjoint 0 (ZOp' i)) (ZOp' i)) f1ZOne ∧
    f1ZEqOn (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (ZOp' i) (f1ZAdjoint 0 (ZOp' i))) f1ZOne ∧
    (∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O.UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opRealDsqV2 O J_aff chartSwap i → Vt ⊆ Vs →
      ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' (chartSwap i) (f1ZConj (JOp' i (f1ZConj A)))) (g5Ad (ZOp' i) m A)) ∧
    f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp' i (f1ZConj (ZOp' i))) (ZOp' (chartSwap i)) := by
  intro Obar J_rev ZOp'; have hswap := hR.2.1; have hZu := hZ'_u i
  refine ⟨hJ'sh i, hZu.1, hZu.2.1, hZu.2.2.1, hZu.2.2.2, fun Vs Vt hVso hVsc hVss hVto hVtc hVts hVtVs m A hA => ?_, ?_⟩
  · let W_mid : Set F1PhasePt := opCompDtgt Obar O J_rev i (chartSwap i) ∩ (opCompPhaseMap Obar J_rev i (chartSwap i)) ⁻¹' (f1ConjPhaseSet Vs)
    have hWmo : IsOpen W_mid := (hDtgt i).2.2.1.isOpen_inter_preimage (hDtgt i).1 (h4re_conjPhase_open hVso)
    have hWmc : f1IsConic W_mid := fun q hq c hc => ⟨(hDtgt i).2.1 q hq.1 c hc, by rw [Set.mem_preimage, h4re_opCompPhaseMap_smul _ _ _ _ q hc]; exact h4re_conjPhase_conic hVsc _ hq.2 c hc⟩
    have hM_mid : Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) W_mid (f1ConjPhaseSet Vs) := fun _ h => h.2
    have hVt_M : Set.MapsTo (opCompPhaseMap Obar J_rev (chartSwap i) i) Vt (f1ConjPhaseSet W_mid) := fun q hq =>
      ⟨(interior_subset (hVts hq)).2.1, by change opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec _, conjVec _) ∈ f1ConjPhaseSet Vs; rw [(interior_subset (hVts hq)).2.2]; exact by simpa only [f1ConjPhaseSet, Set.mem_ofPred_eq, h4re_conjVec_invol] using hVtVs hq⟩
    have hAbar := hC2a.2.1.1 m Vs A hA
    have hJ1A := (((h4re_R_op hR) i).1 (f1ConjPhaseSet Vs) W_mid (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc) (fun _ h => hVss h) hWmo hWmc (fun _ h => h.1) hM_mid).2.2.2.2.1 m _ hAbar |>.1
    have hJ'A := ((hJ'sh i) (f1ConjPhaseSet Vs) W_mid (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc) (fun _ h => hVss h) hWmo hWmc (fun _ h => h.1) hM_mid).2.2.2.2.1 m _ hAbar |>.1
    have hs1 := hJ' i (f1ConjPhaseSet Vs) W_mid (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc) (fun _ h => hVss h) hWmo hWmc (fun _ h => h.1) hM_mid m _ hAbar
    have hP_mid := h4re_an_mono hWmo hWmc (fun _ h => h.1.1) (hP i).1
    have hs2 := h4re_eqOn_trans (h4re_f1ZConj_eqOn hs1) (hTrans.1.2.1 W_mid m (P i) _ hP_mid hJ1A)
    have hs3 := hJ' (chartSwap i) (f1ConjPhaseSet W_mid) Vt (h4re_conjPhase_open hWmo) (h4re_conjPhase_conic hWmc) (fun _ h => h.1.1) hVto hVtc (fun _ h => by simpa only [hswap i] using (interior_subset (hVts h)).1) (by simpa only [hswap i] using hVt_M) m _ (hC2a.2.1.1 m W_mid _ hJ'A)
    have hJc_Vt : f1IsLocalOpMap (f1ConjPhaseSet W_mid) Vt (JOp (chartSwap i)) (fun f q => f (opCompPhaseMap Obar J_rev (chartSwap i) i q)) := by
      simpa only [hswap i] using ((h4re_R_op hR) (chartSwap i)).1 (f1ConjPhaseSet W_mid) Vt (h4re_conjPhase_open hWmo) (h4re_conjPhase_conic hWmc) (fun _ h => h.1.1) hVto hVtc (fun _ h => by simpa only [hswap i] using (interior_subset (hVts h)).1) (by simpa only [hswap i] using hVt_M)
    have hRsq := ((h4re_R_op hR) i).2.2.2.2.2.1 Vs Vt hVso hVsc hVss hVto hVtc hVts hVtVs m A hA
    have hs4 := h4re_eqOn_trans (hJc_Vt.1 _ _ hs2) (h4re_eqOn_trans (h4re_g5Ad_map hF1 hJc_Vt (hC2a.2.1.1 0 W_mid _ hP_mid) (hC2a.2.1.1 m W_mid _ hJ1A)) (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) hRsq) (h4re_eqOn_refl _)))
    have hA_Vt := h4re_an_mono hVto hVtc hVtVs hA; have hPc_Vt := h4re_an_mono hVto hVtc (fun _ h => (interior_subset (hVts h)).1.1) (by simpa only [hswap i] using (hP (chartSwap i)).1)
    have hZ1_Vt := h4re_an_mono hVto hVtc hVts ((h4re_R_op hR) i).2.1
    have hJP_Vt : f1ZIsAnalytic 0 Vt (JOp (chartSwap i) (f1ZConj (P i))) := (hJc_Vt.2.2.2.2.1 0 _ (hC2a.2.1.1 0 W_mid _ hP_mid)).1
    have hAdZ1 : f1ZIsAnalytic m Vt (g5Ad (ZOp i) m A) := h4re_an_cast (add_zero m) (h4re_prod_an hF1 (h4re_an_cast (zero_add m) (h4re_prod_an hF1 hZ1_Vt hA_Vt)) (h4re_adj_an hF1 hZ1_Vt))
    exact h4re_eqOn_trans hs3 (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) hs4) (h4re_eqOn_refl _)) (h4re_eqOn_trans (h4re_g5Ad_comp hF1 hPc_Vt hJP_Vt hAdZ1) (h4re_g5Ad_comp hF1 (h4re_prod_an hF1 hPc_Vt hJP_Vt) hZ1_Vt hA_Vt)))
  · have hDsq_c := hZ'_u (chartSwap i); have hDo := hDsq_c.1.2.1; have hDc := hDsq_c.1.2.2.1
    have hDsq_o := hZu.1.2.1; have hDsq_co := hZu.1.2.2.1
    have hMaps_sq : Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap i)) := fun q hq => by
      let N : Set F1PhasePt := opCompDtgt Obar O J_rev (chartSwap i) i ∩ (opCompPhaseMap Obar J_rev (chartSwap i) i) ⁻¹' (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap (chartSwap i)))
      have hNo : IsOpen N := by simpa only [hswap i] using (hDtgt (chartSwap i)).2.2.1.isOpen_inter_preimage (hDtgt (chartSwap i)).1 (h4re_conjPhase_open hDo)
      have hq1_mem : (conjVec (opCompPhaseMap Obar J_rev i (chartSwap i) q).1, conjVec (opCompPhaseMap Obar J_rev i (chartSwap i) q).2) ∈ N := by
        have h21 := (interior_subset hq).2.1; dsimp only at h21; rw [hswap i] at h21
        refine ⟨h21, ?_⟩
        change opCompPhaseMap Obar J_rev (chartSwap i) i (conjVec _, conjVec _) ∈ f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap (chartSwap i))
        have hinv := (interior_subset hq).2.2; rw [hswap i] at hinv; rw [hinv]; exact by simpa only [f1ConjPhaseSet, Set.mem_ofPred_eq, h4re_conjVec_invol] using hq
      refine interior_maximal (fun x hx => ?_) hNo hq1_mem
      have hx1 := hx.2; have hx1_s := interior_subset hx1; rw [hswap i] at hx1_s
      refine ⟨hx.1, hx1_s.1, ?_⟩
      have hz_in : (conjVec (opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).1, conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).2)).1,
          conjVec (opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).1, conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).2)).2) ∈ opCompDtgt Obar O J_rev (chartSwap i) i := by
        have h := hx1_s.2.1; dsimp only at h; rw [hswap i] at h; exact h
      have hinj : Set.InjOn (opCompPhaseMap Obar J_rev (chartSwap i) i) (opCompDtgt Obar O J_rev (chartSwap i) i) := by simpa only [hswap i] using (hDtgt (chartSwap i)).2.2.2
      have hxeq : (conjVec (opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).1, conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).2)).1,
          conjVec (opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).1, conjVec (opCompPhaseMap Obar J_rev (chartSwap i) i x).2)).2) = x :=
        hinj hz_in hx.1 (by rw [hx1_s.2.2, h4re_conjVec_invol, h4re_conjVec_invol])
      have hconj := congrArg (fun p : F1PhasePt => (conjVec p.1, conjVec p.2)) hxeq
      simpa only [h4re_conjVec_invol] using hconj
    have hJi : f1IsLocalOpMap (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap i)) (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp i) (fun f q => f (opCompPhaseMap Obar J_rev i (chartSwap i) q)) :=
      ((h4re_R_op hR) i).1 _ _ (h4re_conjPhase_open hDsq_o) (h4re_conjPhase_conic hDsq_co) (fun _ h => (interior_subset h).1.1) hDo hDc (fun _ h => by simpa only [hswap i] using (interior_subset h).1) hMaps_sq
    have hJ'Z := hJ' i (f1ConjPhaseSet (opRealDsqV2 O J_aff chartSwap i)) (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (h4re_conjPhase_open hDsq_o) (h4re_conjPhase_conic hDsq_co) (fun _ h => (interior_subset h).1.1) hDo hDc (fun _ h => by simpa only [hswap i] using (interior_subset h).1) hMaps_sq 0 _ (hC2a.2.1.1 0 _ _ hZu.1)
    have hPc_sq := h4re_an_mono hDsq_o hDsq_co (fun _ h => (interior_subset h).1.1) (by simpa only [hswap i] using (hP (chartSwap i)).1)
    have hJc_sq : f1IsLocalOpMap (Obar.UOp (chartSwap i)) (opRealDsqV2 O J_aff chartSwap i) (JOp (chartSwap i)) (fun f q => f (opCompPhaseMap Obar J_rev (chartSwap i) i q)) := by
      simpa only [hswap i] using ((h4re_R_op hR) (chartSwap i)).1 (Obar.UOp (chartSwap i)) _ (h4re_conjPhase_open (hO.1.1 (chartSwap i)).1) (h4re_conjPhase_conic (hO.1.1 (chartSwap i)).2) Subset.rfl hDsq_o hDsq_co (fun _ h => by simpa only [hswap i] using (interior_subset h).1) (fun _ h => by rw [hswap i]; exact (interior_subset h).2.1.1)
    have hJP_sq : f1ZIsAnalytic 0 (opRealDsqV2 O J_aff chartSwap i) (JOp (chartSwap i) (f1ZConj (P i))) := (hJc_sq.2.2.2.2.1 0 _ (hC2a.2.1.1 0 _ _ (hP i).1)).1
    have hZ1_sq := ((h4re_R_op hR) i).2.1
    have hCZ := h4re_eqOn_trans (hC2a.2.1.2.2.1 _ 0 0 _ _ (h4re_prod_an hF1 hPc_sq hJP_sq) hZ1_sq) (h4re_prod_congr (h4re_conjPhase_open hDsq_o) (hC2a.2.1.2.2.1 _ 0 0 _ _ hPc_sq hJP_sq) (h4re_eqOn_refl _))
    have hJZ := h4re_eqOn_trans (hJi.1 _ _ hCZ) (h4re_eqOn_trans (hJi.2.2.2.2.2.1 0 0 _ _ (h4re_prod_an hF1 (hC2a.2.1.1 0 _ _ hPc_sq) (hC2a.2.1.1 0 _ _ hJP_sq)) (hC2a.2.1.1 0 _ _ hZ1_sq))
      (h4re_prod_congr hDo (hJi.2.2.2.2.2.1 0 0 _ _ (hC2a.2.1.1 0 _ _ hPc_sq) (hC2a.2.1.1 0 _ _ hJP_sq)) (h4re_eqOn_refl _)))
    have hMid : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp i (f1ZConj (JOp (chartSwap i) (f1ZConj (P i))))) (g5Ad (ZOp (chartSwap i)) 0 (P i)) := by
      simpa only [g5Ad, hswap i] using ((h4re_R_op hR) (chartSwap i)).2.2.2.2.2.1 (O.UOp (chartSwap i)) _ (hO.1.1 (chartSwap i)).1 (hO.1.1 (chartSwap i)).2 Subset.rfl hDo hDc Subset.rfl (fun _ h => by simpa only [hswap i] using (interior_subset h).1.1) 0 (P i) (hP i).1
    have hCoh : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i)) := ((h4re_R_op hR) i).2.2.2.2.2.2
    have hPi_u := h4re_unit_mono hDo hDc (fun _ h => by simpa only [hswap i] using (interior_subset h).1.1) (hP i)
    have hZci_u : g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (ZOp (chartSwap i)) :=
      ⟨((h4re_R_op hR) (chartSwap i)).2.1, ((h4re_R_op hR) (chartSwap i)).2.2.1, ((h4re_R_op hR) (chartSwap i)).2.2.2.1, ((h4re_R_op hR) (chartSwap i)).2.2.2.2.1⟩
    have hJ_Pc := (hJi.2.2.2.2.1 0 _ (hC2a.2.1.1 0 _ _ hPc_sq)).1
    have hZ_mid : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (f1ZProd 0 0 (g5Ad (ZOp (chartSwap i)) 0 (P i)) (ZOp (chartSwap i))) (f1ZProd 0 0 (ZOp (chartSwap i)) (P i)) :=
      h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hZci_u.1 hPi_u.1) (h4re_adj_an hF1 hZci_u.1) hZci_u.1)
        (h4re_eqOn_trans (h4re_prod_congr hDo (h4re_eqOn_refl _) hZci_u.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hZci_u.1 hPi_u.1)))
    have hJZ' : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (JOp i (f1ZConj (ZOp' i))) (f1ZProd 0 0 (f1ZProd 0 0 (JOp i (f1ZConj (P (chartSwap i)))) (ZOp (chartSwap i))) (P i)) :=
      h4re_eqOn_trans hJZ (h4re_eqOn_trans (h4re_prod_congr hDo (h4re_prod_congr hDo (h4re_eqOn_refl _) hMid) hCoh)
        (h4re_eqOn_trans (h4re_prod_assoc hF1 hJ_Pc (h4re_prod_an hF1 (h4re_prod_an hF1 hZci_u.1 hPi_u.1) (h4re_adj_an hF1 hZci_u.1)) hZci_u.1)
          (h4re_eqOn_trans (h4re_prod_congr hDo (h4re_eqOn_refl _) hZ_mid) (h4re_eqOn_symm (h4re_prod_assoc hF1 hJ_Pc hZci_u.1 hPi_u.1)))))
    have hEnd : f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i)) (g5Ad (P i) 0 (f1ZProd 0 0 (f1ZProd 0 0 (JOp i (f1ZConj (P (chartSwap i)))) (ZOp (chartSwap i))) (P i)))
        (f1ZProd 0 0 (f1ZProd 0 0 (P i) (JOp i (f1ZConj (P (chartSwap i))))) (ZOp (chartSwap i))) :=
      h4re_eqOn_trans (h4re_prod_assoc hF1 hPi_u.1 (h4re_prod_an hF1 hJ_Pc hZci_u.1) hPi_u.1 |> fun h1 => h4re_eqOn_trans (h4re_prod_congr hDo (h4re_eqOn_symm h1) (h4re_eqOn_refl _))
        (h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hPi_u.1 (h4re_prod_an hF1 hJ_Pc hZci_u.1)) hPi_u.1 (h4re_adj_an hF1 hPi_u.1))
          (h4re_eqOn_trans (h4re_prod_congr hDo (h4re_eqOn_refl _) hPi_u.2.2.2) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hPi_u.1 (h4re_prod_an hF1 hJ_Pc hZci_u.1))))))
        (h4re_eqOn_symm (h4re_prod_assoc hF1 hPi_u.1 hJ_Pc hZci_u.1))
    exact h4re_eqOn_trans hJ'Z (h4re_eqOn_trans (h4re_prod_congr hDo (h4re_prod_congr hDo (h4re_eqOn_refl _) hJZ') (h4re_eqOn_refl _)) (by simpa only [ZOp', g5Ad, hswap i] using hEnd))

private lemma h4re_gc_op_ov (hF1 : T_f_1_local_model_and_finite_descent_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hJ' : ∀ i Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i A) (g5Ad (P i) m (JOp i A)))
    (hT'_u : ∀ i j, g5IsNormalizedUnitary (opCompDov (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i j (chartSwap i) (chartSwap j)) (f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)))))
    (hComm : ∀ (i b : ι) (q : F1PhasePt), q ∈ O.OOp (chartSwap i) (chartSwap b) → f1PhaseToContact q ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap i) →
      O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q) ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap b) → AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, f1PhaseToContact q)) i →
      AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b →
      opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i) q ∈ (conjOpTuple O).OOp i b →
      opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) b (chartSwap b) (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q) =
        f1ContactSymplect ((conjOpTuple O).phiY i b) ((conjOpTuple O).cY i b) (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i) q)) (i j : ι) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    let TOp' : ι → ι → F1ZSym := fun a b => f1ZProd 0 0 (f1ZProd 0 0 (P a) (TOp a b)) (f1ZAdjoint 0 (O.phiOp (chartSwap a) (chartSwap b) (P b)))
    f1ZIsAnalytic 0 (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp' i j) ∧
    f1FirstUnitClass (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp' i j) ∧
    f1ZEqOn (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (f1ZProd 0 0 (f1ZAdjoint 0 (TOp' i j)) (TOp' i j)) f1ZOne ∧
    f1ZEqOn (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (f1ZProd 0 0 (TOp' i j) (f1ZAdjoint 0 (TOp' i j))) f1ZOne ∧
    (∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ Obar.UOp j → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j) →
      Set.MapsTo (fun q => opCompPhaseMap Obar J_rev j (chartSwap j) (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q)) Vt Vs →
      ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i (Obar.phiOp i j A)) (g5Ad (TOp' i j) m (O.phiOp (chartSwap i) (chartSwap j) (JOp' j A)))) := by
  intro Obar J_rev TOp'; have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1; have hTu := hT'_u i j
  refine ⟨hTu.1, hTu.2.1, hTu.2.2.1, hTu.2.2.2, fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM_ov m A hA => ?_⟩
  let W_i : Set F1PhasePt := Obar.OOp i j ∩ (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j)) ⁻¹' Vs
  have hWio : IsOpen W_i := (h4re_symp_cont (O := Obar) ((h4re_G5d_conjObj hG5d) Lam ι O hO).1 (fun a b => ⟨fun q hq h0 => ((h4re_O_p0 hO) a).1 (((h4re_O_OOp hO) a b).2.2 hq) (by simpa only [conjVec, star_zero] using congrArg star h0), fun q hq => by
    have h0 := ((h4re_O_symp hO) a b).1 hq
    exact by simpa only [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, Set.mem_preimage, h4re_f1PhaseToContact_conj] using h0⟩) i j).isOpen_inter_preimage (h4re_conjPhase_open ((h4re_O_OOp hO) i j).1) hVso
  have hWic : f1IsConic W_i := fun q hq c hc => ⟨h4re_conjPhase_conic ((h4re_O_OOp hO) i j).2.1 q hq.1 c hc, by rw [Set.mem_preimage, h4re_f1ContactSymplect_smul _ _ q hc]; exact hVsc _ hq.2 c hc⟩
  have hVt_Wi : Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) Vt W_i := fun q hq =>
    have hd := hVts hq
    ⟨hd.2.2.2.2.2.1, by change f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) (opCompPhaseMap Obar J_rev i (chartSwap i) q) ∈ Vs; rw [← hComm i j q hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1]; exact hM_ov hq⟩
  let W_j : Set F1PhasePt := O.OOp (chartSwap j) (chartSwap i) ∩ (f1ContactSymplect (O.phiY (chartSwap j) (chartSwap i)) (O.cY (chartSwap j) (chartSwap i))) ⁻¹' Vt
  have hWjo : IsOpen W_j := (h4re_symp_cont (h4re_calObj hO) (fun a b => ⟨((h4re_O_OOp hO) a b).2.2.trans ((h4re_O_p0 hO) a).1, ((h4re_O_symp hO) a b).1⟩) (chartSwap j) (chartSwap i)).isOpen_inter_preimage ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).1 hVto
  have hWjc : f1IsConic W_j := fun q hq c hc => ⟨((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.1 q hq.1 c hc, by rw [Set.mem_preimage, h4re_f1ContactSymplect_smul _ _ q hc]; exact hVtc _ hq.2 c hc⟩
  have hsymp_inv : ∀ a b, ∀ q ∈ O.OOp a b, f1ContactSymplect (O.phiY b a) (O.cY b a) (f1ContactSymplect (O.phiY a b) (O.cY a b) q) = q := fun a b q hq => by
    have hq0 : q.2 0 ≠ 0 := ((h4re_O_p0 hO) a).1 (((h4re_O_OOp hO) a b).2.2 hq)
    have hc := h4re_c_inv (h4re_calObj hO) (j := b) (y2 := O.phiY a b _) ⟨((h4re_O_symp hO) a b).1 hq, rfl⟩
    have hqc : f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q) = O.phiY a b (f1PhaseToContact q) := h4re_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc.2.1) hq0)
    have hc1 : O.cY b a (O.phiY a b (f1PhaseToContact q)) * O.cY a b (f1PhaseToContact q) = 1 := hc.1
    have hmul : (O.cY b a (O.phiY a b (f1PhaseToContact q)))⁻¹ * ((O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by rw [← mul_assoc, ← mul_inv, hc1, inv_one, one_mul]
    change f1ContactToPhase (O.phiY b a (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q))) ((O.cY b a (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))⁻¹ * (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0) = q
    rw [hqc, hAt2.2.2.2.2.2.1 a b _ (((h4re_O_symp hO) a b).1 hq)]
    change f1ContactToPhase (f1PhaseToContact q) ((O.cY b a (O.phiY a b (f1PhaseToContact q)))⁻¹ * ((O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0)) = q
    rw [hmul]; exact h4re_f1ContactToPhase_phaseToContact hq0
  have hWj_dtgt : W_j ⊆ opCompDtgt Obar O J_rev j (chartSwap j) := fun q hq => by
    have hqt := hVts hq.2; have hinv := hsymp_inv (chartSwap j) (chartSwap i) q hq.1; have hq0 : q.2 0 ≠ 0 := ((h4re_O_p0 hO) (chartSwap j)).1 (((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.2 hq.1)
    have hc := h4re_c_inv (h4re_calObj hO) (j := chartSwap i) (y2 := O.phiY (chartSwap j) (chartSwap i) _) ⟨((h4re_O_symp hO) (chartSwap j) (chartSwap i)).1 hq.1, rfl⟩
    have hqc : f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap j) (chartSwap i)) (O.cY (chartSwap j) (chartSwap i)) q) = O.phiY (chartSwap j) (chartSwap i) (f1PhaseToContact q) := h4re_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc.2.1) hq0)
    have hy2 : O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap j) (chartSwap i)) (O.cY (chartSwap j) (chartSwap i)) q)) = f1PhaseToContact q := by rw [hqc]; exact hAt2.2.2.2.2.2.1 (chartSwap j) (chartSwap i) _ (((h4re_O_symp hO) (chartSwap j) (chartSwap i)).1 hq.1)
    exact ⟨((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.2 hq.1, hy2 ▸ hqt.2.2.1, hy2 ▸ hqt.2.2.2.2.1, hinv ▸ hqt.2.2.2.2.2.2⟩
  have hWj_Vs : Set.MapsTo (opCompPhaseMap Obar J_rev j (chartSwap j)) W_j Vs := fun q hq => by rw [← hsymp_inv (chartSwap j) (chartSwap i) q hq.1]; exact hM_ov hq.2
  have hVt_Wj : Set.MapsTo (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j))) Vt W_j := fun q hq =>
    ⟨((h4re_O_symp hO) (chartSwap i) (chartSwap j)).2 (hVts hq).1, by change f1ContactSymplect _ _ (f1ContactSymplect _ _ q) ∈ Vt; rw [hsymp_inv (chartSwap i) (chartSwap j) q (hVts hq).1]; exact hq⟩
  have hObar_phi : f1IsLocalOpMap Vs W_i (Obar.phiOp i j) (fun f q => f (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q)) := by
    have hloc := hO.2.1 i j (f1ConjPhaseSet Vs) (f1ConjPhaseSet W_i) (h4re_conjPhase_open hVso) (h4re_conjPhase_conic hVsc)
      (fun _ h => by simpa only [Obar, conjOpTuple, f1ConjPhaseSet, Set.mem_ofPred_eq, h4re_conjVec_invol] using hVss h)
      (h4re_conjPhase_open hWio) (h4re_conjPhase_conic hWic)
      (fun _ h => by simpa only [Obar, conjOpTuple, f1ConjPhaseSet, Set.mem_ofPred_eq, h4re_conjVec_invol] using h.1)
      (fun q hq => by
        have hq' : f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) (conjVec q.1, conjVec q.2) ∈ Vs := hq.2
        have hcp := h4re_obar_symp O i j (conjVec q.1, conjVec q.2)
        rw [h4re_conjVec_invol, h4re_conjVec_invol] at hcp; rw [hcp] at hq'; exact hq')
    have hsymp_eq : (fun (f : F1PhasePt → ℂ) (q : F1PhasePt) => f (conjVec (f1ContactSymplect (O.phiY i j) (O.cY i j) (conjVec q.1, conjVec q.2)).1, conjVec (f1ContactSymplect (O.phiY i j) (O.cY i j) (conjVec q.1, conjVec q.2)).2)) = (fun (f : F1PhasePt → ℂ) (q : F1PhasePt) => f (f1ContactSymplect (Obar.phiY i j) (Obar.cY i j) q)) :=
      funext fun f => funext fun q => by rw [← h4re_obar_symp O i j q]
    simpa only [Obar, conjOpTuple, h4re_conjPhase_invol, hsymp_eq] using h4re_localOpMap_conj hG5d hloc
  have hphiA : f1ZIsAnalytic m W_i (Obar.phiOp i j A) := (hObar_phi.2.2.2.2.1 m A hA).1
  have hJ'phi := hJ' i W_i Vt hWio hWic (fun _ h => ((h4re_O_OOp hO) i j).2.2 h.1) hVto hVtc (fun q hq => ⟨((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 (hVts hq).1, (hVts hq).2.1, (hVts hq).2.2.2.1, ((h4re_O_OOp hO) i j).2.2 (hVts hq).2.2.2.2.2.1⟩) hVt_Wi m _ hphiA
  have hJ'j := hJ' j Vs W_j hVso hVsc hVss hWjo hWjc hWj_dtgt hWj_Vs m A hA
  have hOphi := hO.2.1 (chartSwap i) (chartSwap j) W_j Vt hWjo hWjc (fun _ h => ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.2 h.1) hVto hVtc (fun _ h => (hVts h).1) hVt_Wj
  have hJjA := (((h4re_R_op hR) j).1 Vs W_j hVso hVsc hVss hWjo hWjc hWj_dtgt hWj_Vs).2.2.2.2.1 m A hA |>.1
  have hRov := ((h4re_R_ov hR) i j).2.2.2.2 Vs Vt hVso hVsc hVss hVto hVtc hVts hM_ov m A hA
  have hPj_u := h4re_unit_mono hWjo hWjc (fun _ h => ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.2 h.1) (hP j)
  have hphPj := h4re_unit_map hF1 hOphi hVt_Wj hPj_u
  have hPi_u := h4re_unit_mono hVto hVtc (fun _ h => ((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 (hVts h).1) (hP i)
  have hT_u := h4re_unit_mono hVto hVtc hVts ⟨((h4re_R_ov hR) i j).1, ((h4re_R_ov hR) i j).2.1, ((h4re_R_ov hR) i j).2.2.1, ((h4re_R_ov hR) i j).2.2.2.1⟩
  have hphJjA := (hOphi.2.2.2.2.1 m _ hJjA).1
  have hRHS_eq : f1ZEqOn Vt (O.phiOp (chartSwap i) (chartSwap j) (JOp' j A)) (g5Ad (O.phiOp (chartSwap i) (chartSwap j) (P j)) m (O.phiOp (chartSwap i) (chartSwap j) (JOp j A))) :=
    h4re_eqOn_trans (hOphi.1 _ _ hJ'j) (h4re_g5Ad_map hF1 hOphi hPj_u.1 hJjA)
  have hT'ph : f1ZEqOn Vt (f1ZProd 0 0 (TOp' i j) (O.phiOp (chartSwap i) (chartSwap j) (P j))) (f1ZProd 0 0 (P i) (TOp i j)) :=
    h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hPi_u.1 hT_u.1) (h4re_adj_an hF1 hphPj.1) hphPj.1)
      (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_eqOn_refl _) hphPj.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hPi_u.1 hT_u.1)))
  have hT'_Vt := h4re_unit_mono hVto hVtc hVts hTu
  have hLHS := h4re_eqOn_trans hJ'phi (h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) hRov) (h4re_eqOn_refl _)) (h4re_g5Ad_comp hF1 hPi_u.1 hT_u.1 hphJjA))
  have hRHS := h4re_eqOn_trans (h4re_prod_congr hVto (h4re_prod_congr hVto (h4re_eqOn_refl _) hRHS_eq) (h4re_eqOn_refl _))
    (h4re_eqOn_trans (h4re_g5Ad_comp hF1 hT'_Vt.1 hphPj.1 hphJjA) (h4re_prod_congr hVto (h4re_prod_congr hVto hT'ph (h4re_eqOn_refl _)) (h4re_adj_congr hVto hVtc hT'ph)))
  exact h4re_eqOn_trans hLHS (h4re_eqOn_symm hRHS)

private lemma h4re_gc_op_d3 (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hJ' : ∀ i Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i A) (g5Ad (P i) m (JOp i A)))
    (hDtgt : ∀ i, IsOpen (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧ f1IsConic (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      ContinuousOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      Set.InjOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)))
    (hT'_u : ∀ i j, g5IsNormalizedUnitary (opCompDov (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i j (chartSwap i) (chartSwap j)) (f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)))))
    (hComm : ∀ (i b : ι) (q : F1PhasePt), q ∈ O.OOp (chartSwap i) (chartSwap b) → f1PhaseToContact q ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap i) →
      O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q) ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap b) → AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, f1PhaseToContact q)) i →
      AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap b, O.phiY (chartSwap i) (chartSwap b) (f1PhaseToContact q))) b →
      opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i) q ∈ (conjOpTuple O).OOp i b →
      opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) b (chartSwap b) (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap b)) (O.cY (chartSwap i) (chartSwap b)) q) =
        f1ContactSymplect ((conjOpTuple O).phiY i b) ((conjOpTuple O).cY i b) (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i) q)) (i j k : ι) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    let TOp' : ι → ι → F1ZSym := fun a b => f1ZProd 0 0 (f1ZProd 0 0 (P a) (TOp a b)) (f1ZAdjoint 0 (O.phiOp (chartSwap a) (chartSwap b) (P b)))
    f1ZEqOn (opCompD3 Obar O J_rev i j k (chartSwap i) (chartSwap j) (chartSwap k))
      (f1ZProd 0 0 (f1ZProd 0 0 (TOp' i j) (O.phiOp (chartSwap i) (chartSwap j) (TOp' j k))) (O.COp (chartSwap i) (chartSwap j) (chartSwap k)))
      (f1ZProd 0 0 (JOp' i (Obar.COp i j k)) (TOp' i k)) := by
  intro Obar J_rev TOp'
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1
  have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  set D3 := opCompD3 Obar O J_rev i j k (chartSwap i) (chartSwap j) (chartSwap k)
  have hpc3 : ContinuousOn f1PhaseToContact (O.O3Op (chartSwap i) (chartSwap j) (chartSwap k)) :=
    h4re_cont_f1PhaseToContact.mono ((((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.1.trans ((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2).trans ((h4re_O_p0 hO) (chartSwap i)).1)
  have hOpenIn : ∀ a b, IsOpen {y ∈ J_rev.Vtgt b | AtlasInChart Obar.OY (J_rev.fInv (b, y)) a} := fun a b =>
    (h4re_isOpen_atlasInChart_hol hAt1 ((h4re_R_Vtgt hR) b).1 (g := fun y => J_rev.fInv (b, y)) (fun y hy => hR.1.2.1.2.2.2.2.2.2.1.2 (b, y) hy) a).1
  have hD3o : IsOpen D3 := by
    have hD3_eq : D3 = (((O.O3Op (chartSwap i) (chartSwap j) (chartSwap k) ∩ opCompDtgt Obar O J_rev i (chartSwap i)) ∩
        (opCompPhaseMap Obar J_rev i (chartSwap i)) ⁻¹' (Obar.O3Op i j k)) ∩
        (fun q => O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact q)) ⁻¹' {y ∈ J_rev.Vtgt (chartSwap j) | AtlasInChart Obar.OY (J_rev.fInv (chartSwap j, y)) j}) ∩
        (fun q => O.phiY (chartSwap i) (chartSwap k) (f1PhaseToContact q)) ⁻¹' {y ∈ J_rev.Vtgt (chartSwap k) | AtlasInChart Obar.OY (J_rev.fInv (chartSwap k, y)) k} := by
      ext q; constructor
      · rintro ⟨hq3, hy1, hy2, hy3, hIn1, hIn2, hIn3, hO13⟩
        exact ⟨⟨⟨⟨hq3, ⟨((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 (((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.1 hq3), hy1, hIn1, ((h4re_O_OOp hO) i j).2.2 (((h4re_O_O3 hO) i j k).2.2.1 hO13)⟩⟩, hO13⟩, ⟨hy2, hIn2⟩⟩, ⟨hy3, hIn3⟩⟩
      · rintro ⟨⟨⟨⟨hq3, ⟨_, hy1, hIn1, _⟩⟩, hO13⟩, ⟨hy2, hIn2⟩⟩, ⟨hy3, hIn3⟩⟩; exact ⟨hq3, hy1, hy2, hy3, hIn1, hIn2, hIn3, hO13⟩
    rw [hD3_eq]
    have hA := ((hDtgt i).2.2.1.mono fun _ h => h.2).isOpen_inter_preimage (((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).1.inter (hDtgt i).1) (h4re_conjPhase_open ((h4re_O_O3 hO) i j k).1)
    have hB := (((hAt2.2.2.2.1 (chartSwap i) (chartSwap j)).continuousOn.comp hpc3 (fun _ h => ((h4re_O_symp hO) (chartSwap i) (chartSwap j)).1 (((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.1 h))).mono fun _ h => h.1.1).isOpen_inter_preimage hA (hOpenIn j (chartSwap j))
    exact (((hAt2.2.2.2.1 (chartSwap i) (chartSwap k)).continuousOn.comp hpc3 (fun _ h => ((h4re_O_symp hO) (chartSwap i) (chartSwap k)).1 (((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.2 h))).mono fun _ h => h.1.1.1).isOpen_inter_preimage hB (hOpenIn k (chartSwap k))
  have hD3c : f1IsConic D3 := fun q hq c hc =>
    have hsc := h4re_f1PhaseToContact_smul q hc
    ⟨((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.1 q hq.1 c hc, hsc.symm ▸ hq.2.1, hsc.symm ▸ hq.2.2.1, hsc.symm ▸ hq.2.2.2.1,
     hsc.symm ▸ hq.2.2.2.2.1, hsc.symm ▸ hq.2.2.2.2.2.1, hsc.symm ▸ hq.2.2.2.2.2.2.1,
     by rw [h4re_opCompPhaseMap_smul _ _ _ _ q hc]; exact h4re_conjPhase_conic ((h4re_O_O3 hO) i j k).2.1 _ hq.2.2.2.2.2.2.2 c hc⟩
  have hD3_dov_ij : D3 ⊆ opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j) := fun q hq => by
    refine ⟨((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.1 hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, ((h4re_O_O3 hO) i j k).2.2.1 hq.2.2.2.2.2.2.2, ?_⟩
    rw [hComm i j q (((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.1 hq.1) hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 (((h4re_O_O3 hO) i j k).2.2.1 hq.2.2.2.2.2.2.2), h4re_obar_symp]
    change (conjVec _, conjVec _) ∈ O.UOp j; rw [h4re_conjVec_invol, h4re_conjVec_invol]
    exact ((h4re_O_OOp hO) j k).2.2 ((h4re_O_symp3 hO) i j k hq.2.2.2.2.2.2.2)
  have hD3_dov_ik : D3 ⊆ opCompDov Obar O J_rev i k (chartSwap i) (chartSwap k) := fun q hq => by
    refine ⟨((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.2 hq.1, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.1, ((h4re_O_O3 hO) i j k).2.2.2 hq.2.2.2.2.2.2.2, ?_⟩
    rw [hComm i k q (((h4re_O_O3 hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.2 hq.1) hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1 (((h4re_O_O3 hO) i j k).2.2.2 hq.2.2.2.2.2.2.2), h4re_obar_symp]
    change (conjVec _, conjVec _) ∈ O.UOp k; rw [h4re_conjVec_invol, h4re_conjVec_invol]
    exact ((h4re_O_OOp hO) k i).2.2 (((h4re_O_symp hO) i k).2 (((h4re_O_O3 hO) i j k).2.2.2 hq.2.2.2.2.2.2.2))
  have hD3_dov_jk : Set.MapsTo (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j))) D3 (opCompDov Obar O J_rev j k (chartSwap j) (chartSwap k)) := fun q hq => by
    have hq_ij := hD3_dov_ij hq; have hq_ik := hD3_dov_ik hq
    have hq0 : q.2 0 ≠ 0 := ((h4re_O_p0 hO) (chartSwap i)).1 (((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 hq_ij.1)
    have hci_ne := (h4re_c_inv (h4re_calObj hO) (j := chartSwap j) (y2 := O.phiY (chartSwap i) (chartSwap j) _) ⟨((h4re_O_symp hO) (chartSwap i) (chartSwap j)).1 hq_ij.1, rfl⟩).2.1
    have hq'_c : f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q) = O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact q) := h4re_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hci_ne) hq0)
    have hq_jk : O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact q) ∈ O.OY (chartSwap j) (chartSwap k) := by
      have h := ((h4re_O_symp hO) (chartSwap j) (chartSwap k)).1 ((h4re_O_symp3 hO) (chartSwap i) (chartSwap j) (chartSwap k) hq.1)
      rwa [hq'_c] at h
    have hcoc_y : O.phiY (chartSwap j) (chartSwap k) (O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact q)) = O.phiY (chartSwap i) (chartSwap k) (f1PhaseToContact q) :=
      (hAt2.2.2.2.2.2.2.1 (chartSwap i) (chartSwap j) (chartSwap k) (f1PhaseToContact q) (((h4re_O_symp hO) (chartSwap i) (chartSwap j)).1 hq_ij.1) hq_jk).2
    have hcoc_c : O.cY (chartSwap j) (chartSwap k) (O.phiY (chartSwap i) (chartSwap j) (f1PhaseToContact q)) * O.cY (chartSwap i) (chartSwap j) (f1PhaseToContact q) = O.cY (chartSwap i) (chartSwap k) (f1PhaseToContact q) :=
      (h4re_calObj hO).1.2.1.1.2.2 (chartSwap i) (chartSwap j) (chartSwap k) (f1PhaseToContact q) (((h4re_O_symp hO) (chartSwap i) (chartSwap j)).1 hq_ij.1) hq_jk
    have hsymp_comp : f1ContactSymplect (O.phiY (chartSwap j) (chartSwap k)) (O.cY (chartSwap j) (chartSwap k)) (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q) = f1ContactSymplect (O.phiY (chartSwap i) (chartSwap k)) (O.cY (chartSwap i) (chartSwap k)) q := by
      change f1ContactToPhase (O.phiY (chartSwap j) (chartSwap k) (f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q))) ((O.cY (chartSwap j) (chartSwap k) (f1PhaseToContact (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q)))⁻¹ * (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j)) q).2 0) = _
      rw [hq'_c]
      exact h4re_contactToPhase_eq hcoc_y (by change (O.cY (chartSwap j) (chartSwap k) _)⁻¹ * ((O.cY (chartSwap i) (chartSwap j) _)⁻¹ * q.2 0) = _; rw [← mul_assoc, ← mul_inv, hcoc_c])
    refine ⟨(h4re_O_symp3 hO) (chartSwap i) (chartSwap j) (chartSwap k) hq.1, hq'_c ▸ hq.2.2.1, hq'_c ▸ hcoc_y.symm ▸ hq.2.2.2.1, hq'_c ▸ hq.2.2.2.2.2.1, hq'_c ▸ hcoc_y.symm ▸ hq.2.2.2.2.2.2.1, ?_, hsymp_comp ▸ hq_ik.2.2.2.2.2.2⟩
    rw [hComm i j q hq_ij.1 hq_ij.2.1 hq_ij.2.2.1 hq_ij.2.2.2.1 hq_ij.2.2.2.2.1 hq_ij.2.2.2.2.2.1, h4re_obar_symp]; change (conjVec _, conjVec _) ∈ O.OOp j k; rw [h4re_conjVec_invol, h4re_conjVec_invol]; exact (h4re_O_symp3 hO) i j k hq.2.2.2.2.2.2.2
  have hPi := h4re_unit_mono hD3o hD3c (fun _ h => ((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 (hD3_dov_ij h).1) (hP i)
  have hTij := h4re_unit_mono hD3o hD3c hD3_dov_ij ⟨((h4re_R_ov hR) i j).1, ((h4re_R_ov hR) i j).2.1, ((h4re_R_ov hR) i j).2.2.1, ((h4re_R_ov hR) i j).2.2.2.1⟩
  have hTik := h4re_unit_mono hD3o hD3c hD3_dov_ik ⟨((h4re_R_ov hR) i k).1, ((h4re_R_ov hR) i k).2.1, ((h4re_R_ov hR) i k).2.2.1, ((h4re_R_ov hR) i k).2.2.2.1⟩
  have hCO := h4re_unit_mono hD3o hD3c (fun _ h => h.1) ⟨((h4re_O_COp hO) (chartSwap i) (chartSwap j) (chartSwap k)).1, ((h4re_O_COp hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.1, ((h4re_O_COp hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.1, ((h4re_O_COp hO) (chartSwap i) (chartSwap j) (chartSwap k)).2.2.2⟩
  have hphi_ij_jk := hO.2.1 (chartSwap i) (chartSwap j) (opCompDov Obar O J_rev j k (chartSwap j) (chartSwap k)) D3 ((h4re_R_ov hR) j k).1.2.1 ((h4re_R_ov hR) j k).1.2.2.1 (fun _ h => ((h4re_O_OOp hO) (chartSwap j) (chartSwap k)).2.2 h.1) hD3o hD3c (fun _ h => (hD3_dov_ij h).1) hD3_dov_jk
  have hPj_jk := h4re_unit_mono ((h4re_R_ov hR) j k).1.2.1 ((h4re_R_ov hR) j k).1.2.2.1 (fun _ h => ((h4re_O_OOp hO) (chartSwap j) (chartSwap k)).2.2 h.1) (hP j)
  have hTjk_jk : g5IsNormalizedUnitary (opCompDov Obar O J_rev j k (chartSwap j) (chartSwap k)) (TOp j k) := ⟨((h4re_R_ov hR) j k).1, ((h4re_R_ov hR) j k).2.1, ((h4re_R_ov hR) j k).2.2.1, ((h4re_R_ov hR) j k).2.2.2.1⟩
  have hphi_jk_u := hO.2.1 (chartSwap j) (chartSwap k) (O.UOp (chartSwap k)) (opCompDov Obar O J_rev j k (chartSwap j) (chartSwap k)) (hO.1.1 (chartSwap k)).1 (hO.1.1 (chartSwap k)).2 Subset.rfl ((h4re_R_ov hR) j k).1.2.1 ((h4re_R_ov hR) j k).1.2.2.1 (fun _ h => h.1) (fun _ h => ((h4re_O_OOp hO) (chartSwap k) (chartSwap j)).2.2 (((h4re_O_symp hO) (chartSwap j) (chartSwap k)).2 h.1))
  have hphPk_jk := h4re_unit_map hF1 hphi_jk_u (fun _ h => ((h4re_O_OOp hO) (chartSwap k) (chartSwap j)).2.2 (((h4re_O_symp hO) (chartSwap j) (chartSwap k)).2 h.1)) (hP k)
  have hphPj := h4re_unit_map hF1 hphi_ij_jk hD3_dov_jk hPj_jk
  have hphTjk := h4re_unit_map hF1 hphi_ij_jk hD3_dov_jk hTjk_jk
  have hphphPk := h4re_unit_map hF1 hphi_ij_jk hD3_dov_jk hphPk_jk
  have hphi_ik_u := hO.2.1 (chartSwap i) (chartSwap k) (O.UOp (chartSwap k)) D3 (hO.1.1 (chartSwap k)).1 (hO.1.1 (chartSwap k)).2 Subset.rfl hD3o hD3c (fun _ h => (hD3_dov_ik h).1) (fun _ h => ((h4re_O_OOp hO) (chartSwap k) (chartSwap i)).2.2 (((h4re_O_symp hO) (chartSwap i) (chartSwap k)).2 (hD3_dov_ik h).1))
  have hphPk := h4re_unit_map hF1 hphi_ik_u (fun _ h => ((h4re_O_OOp hO) (chartSwap k) (chartSwap i)).2.2 (((h4re_O_symp hO) (chartSwap i) (chartSwap k)).2 (hD3_dov_ik h).1)) (hP k)
  have hObar_CO := h4re_unit_mono (h4re_conjPhase_open ((h4re_O_O3 hO) i j k).1) (h4re_conjPhase_conic ((h4re_O_O3 hO) i j k).2.1) Subset.rfl (hTrans.1.1 _ _ ⟨((h4re_O_COp hO) i j k).1, ((h4re_O_COp hO) i j k).2.1, ((h4re_O_COp hO) i j k).2.2.1, ((h4re_O_COp hO) i j k).2.2.2⟩)
  have hJ_CO := (((h4re_R_op hR) i).1 (Obar.O3Op i j k) D3 (h4re_conjPhase_open ((h4re_O_O3 hO) i j k).1) (h4re_conjPhase_conic ((h4re_O_O3 hO) i j k).2.1) (fun _ h => ((h4re_O_OOp hO) i j).2.2 (((h4re_O_O3 hO) i j k).2.2.1 h)) hD3o hD3c (fun _ h => ⟨((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 (hD3_dov_ij h).1, h.2.1, h.2.2.2.2.1, ((h4re_O_OOp hO) i j).2.2 (((h4re_O_O3 hO) i j k).2.2.1 h.2.2.2.2.2.2.2)⟩) (fun _ h => h.2.2.2.2.2.2.2)).2.2.2.2.1 0 _ hObar_CO.1 |>.1
  have hJ'_CO := hJ' i (Obar.O3Op i j k) D3 (h4re_conjPhase_open ((h4re_O_O3 hO) i j k).1) (h4re_conjPhase_conic ((h4re_O_O3 hO) i j k).2.1) (fun _ h => ((h4re_O_OOp hO) i j).2.2 (((h4re_O_O3 hO) i j k).2.2.1 h)) hD3o hD3c (fun _ h => ⟨((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 (hD3_dov_ij h).1, h.2.1, h.2.2.2.2.1, ((h4re_O_OOp hO) i j).2.2 (((h4re_O_O3 hO) i j k).2.2.1 h.2.2.2.2.2.2.2)⟩) (fun _ h => h.2.2.2.2.2.2.2) 0 _ hObar_CO.1
  have hphT'jk : f1ZEqOn D3 (O.phiOp (chartSwap i) (chartSwap j) (TOp' j k)) (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)) (O.phiOp (chartSwap i) (chartSwap j) (TOp j k))) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (O.phiOp (chartSwap j) (chartSwap k) (P k))))) :=
    h4re_eqOn_trans (hphi_ij_jk.2.2.2.2.2.1 0 0 _ _ (h4re_prod_an hF1 hPj_jk.1 hTjk_jk.1) (h4re_adj_an hF1 hphPk_jk.1)) (h4re_prod_congr hD3o (hphi_ij_jk.2.2.2.2.2.1 0 0 _ _ hPj_jk.1 hTjk_jk.1) (hphi_ij_jk.2.2.2.2.2.2 0 _ hphPk_jk.1))
  have hAssocPk : f1ZEqOn D3 (O.phiOp (chartSwap i) (chartSwap j) (O.phiOp (chartSwap j) (chartSwap k) (P k))) (g5Ad (O.COp (chartSwap i) (chartSwap j) (chartSwap k)) 0 (O.phiOp (chartSwap i) (chartSwap k) (P k))) :=
    fun d q hq => (h4re_O_assoc hO) (chartSwap i) (chartSwap j) (chartSwap k) 0 (P k) (hP k).1 d q hq.1
  have hAssocPk_a : f1ZEqOn D3 (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (O.phiOp (chartSwap j) (chartSwap k) (P k)))) (O.COp (chartSwap i) (chartSwap j) (chartSwap k))) (f1ZProd 0 0 (O.COp (chartSwap i) (chartSwap j) (chartSwap k)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap k) (P k)))) := by
    have h1 : f1ZEqOn D3 (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (O.phiOp (chartSwap j) (chartSwap k) (P k)))) (f1ZAdjoint 0 (g5Ad (O.COp (chartSwap i) (chartSwap j) (chartSwap k)) 0 (O.phiOp (chartSwap i) (chartSwap k) (P k)))) := h4re_adj_congr hD3o hD3c hAssocPk
    have h2 : f1ZEqOn D3 (f1ZAdjoint 0 (g5Ad (O.COp (chartSwap i) (chartSwap j) (chartSwap k)) 0 (O.phiOp (chartSwap i) (chartSwap k) (P k)))) (g5Ad (O.COp (chartSwap i) (chartSwap j) (chartSwap k)) 0 (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap k) (P k)))) :=
      h4re_eqOn_trans (h4re_adj_prod hF1 (h4re_prod_an hF1 hCO.1 hphPk.1) (h4re_adj_an hF1 hCO.1)) (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_adj_invol hF1 hCO.1) (h4re_adj_prod hF1 hCO.1 hphPk.1)) (h4re_eqOn_symm (h4re_prod_assoc hF1 hCO.1 (h4re_adj_an hF1 hphPk.1) (h4re_adj_an hF1 hCO.1))))
    exact h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_trans h1 h2) (h4re_eqOn_refl _))
      (h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hCO.1 (h4re_adj_an hF1 hphPk.1)) (h4re_adj_an hF1 hCO.1) hCO.1)
        (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_refl _) hCO.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hCO.1 (h4re_adj_an hF1 hphPk.1)))))
  have hMid1 : f1ZEqOn D3 (f1ZProd 0 0 (TOp' i j) (O.phiOp (chartSwap i) (chartSwap j) (TOp' j k))) (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (O.phiOp (chartSwap i) (chartSwap j) (TOp j k))) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (O.phiOp (chartSwap j) (chartSwap k) (P k))))) := by
    have hT'ij_an := h4re_an_mono hD3o hD3c hD3_dov_ij (hT'_u i j).1
    exact h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_refl _) hphT'jk) (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_assoc hF1 hT'ij_an (h4re_prod_an hF1 hphPj.1 hphTjk.1) (h4re_adj_an hF1 hphphPk.1)))
      (h4re_prod_congr hD3o (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_assoc hF1 hT'ij_an hphPj.1 hphTjk.1)) (h4re_prod_congr hD3o (h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hPi.1 hTij.1) (h4re_adj_an hF1 hphPj.1) hphPj.1) (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_refl _) hphPj.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hPi.1 hTij.1)))) (h4re_eqOn_refl _))) (h4re_eqOn_refl _)))
  have hLHS : f1ZEqOn D3 (f1ZProd 0 0 (f1ZProd 0 0 (TOp' i j) (O.phiOp (chartSwap i) (chartSwap j) (TOp' j k))) (O.COp (chartSwap i) (chartSwap j) (chartSwap k)))
      (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (P i) (JOp i (Obar.COp i j k))) (TOp i k)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap k) (P k)))) :=
    h4re_eqOn_trans (h4re_prod_congr hD3o hMid1 (h4re_eqOn_refl _))
      (h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 (h4re_prod_an hF1 hPi.1 hTij.1) hphTjk.1) (h4re_adj_an hF1 hphphPk.1) hCO.1)
        (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_refl _) hAssocPk_a)
          (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_assoc hF1 (h4re_prod_an hF1 (h4re_prod_an hF1 hPi.1 hTij.1) hphTjk.1) hCO.1 (h4re_adj_an hF1 hphPk.1)))
            (h4re_prod_congr hD3o (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_prod_assoc hF1 hPi.1 hTij.1 hphTjk.1) (h4re_eqOn_refl _))
              (h4re_eqOn_trans (h4re_prod_assoc hF1 hPi.1 (h4re_prod_an hF1 hTij.1 hphTjk.1) hCO.1)
                (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_refl _) ((h4re_R_d3 hR) i j k)) (h4re_eqOn_symm (h4re_prod_assoc hF1 hPi.1 hJ_CO hTik.1))))) (h4re_eqOn_refl _)))))
  have hRHS : f1ZEqOn D3 (f1ZProd 0 0 (JOp' i (Obar.COp i j k)) (TOp' i k)) (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (P i) (JOp i (Obar.COp i j k))) (TOp i k)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap k) (P k)))) :=
    h4re_eqOn_trans (h4re_prod_congr hD3o hJ'_CO (h4re_eqOn_refl _))
      (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_assoc hF1 (h4re_prod_an hF1 (h4re_prod_an hF1 hPi.1 hJ_CO) (h4re_adj_an hF1 hPi.1)) (h4re_prod_an hF1 hPi.1 hTik.1) (h4re_adj_an hF1 hphPk.1)))
        (h4re_prod_congr hD3o (h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_assoc hF1 (h4re_prod_an hF1 (h4re_prod_an hF1 hPi.1 hJ_CO) (h4re_adj_an hF1 hPi.1)) hPi.1 hTik.1))
          (h4re_prod_congr hD3o (h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hPi.1 hJ_CO) (h4re_adj_an hF1 hPi.1) hPi.1)
            (h4re_eqOn_trans (h4re_prod_congr hD3o (h4re_eqOn_refl _) hPi.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hPi.1 hJ_CO)))) (h4re_eqOn_refl _))) (h4re_eqOn_refl _)))
  exact h4re_eqOn_trans hLHS (h4re_eqOn_symm hRHS)

private lemma h4re_gc_mod_basic (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hJ' : ∀ i Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i A) (g5Ad (P i) m (JOp i A))) (i : ι) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    let jMod' : ι → OpModSec → OpModSec := fun k v => O.modAct 0 (chartSwap k) (P k) (jMod k v)
    (∀ W_s W_t, OpCompModPair Obar O J_rev i (chartSwap i) W_s W_t →
      (∀ d m1 m2, opModIsAnalytic d W_s m1 → opModIsAnalytic d W_s m2 → opModEqOn W_s m1 m2 → opModEqOn W_t (jMod' i m1) (jMod' i m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_s m1 → opModIsAnalytic d W_s m2 → opModEqOn W_t (jMod' i (opModAdd m1 m2)) (opModAdd (jMod' i m1) (jMod' i m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_s v → opModEqOn W_t (jMod' i (opModSmul c v)) (opModSmul c (jMod' i v))) ∧
      (∀ d v, opModIsAnalytic d W_s v → opModIsAnalytic d W_t (jMod' i v))) ∧
    (∃ inv : OpModSec → OpModSec, ∀ W_s W_t, OpCompModBiPair Obar O J_rev i (chartSwap i) W_s W_t →
      (∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 → opModEqOn W_t m1 m2 → opModEqOn W_s (inv m1) (inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 → opModEqOn W_s (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_t v → opModEqOn W_s (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
      (∀ d w, opModIsAnalytic d W_t w → opModIsAnalytic d W_s (inv w)) ∧
      (∀ d v, opModIsAnalytic d W_s v → opModEqOn W_s (inv (jMod' i v)) v) ∧
      (∀ d w, opModIsAnalytic d W_t w → opModEqOn W_t (jMod' i (inv w)) w)) ∧
    (∀ U_s U_t W_s W_t, OpCompModPair Obar O J_rev i (chartSwap i) W_s W_t → OpModDomLiftsInto Obar 0 i U_s W_s → OpModDomLiftsInto O 0 (chartSwap i) U_t W_t →
      U_t ⊆ opCompDtgt Obar O J_rev i (chartSwap i) → Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) U_t U_s →
      ∀ m d A v, f1ZIsAnalytic m U_s A → opModIsAnalytic d W_s v →
        opModEqOn W_t (jMod' i (Obar.modAct 0 i A v)) (O.modAct 0 (chartSwap i) (JOp' i A) (jMod' i v))) := by
  intro Obar J_rev jMod'; have hM := h4re_modAt0 hO; have hJ0 : J_rev.base 0 = 0 := (h4re_R_J0 hR)
  have hLift_pair : ∀ W_s W_t, OpCompModPair Obar O J_rev i (chartSwap i) W_s W_t → OpModDomLiftsInto O 0 (chartSwap i) (O.UOp (chartSwap i)) W_t := fun W_s W_t hPr =>
    ⟨(hO.1.1 (chartSwap i)).1, (hO.1.1 (chartSwap i)).2, Subset.rfl, hPr.2.2.2.1, hPr.2.2.2.2.1, fun pt hpt => hJ0 ▸ (hPr.2.2.2.2.2.1 hpt).1.1, fun pt hpt => ⟨hJ0 ▸ (hPr.2.2.2.2.2.1 hpt).1.2.1, (hJ0 ▸ (hPr.2.2.2.2.2.1 hpt).1.2.2).1⟩⟩
  refine ⟨fun W_s W_t hPr => ?_, ?_, fun U_s U_t W_s W_t hPr hLs hLt hUt hM1 m d A v hA hv => ?_⟩
  · have hJ := ((h4re_R_mod hR) i).1 W_s W_t hPr; have hL := hLift_pair W_s W_t hPr
    refine ⟨fun d m1 m2 hm1 hm2 heq => (h4re_M_act hM) (chartSwap i) _ W_t 0 d _ _ _ _ hL (hP i).1 (hP i).1 (hJ.2.2.2 d m1 hm1) (hJ.2.2.2 d m2 hm2) (h4re_eqOn_refl _) (hJ.1 d m1 m2 hm1 hm2 heq),
      fun d m1 m2 hm1 hm2 => h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_t 0 d _ _ _ _ hL (hP i).1 (hP i).1 (hJ.2.2.2 d _ (h4re_modAdd_an hm1 hm2)) (h4re_modAdd_an (hJ.2.2.2 d m1 hm1) (hJ.2.2.2 d m2 hm2)) (h4re_eqOn_refl _) (hJ.2.1 d m1 m2 hm1 hm2)) ((h4re_M_add hM) (chartSwap i) _ W_t 0 d (P i) _ _ hL (hP i).1 (hJ.2.2.2 d m1 hm1) (hJ.2.2.2 d m2 hm2)),
      fun d c v hv => h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_t 0 d _ _ _ _ hL (hP i).1 (hP i).1 (hJ.2.2.2 d _ (h4re_modSmul_an c hv)) (h4re_modSmul_an c (hJ.2.2.2 d v hv)) (h4re_eqOn_refl _) (hJ.2.2.1 d c v hv)) ((h4re_M_smul hM) (chartSwap i) _ W_t 0 d c (P i) _ hL (hP i).1 (hJ.2.2.2 d v hv)),
      fun d v hv => (zero_add d) ▸ (h4re_M_cong hM) (chartSwap i) _ W_t 0 d (P i) _ hL (hP i).1 (hJ.2.2.2 d v hv)⟩
  · obtain ⟨inv, hinv⟩ := ((h4re_R_mod hR) i).2.1; have hPau := h4re_unit_adj hF1 (hP i)
    refine ⟨fun w => inv (O.modAct 0 (chartSwap i) (f1ZAdjoint 0 (P i)) w), fun W_s W_t hBi => ?_⟩
    have hI := hinv W_s W_t hBi; have hJ := ((h4re_R_mod hR) i).1 W_s W_t hBi.1; have hL := hLift_pair W_s W_t hBi.1
    have hPa_an : ∀ d w, opModIsAnalytic d W_t w → opModIsAnalytic d W_t (O.modAct 0 (chartSwap i) (f1ZAdjoint 0 (P i)) w) := fun d w hw => (zero_add d) ▸ (h4re_M_cong hM) (chartSwap i) _ W_t 0 d _ w hL hPau.1 hw
    refine ⟨fun d m1 m2 hm1 hm2 heq => hI.1 d _ _ (hPa_an d m1 hm1) (hPa_an d m2 hm2) ((h4re_M_act hM) (chartSwap i) _ W_t 0 d _ _ _ _ hL hPau.1 hPau.1 hm1 hm2 (h4re_eqOn_refl _) heq),
      fun d m1 m2 hm1 hm2 => h4re_modEq_trans (hI.1 d _ _ (hPa_an d _ (h4re_modAdd_an hm1 hm2)) (h4re_modAdd_an (hPa_an d m1 hm1) (hPa_an d m2 hm2)) ((h4re_M_add hM) (chartSwap i) _ W_t 0 d _ _ _ hL hPau.1 hm1 hm2)) (hI.2.1 d _ _ (hPa_an d m1 hm1) (hPa_an d m2 hm2)),
      fun d c v hv => h4re_modEq_trans (hI.1 d _ _ (hPa_an d _ (h4re_modSmul_an c hv)) (h4re_modSmul_an c (hPa_an d v hv)) ((h4re_M_smul hM) (chartSwap i) _ W_t 0 d c _ _ hL hPau.1 hv)) (hI.2.2.1 d c _ (hPa_an d v hv)),
      fun d w hw => hI.2.2.2.1 d _ (hPa_an d w hw),
      fun d v hv => let hjv := hJ.2.2.2 d v hv; h4re_modEq_trans (hI.1 d _ _ (hPa_an d _ ((zero_add d) ▸ (h4re_M_cong hM) (chartSwap i) _ W_t 0 d (P i) _ hL (hP i).1 hjv)) hjv
        (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) _ W_t 0 0 d _ (P i) _ hL hPau.1 (hP i).1 hjv))
          (h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_t 0 d _ _ _ _ hL (h4re_prod_an hF1 hPau.1 (hP i).1) (h4re_one_an (hO.1.1 (chartSwap i)).1 (hO.1.1 (chartSwap i)).2) hjv hjv (hP i).2.2.1 (h4re_modEq_refl _)) ((h4re_M_one hM) (chartSwap i) _ W_t d _ hL hjv)))) (hI.2.2.2.2.1 d v hv),
      fun d w hw => let hPw := hPa_an d w hw; h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_t 0 d (P i) (P i) _ _ hL (hP i).1 (hP i).1 (hJ.2.2.2 d _ (hI.2.2.2.1 d _ hPw)) hPw (h4re_eqOn_refl _) (hI.2.2.2.2.2 d _ hPw))
        (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) _ W_t 0 0 d (P i) _ w hL (hP i).1 hPau.1 hw))
          (h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_t 0 d _ _ _ _ hL (h4re_prod_an hF1 (hP i).1 hPau.1) (h4re_one_an (hO.1.1 (chartSwap i)).1 (hO.1.1 (chartSwap i)).2) hw hw (hP i).2.2.2 (h4re_modEq_refl _)) ((h4re_M_one hM) (chartSwap i) _ W_t d w hL hw)))⟩
  · have hSemi := ((h4re_R_mod hR) i).2.2.1 U_s U_t W_s W_t hPr hLs hLt hUt hM1 m d A v hA hv
    have hAv := h4re_conjModAt0_act hTrans hC2a hO i U_s W_s m d A v hLs hA hv
    have hJA := (((h4re_R_op hR) i).1 U_s U_t hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUt hM1).2.2.2.2.1 m A hA |>.1
    have hPu := h4re_unit_mono hLt.1 hLt.2.1 hLt.2.2.1 (hP i); have hjv := (((h4re_R_mod hR) i).1 W_s W_t hPr).2.2.2 d v hv
    have hJ'eq := hJ' i U_s U_t hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUt hM1 m A hA
    have hPJ_an : f1ZIsAnalytic m U_t (f1ZProd 0 m (P i) (JOp i A)) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hPu.1 hJA)
    have hAdA : f1ZIsAnalytic m U_t (g5Ad (P i) m (JOp i A)) := h4re_an_cast (add_zero m) (h4re_prod_an hF1 hPJ_an (h4re_adj_an hF1 hPu.1))
    have hJ'A := h4re_an_of_eqOn hAdA (h4re_eqOn_symm hJ'eq)
    have hPJA_eq : f1ZEqOn U_t (f1ZProd m 0 (g5Ad (P i) m (JOp i A)) (P i)) (f1ZProd 0 m (P i) (JOp i A)) :=
      h4re_eqOn_trans (by simpa only [g5Ad, add_zero] using h4re_prod_assoc hF1 hPJ_an (h4re_adj_an hF1 hPu.1) hPu.1)
        (h4re_eqOn_trans (h4re_prod_congr hLt.1 (h4re_eqOn_refl _) hPu.2.2.1) (h4re_prod_one_right hF1 hPJ_an))
    have hPjv : opModIsAnalytic d W_t (O.modAct 0 (chartSwap i) (P i) (jMod i v)) := (zero_add d) ▸ (h4re_M_cong hM) (chartSwap i) U_t W_t 0 d (P i) _ hLt hPu.1 hjv
    exact h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) U_t W_t 0 (m + d) (P i) (P i) _ _ hLt hPu.1 hPu.1 ((((h4re_R_mod hR) i).1 W_s W_t hPr).2.2.2 (m + d) _ hAv) ((h4re_M_cong hM) (chartSwap i) U_t W_t m d _ _ hLt hJA hjv) (h4re_eqOn_refl _) hSemi)
      (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) U_t W_t 0 m d (P i) (JOp i A) (jMod i v) hLt hPu.1 hJA hjv))
        (h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) U_t W_t m d _ _ _ _ hLt hPJ_an (h4re_an_cast (add_zero m) (h4re_prod_an hF1 hAdA hPu.1)) hjv hjv (h4re_eqOn_symm hPJA_eq) (h4re_modEq_refl _))
          (h4re_modEq_trans ((h4re_M_mul hM) (chartSwap i) U_t W_t m 0 d (g5Ad (P i) m (JOp i A)) (P i) (jMod i v) hLt hAdA hPu.1 hjv)
            ((h4re_M_act hM) (chartSwap i) U_t W_t m d _ _ _ _ hLt hAdA hJ'A hPjv hPjv (h4re_eqOn_symm hJ'eq) (h4re_modEq_refl _)))))

private lemma h4re_gc_mod_sq_nbhd (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hDtgt : ∀ i, IsOpen (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧ f1IsConic (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      ContinuousOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      Set.InjOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)))
    (i : ι) (W_sq' : Set ((ℂ × ℂ) × ℂ)) (hWsq' : IsOpen W_sq' ∧ ∀ pt ∈ W_sq', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq')
    (hWsq_sub : W_sq' ⊆ opRealDmodSqV2 O J_aff chartSwap i) (pt0 : (ℂ × ℂ) × ℂ) (hpt0 : pt0 ∈ W_sq') :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    ∃ W_s W_t : Set ((ℂ × ℂ) × ℂ), W_t ⊆ W_sq' ∧ pt0 ∈ W_t ∧
      OpCompModPair Obar O J_rev (chartSwap i) i W_s W_t ∧
      OpCompModPair Obar O J_rev i (chartSwap i) (opConjModDom W_t) (opConjModDom W_s) := by
  intro Obar J_rev
  have hswap := hR.2.1; have hM := h4re_modAt0 hO; have hJ0 : J_rev.base 0 = 0 := (h4re_R_J0 hR)
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1
  have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  obtain ⟨cover, _, hcov_sky, _⟩ := (h4re_R_cover hR)
  have hpt0_sq := hWsq_sub hpt0; obtain ⟨q1, hq1_src, hm0⟩ := hpt0_sq.1.2
  obtain ⟨R0, _, w0, hP1_w0, hw0_win⟩ := hcov_sky (O.modPatch i).1 (O.modPatch i).2 pt0.1
  rcases R0.P.spec with ⟨_, hR0_srcO, _, _, _, hR0_an, hR0_aiAn, hR0_angPr, hR0_aiPr, _⟩
  have hw0_t : (![w0.1, w0.2] : H3ModQ) ∈ Metric.ball ![R0.P.center.1, R0.P.center.2] R0.P.radius := R0.in_parent hw0_win
  have hu0_pr := hR0_angPr ![w0.1, w0.2] hw0_t
  let u0 : ℂ × ℂ := (R0.P.angle ![w0.1, w0.2] 0, R0.P.angle ![w0.1, w0.2] 1)
  have hSky2 := (h4re_calObj hO).1.2.2.2.self_of_nhds; have hSky1 := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.2.2.2.self_of_nhds
  have hQ_eq0 : AtlasSame O.OY O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt0.1) (O.Q 0 (O.modPatch R0.P.j).1 (O.modPatch R0.P.j).2 w0) := hSky2.1 _ _ _ _ _ _ hP1_w0
  have hm0_w0 : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (Obar.Q 0 (Obar.modPatch R0.P.i).1 (Obar.modPatch R0.P.i).2 u0) (O.Q 0 (O.modPatch R0.P.j).1 (O.modPatch R0.P.j).2 w0) := by
    have h := hu0_pr.2.2; rwa [hJ0] at h
  have hsame_u0 : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 (Obar.modPatch R0.P.i).1 (Obar.modPatch R0.P.i).2 u0) (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 q1) := by
    obtain ⟨a, ha1, haV, ha2⟩ := (h4re_R_toInv hR) _ _ hm0_w0; obtain ⟨b, hb1, hbV, hb2⟩ := (h4re_R_toInv hR) _ _ (hJ0 ▸ hm0)
    exact h4re_atlasSame_trans hAt1 (h4re_atlasSame_symm hAt1 ha2) (h4re_atlasSame_trans hAt1 ((h4re_R_fInv hR) a b haV hbV (h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 ha1) (h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 hQ_eq0) hb1))) hb2)
  have hP1_u0 : P1P1Same (Obar.modPatch R0.P.i).1 (Obar.modPatch R0.P.i).2 u0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 q1 := hSky1.2.1.1 _ _ _ _ _ _ hsame_u0
  have hw0_s := h4re_p1p1_of_same hP1_w0; have hw0_nz := hw0_s.1; have hw0_nz' := hw0_s.2.1; have hw0_c : p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) pt0.1 = w0 := hw0_s.2.2
  have hu0_s := h4re_p1p1_of_same hP1_u0; have hu0_nz := hu0_s.1; have hq1_nz := hu0_s.2.1; have hq1_c : p1p1Coord (Obar.modPatch R0.P.i) (Obar.modPatch (chartSwap i)) u0 = q1 := hu0_s.2.2
  let ψ : ℂ × ℂ → ℂ × ℂ := fun q => let w := p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q; let u := R0.P.angle ![w.1, w.2]; p1p1Coord (Obar.modPatch R0.P.i) (Obar.modPatch (chartSwap i)) (u 0, u 1)
  let ψInv : ℂ × ℂ → ℂ × ℂ := fun s => let u := p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s; let w := R0.P.angleInv ![u.1, u.2]; p1p1Coord (O.modPatch R0.P.j) (O.modPatch i) (w 0, w 1)
  have hψ0 : ψ pt0.1 = q1 := by simp only [ψ, hw0_c]; exact hq1_c
  have hu_eq : p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) q1 = u0 := by rw [← hq1_c]; exact h4re_p1p1Coord_invol _ _ u0
  have hu0_e : (![u0.1, u0.2] : H3ModQ) = R0.P.angle ![w0.1, w0.2] := by funext a; fin_cases a <;> rfl
  have hu0_src : (![u0.1, u0.2] : H3ModQ) ∈ R0.P.source := hu0_e.symm ▸ hu0_pr.1
  have hinv_u0 : R0.P.angleInv ![u0.1, u0.2] = ![w0.1, w0.2] := by rw [hu0_e, hu0_pr.2.1]
  have h0_inv : ψInv q1 = pt0.1 := by simp only [ψInv, hu_eq, hinv_u0]; change p1p1Coord (O.modPatch R0.P.j) (O.modPatch i) w0 = pt0.1; rw [← hw0_c]; exact h4re_p1p1Coord_invol _ _ pt0.1
  have hψInv_cont : ContinuousAt ψInv q1 := by
    have hc1 : ContinuousAt (fun s : ℂ × ℂ => (![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] : H3ModQ)) q1 :=
      continuousAt_pi.mpr fun a => by fin_cases a <;> [exact continuousAt_fst.comp (h4re_p1p1Coord_contAt hq1_nz.1 hq1_nz.2); exact continuousAt_snd.comp (h4re_p1p1Coord_contAt hq1_nz.1 hq1_nz.2)]
    have hc2 : ContinuousAt (fun s : ℂ × ℂ => (R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 0, R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 1)) q1 := by
      have ha : ContinuousAt (fun s : ℂ × ℂ => R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2]) q1 :=
        (by rw [hu_eq]; exact (hR0_aiAn ![u0.1, u0.2] hu0_src).continuousAt : ContinuousAt R0.P.angleInv _).comp hc1
      exact ((continuous_apply 0).continuousAt.comp ha).prodMk ((continuous_apply 1).continuousAt.comp ha)
    exact (by rw [hu_eq, hinv_u0]; exact h4re_p1p1Coord_contAt hw0_nz'.1 hw0_nz'.2 : ContinuousAt (p1p1Coord (O.modPatch R0.P.j) (O.modPatch i)) _).comp hc2
  have hψ_ev : ∀ᶠ q in 𝓝 pt0.1, ((O.modPatch i).1 ≠ (O.modPatch R0.P.j).1 → q.1 ≠ 0) ∧ ((O.modPatch i).2 ≠ (O.modPatch R0.P.j).2 → q.2 ≠ 0) ∧
      (![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] : H3ModQ) ∈ Metric.ball ![R0.P.center.1, R0.P.center.2] R0.P.radius ∧
      ((Obar.modPatch R0.P.i).1 ≠ (Obar.modPatch (chartSwap i)).1 → R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] 0 ≠ 0) ∧
      ((Obar.modPatch R0.P.i).2 ≠ (Obar.modPatch (chartSwap i)).2 → R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] 1 ≠ 0) ∧
      (q, (1 : ℂ)) ∈ W_sq' := by
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 pt0.1, (O.modPatch i).1 ≠ (O.modPatch R0.P.j).1 → q.1 ≠ 0 :=
      if h : (O.modPatch i).1 ≠ (O.modPatch R0.P.j).1 then Filter.Eventually.mono ((isOpen_ne.preimage continuous_fst).mem_nhds (hw0_nz.1 h)) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 pt0.1, (O.modPatch i).2 ≠ (O.modPatch R0.P.j).2 → q.2 ≠ 0 :=
      if h : (O.modPatch i).2 ≠ (O.modPatch R0.P.j).2 then Filter.Eventually.mono ((isOpen_ne.preimage continuous_snd).mem_nhds (hw0_nz.2 h)) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have hc_w : ContinuousAt (fun q : ℂ × ℂ => (![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] : H3ModQ)) pt0.1 :=
      continuousAt_pi.mpr fun a => by fin_cases a <;> [exact continuousAt_fst.comp (h4re_p1p1Coord_contAt hw0_nz.1 hw0_nz.2); exact continuousAt_snd.comp (h4re_p1p1Coord_contAt hw0_nz.1 hw0_nz.2)]
    have h3 := hc_w.eventually (Metric.isOpen_ball.mem_nhds (by dsimp only; rw [hw0_c]; exact hw0_t))
    have hc_a : ContinuousAt (fun q : ℂ × ℂ => R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2]) pt0.1 :=
      (by rw [hw0_c]; exact (hR0_an ![w0.1, w0.2] hw0_t).continuousAt : ContinuousAt R0.P.angle _).comp hc_w
    have h4 : ∀ᶠ q : ℂ × ℂ in 𝓝 pt0.1, (Obar.modPatch R0.P.i).1 ≠ (Obar.modPatch (chartSwap i)).1 → R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] 0 ≠ 0 :=
      if h : (Obar.modPatch R0.P.i).1 ≠ (Obar.modPatch (chartSwap i)).1 then Filter.Eventually.mono (((continuous_apply 0).continuousAt.comp hc_a).eventually (isOpen_ne.mem_nhds (by dsimp only [Function.comp_apply]; rw [hw0_c]; exact hu0_nz.1 h))) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have h5 : ∀ᶠ q : ℂ × ℂ in 𝓝 pt0.1, (Obar.modPatch R0.P.i).2 ≠ (Obar.modPatch (chartSwap i)).2 → R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] 1 ≠ 0 :=
      if h : (Obar.modPatch R0.P.i).2 ≠ (Obar.modPatch (chartSwap i)).2 then Filter.Eventually.mono (((continuous_apply 1).continuousAt.comp hc_a).eventually (isOpen_ne.mem_nhds (by dsimp only [Function.comp_apply]; rw [hw0_c]; exact hu0_nz.2 h))) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have hpt0_1 : (pt0.1, (1 : ℂ)) ∈ W_sq' := by have hsc := (hWsq'.2 pt0 hpt0).2 pt0.2⁻¹ (inv_ne_zero (hWsq'.2 pt0 hpt0).1); rwa [inv_mul_cancel₀ (hWsq'.2 pt0 hpt0).1] at hsc
    have h6 := (continuous_id.prodMk continuous_const).continuousAt.eventually (hWsq'.1.mem_nhds hpt0_1)
    filter_upwards [h1, h2, h3, h4, h5, h6] with q h1 h2 h3 h4 h5 h6; exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨B_t, hBt_sub, hBt_o, hpt0_Bt⟩ := mem_nhds_iff.mp hψ_ev
  have hψ_contOn : ContinuousOn ψ B_t := fun q hq => by
    have ⟨h1, h2, h3, h4, h5, _⟩ := hBt_sub hq
    have hc1 : ContinuousAt (fun z : ℂ × ℂ => (![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).2] : H3ModQ)) q :=
      continuousAt_pi.mpr fun a => by fin_cases a <;> [exact continuousAt_fst.comp (h4re_p1p1Coord_contAt h1 h2); exact continuousAt_snd.comp (h4re_p1p1Coord_contAt h1 h2)]
    have hc2 : ContinuousAt (fun z : ℂ × ℂ => (R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).2] 0, R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).2] 1)) q := by
      have ha : ContinuousAt (fun z : ℂ × ℂ => R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) z).2]) q :=
        ContinuousAt.comp (g := R0.P.angle) (hR0_an _ h3).continuousAt hc1
      exact ((continuous_apply 0).continuousAt.comp ha).prodMk ((continuous_apply 1).continuousAt.comp ha)
    exact ((h4re_p1p1Coord_contAt h4 h5).comp hc2).continuousWithinAt
  have hψInv_ev : ∀ᶠ s in 𝓝 q1, ((Obar.modPatch (chartSwap i)).1 ≠ (Obar.modPatch R0.P.i).1 → s.1 ≠ 0) ∧ ((Obar.modPatch (chartSwap i)).2 ≠ (Obar.modPatch R0.P.i).2 → s.2 ≠ 0) ∧
      (![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] : H3ModQ) ∈ R0.P.source ∧
      ((O.modPatch R0.P.j).1 ≠ (O.modPatch i).1 → R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 0 ≠ 0) ∧
      ((O.modPatch R0.P.j).2 ≠ (O.modPatch i).2 → R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 1 ≠ 0) ∧
      ψInv s ∈ B_t ∧ (s, (1 : ℂ)) ∈ Obar.modDom 0 (chartSwap i) := by
    have h1 : ∀ᶠ s : ℂ × ℂ in 𝓝 q1, (Obar.modPatch (chartSwap i)).1 ≠ (Obar.modPatch R0.P.i).1 → s.1 ≠ 0 :=
      if h : (Obar.modPatch (chartSwap i)).1 ≠ (Obar.modPatch R0.P.i).1 then Filter.Eventually.mono ((isOpen_ne.preimage continuous_fst).mem_nhds (hq1_nz.1 h)) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have h2 : ∀ᶠ s : ℂ × ℂ in 𝓝 q1, (Obar.modPatch (chartSwap i)).2 ≠ (Obar.modPatch R0.P.i).2 → s.2 ≠ 0 :=
      if h : (Obar.modPatch (chartSwap i)).2 ≠ (Obar.modPatch R0.P.i).2 then Filter.Eventually.mono ((isOpen_ne.preimage continuous_snd).mem_nhds (hq1_nz.2 h)) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have hc_u : ContinuousAt (fun s : ℂ × ℂ => (![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] : H3ModQ)) q1 :=
      continuousAt_pi.mpr fun a => by fin_cases a <;> [exact continuousAt_fst.comp (h4re_p1p1Coord_contAt hq1_nz.1 hq1_nz.2); exact continuousAt_snd.comp (h4re_p1p1Coord_contAt hq1_nz.1 hq1_nz.2)]
    have h3 := hc_u.eventually (hR0_srcO.mem_nhds (by dsimp only; rw [hu_eq]; exact hu0_src))
    have hc_ai : ContinuousAt (fun s : ℂ × ℂ => R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2]) q1 :=
      (by rw [hu_eq]; exact (hR0_aiAn ![u0.1, u0.2] hu0_src).continuousAt : ContinuousAt R0.P.angleInv _).comp hc_u
    have h4 : ∀ᶠ s : ℂ × ℂ in 𝓝 q1, (O.modPatch R0.P.j).1 ≠ (O.modPatch i).1 → R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 0 ≠ 0 :=
      if h : (O.modPatch R0.P.j).1 ≠ (O.modPatch i).1 then Filter.Eventually.mono (((continuous_apply 0).continuousAt.comp hc_ai).eventually (isOpen_ne.mem_nhds (by dsimp only [Function.comp_apply]; rw [hu_eq, hinv_u0]; exact hw0_nz'.1 h))) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have h5 : ∀ᶠ s : ℂ × ℂ in 𝓝 q1, (O.modPatch R0.P.j).2 ≠ (O.modPatch i).2 → R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 1 ≠ 0 :=
      if h : (O.modPatch R0.P.j).2 ≠ (O.modPatch i).2 then Filter.Eventually.mono (((continuous_apply 1).continuousAt.comp hc_ai).eventually (isOpen_ne.mem_nhds (by dsimp only [Function.comp_apply]; rw [hu_eq, hinv_u0]; exact hw0_nz'.2 h))) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have h6 := hψInv_cont.eventually (hBt_o.mem_nhds (h0_inv.symm ▸ hpt0_Bt))
    have hq1_dom : (q1, (1 : ℂ)) ∈ Obar.modDom 0 (chartSwap i) := by
      have hsc := (h4re_conjModDom_conic (hM.1 (chartSwap i)).2 (q1, pt0.2) ((h4re_obar_modDom O (chartSwap i) _).mp hq1_src.1)).2 pt0.2⁻¹ (inv_ne_zero (hWsq'.2 pt0 hpt0).1)
      rw [inv_mul_cancel₀ (hWsq'.2 pt0 hpt0).1] at hsc; exact (h4re_obar_modDom O (chartSwap i) _).mpr hsc
    have hObar_open : IsOpen (Obar.modDom 0 (chartSwap i)) := by simpa only [Obar, conjOpTuple, h4re_sigma_zero] using h4re_conjModDom_open (hM.1 (chartSwap i)).1
    have h7 := (continuous_id.prodMk continuous_const).continuousAt.eventually (hObar_open.mem_nhds hq1_dom)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with s h1 h2 h3 h4 h5 h6 h7; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨B_s, hBs_sub, hBs_o, hq1_Bs⟩ := mem_nhds_iff.mp hψInv_ev
  let B_t2 : Set (ℂ × ℂ) := B_t ∩ ψ ⁻¹' B_s
  have hBt2_o : IsOpen B_t2 := hψ_contOn.isOpen_inter_preimage hBt_o hBs_o
  have hpt0_Bt2 : pt0.1 ∈ B_t2 := ⟨hpt0_Bt, by rw [Set.mem_preimage, hψ0]; exact hq1_Bs⟩
  have hψ_ψInv : ∀ s ∈ B_s, ψ (ψInv s) = s := fun s hs => by
    have ⟨_, _, h3, _, _, _, _⟩ := hBs_sub hs; have hw := (hR0_aiPr _ h3).2
    dsimp only [ψ, ψInv]; rw [h4re_p1p1Coord_invol (O.modPatch R0.P.j) (O.modPatch i)]
    have he1 : (![R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 0, R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 1] : H3ModQ) = R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] := by funext a; fin_cases a <;> rfl
    rw [he1, hw]; exact h4re_p1p1Coord_invol (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | pt.1 ∈ B_t2 ∧ pt.2 ≠ 0}
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | pt.1 ∈ B_s ∧ pt.2 ≠ 0}
  have hWt_o : IsOpen W_t := (hBt2_o.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hWt_c : ∀ pt ∈ W_t, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_t := fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hWs_o : IsOpen W_s := (hBs_o.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hWs_c : ∀ pt ∈ W_s, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s := fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hWt_sub : W_t ⊆ W_sq' := fun pt hpt => by have h1 := (hBt_sub hpt.1.1).2.2.2.2.2; have h2 := (hWsq'.2 _ h1).2 pt.2 hpt.2; rwa [mul_one] at h2
  have hmap_Bt : ∀ q ∈ B_t, AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 (ψ q)) (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q) := fun q hq => by
    have ⟨h1, h2, h3, h4, h5, _⟩ := hBt_sub hq; have hm := hJ0 ▸ (hR0_angPr _ h3).2.2
    have hQ2 := hSky2.1 _ _ _ _ _ _ (h4re_p1p1Coord_inv h1 h2).2.2
    have hQ1 := hSky1.1 _ _ _ _ _ _ (h4re_p1p1Coord_inv (z := (R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] 0, R0.P.angle ![(p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).1, (p1p1Coord (O.modPatch i) (O.modPatch R0.P.j) q).2] 1)) h4 h5).2.2
    obtain ⟨p0, hp1, hpV, hp2⟩ := hm; exact ⟨p0, h4re_atlasSame_trans hAt1 (h4re_atlasSame_symm hAt1 hQ1) hp1, hpV, h4re_atlasSame_trans hAt2 hp2 (h4re_atlasSame_symm hAt2 hQ2)⟩
  have hmap_Bs : ∀ s ∈ B_s, AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 s) (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (ψInv s)) := fun s hs => by
    have ⟨h1, h2, h3, h4, h5, _, _⟩ := hBs_sub hs; have hw := hR0_aiPr _ h3; have hm := hJ0 ▸ (hR0_angPr _ hw.1).2.2; rw [hw.2] at hm
    have hQ1 := hSky1.1 _ _ _ _ _ _ (h4re_p1p1Coord_inv h1 h2).2.2
    have hQ2 := hSky2.1 _ _ _ _ _ _ (h4re_p1p1Coord_inv (z := (R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 0, R0.P.angleInv ![(p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).1, (p1p1Coord (Obar.modPatch (chartSwap i)) (Obar.modPatch R0.P.i) s).2] 1)) h4 h5).2.2
    obtain ⟨p0, hp1, hpV, hp2⟩ := hm; exact ⟨p0, h4re_atlasSame_trans hAt1 hQ1 hp1, hpV, h4re_atlasSame_trans hAt2 hp2 hQ2⟩
  have hWs_dsrc : W_s ⊆ opCompModDsrcV2 Obar O J_rev (chartSwap i) i := fun pt hpt => by
    have hs := hBs_sub hpt.1; have hpt_t : (ψInv pt.1, pt.2) ∈ W_sq' := by have h1 := (hBt_sub hs.2.2.2.2.2.1).2.2.2.2.2; have h2 := (hWsq'.2 _ h1).2 pt.2 hpt.2; rwa [mul_one] at h2
    have hsq_t := hWsq_sub hpt_t; have hm := hmap_Bs pt.1 hpt.1
    have hdom_s : pt ∈ Obar.modDom 0 (chartSwap i) := by
      have hsc := (h4re_conjModDom_conic (hM.1 (chartSwap i)).2 (pt.1, 1) ((h4re_obar_modDom O (chartSwap i) _).mp hs.2.2.2.2.2.2)).2 pt.2 hpt.2
      rw [mul_one] at hsc; exact (h4re_obar_modDom O (chartSwap i) _).mpr hsc
    have hIn_s : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 pt.1) (chartSwap i) := by
      rw [h4re_obar_Q_patch, h4re_obar_inChart]; exact ((hM.2.1 (chartSwap i) (conjAngular pt.1) (star pt.2)).mp ((h4re_obar_modDom O (chartSwap i) pt).mp hdom_s)).2
    have hyV := hR.2.2.1 _ _ pt.1 (chartSwap i) hIn_s
    have hfc := h4re_atlasMapsTo_coord hAt1 hAt2 (h4re_R_f hR) hIn_s hyV hsq_t.2.1 hm
    have hu_ne := ((h4re_R_unit hR) (chartSwap i) _ i hyV hfc.1).1
    have hdt_sc : f1ContactToPhase (atlasCoord O.phiY (J_rev.f (chartSwap i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 pt.1) (chartSwap i))) i) ((J_rev.unit (chartSwap i) i (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 pt.1) (chartSwap i)))⁻¹ * pt.2) ∈ opCompDtgt Obar O J_rev (chartSwap i) i := by
      rw [hfc.2]; have h1 := (interior_subset hsq_t.2.2.2).1; have hsc := (hDtgt (chartSwap i)).2.1 _ (by simpa only [hswap i] using h1) _ (inv_ne_zero hu_ne)
      simpa only [hswap i, h4re_f1ContactToPhase_smul] using hsc
    exact ⟨⟨hdom_s, hIn_s, hyV, hfc.1, hdt_sc⟩, ψInv pt.1, hsq_t.1.1, hJ0.symm ▸ hm⟩
  refine ⟨W_s, W_t, hWt_sub, ⟨hpt0_Bt2, (hWsq'.2 pt0 hpt0).1⟩,
    ⟨hWs_o, hWs_c, hWs_dsrc, hWt_o, hWt_c, fun _ h => (hWsq_sub (hWt_sub h)).1, fun pt hpt => ⟨ψ pt.1, ⟨hpt.1.2, hpt.2⟩, hJ0.symm ▸ hmap_Bt pt.1 hpt.1.1⟩⟩, ?_⟩
  have hmap_conj : ∀ s ∈ B_s, AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f
      (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular (ψInv s))) (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) := fun s hs => by
    have hs_b := hBs_sub hs
    have hsq_t := hWsq_sub (hBt_sub hs_b.2.2.2.2.2.1).2.2.2.2.2
    have hsq_in := interior_subset hsq_t.2.2.2
    set p_s := Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 s
    set p_t := O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (ψInv s)
    set q := f1ContactToPhase (atlasCoord O.phiY p_t i) 1
    set q1 := opCompPhaseMap Obar J_rev (chartSwap i) i q
    have hq_c : f1PhaseToContact q = atlasCoord O.phiY p_t i := h4re_f1PhaseToContact_contactToPhase _ one_ne_zero
    have hIn_s : AtlasInChart Obar.OY p_s (chartSwap i) := by
      rw [show p_s = conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) from h4re_obar_Q_patch O (chartSwap i) s, h4re_obar_inChart]
      exact ((hM.2.1 (chartSwap i) (conjAngular s) (star (1 : ℂ))).mp ((h4re_obar_modDom O (chartSwap i) (s, 1)).mp hs_b.2.2.2.2.2.2)).2
    have hm_inv : AtlasMapsTo O.OY O.phiY Obar.OY Obar.phiY J_rev.Vtgt J_rev.fInv p_t p_s := (h4re_R_toInv hR) _ _ (hmap_Bs s hs)
    have hfc_inv := h4re_atlasMapsTo_coord hAt2 hAt1 (h4re_R_fInv hR) hsq_t.2.1 (hq_c ▸ hsq_in.1.2.1) hIn_s hm_inv
    have hq1_0 : q1.2 0 ≠ 0 := fun h0 => ((h4re_O_p0 hO) (chartSwap i)).1 hsq_in.2.1.1 (by change star (q1.2 0) = 0; rw [h0, star_zero])
    have hq1_c : f1PhaseToContact q1 = atlasCoord Obar.phiY p_s (chartSwap i) := by
      have h1 : f1PhaseToContact q1 = atlasCoord Obar.phiY (J_rev.fInv (i, f1PhaseToContact q)) (chartSwap i) := h4re_f1PhaseToContact_contactToPhase _ hq1_0
      rw [h1, hq_c, hfc_inv.2]
    have hq1_conj_c : f1PhaseToContact (conjVec q1.1, conjVec q1.2) = atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) (chartSwap i) := by
      rw [h4re_f1PhaseToContact_conj, hq1_c]
      have hp_eq : p_s = conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) := h4re_obar_Q_patch O (chartSwap i) s
      rw [hp_eq, h4re_obar_coord, h4re_conjVec_invol]
    have hq_conj_c : f1PhaseToContact (conjVec q.1, conjVec q.2) = atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular (ψInv s))) i := by
      rw [h4re_f1PhaseToContact_conj, hq_c, h4re_obar_Q_patch, h4re_conjAngular_invol, h4re_obar_coord]
    have hinv_p0 : (opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec q1.1, conjVec q1.2)).2 0 ≠ 0 := by
      rw [hsq_in.2.2]; change star (q.2 0) ≠ 0; rw [h4re_f1ContactToPhase_p0, star_one]; exact one_ne_zero
    have hinv_lhs : f1PhaseToContact (opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec q1.1, conjVec q1.2)) =
        atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact (conjVec q1.1, conjVec q1.2))) i := h4re_f1PhaseToContact_contactToPhase _ hinv_p0
    have hinv_c : atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) (chartSwap i))) i =
        atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular (ψInv s))) i := by
      rw [← hq1_conj_c, ← hinv_lhs, hsq_in.2.2, hq_conj_c]
    have hIn_fInv : AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) (chartSwap i))) i := hq1_conj_c ▸ hsq_in.2.1.2.2.1
    have hIn_t' : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular (ψInv s))) i := by
      rw [h4re_obar_Q_patch, h4re_conjAngular_invol, h4re_obar_inChart]; exact hsq_t.2.1
    have hIn_s' : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) (chartSwap i) := by
      rw [show p_s = conjAtlasPt (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) from h4re_obar_Q_patch O (chartSwap i) s, h4re_obar_inChart] at hIn_s; exact hIn_s
    have hsame_inv : AtlasSame Obar.OY Obar.phiY (J_rev.fInv (chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) (chartSwap i)))
        (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular (ψInv s))) := by
      have hch := h4re_atlasSame_chart (phi := Obar.phiY) hIn_fInv; rw [hinv_c] at hch
      exact h4re_atlasSame_trans hAt1 hch (h4re_atlasSame_symm hAt1 (h4re_atlasSame_chart hIn_t'))
    exact (h4re_R_ofInv hR) _ _ ⟨(chartSwap i, atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (conjAngular s)) (chartSwap i)),
      h4re_atlasSame_chart hIn_s', hq1_conj_c ▸ hsq_in.2.1.2.1, hsame_inv⟩
  refine ⟨h4re_conjModDom_open hWt_o, h4re_conjModDom_conic hWt_c, fun pt hpt => by simpa only [opConjModDom, Set.mem_ofPred_eq, h4re_conjAngular_invol, star_star] using (hWsq_sub (hWt_sub hpt)).2.2.1,
    h4re_conjModDom_open hWs_o, h4re_conjModDom_conic hWs_c, fun pt hpt => ?_, fun pt hpt => ⟨conjAngular (ψInv (conjAngular pt.1)),
      ⟨by change conjAngular (conjAngular (ψInv (conjAngular pt.1))) ∈ B_t2; rw [h4re_conjAngular_invol]; exact ⟨(hBs_sub hpt.1).2.2.2.2.2.1, by change ψ (ψInv (conjAngular pt.1)) ∈ B_s; rw [hψ_ψInv _ hpt.1]; exact hpt.1⟩, hpt.2⟩,
      by simpa only [h4re_conjAngular_invol, hJ0] using hmap_conj (conjAngular pt.1) hpt.1⟩⟩
  have hs := hBs_sub hpt.1; have hpt_t : (ψInv (conjAngular pt.1), star pt.2) ∈ W_sq' := by have h1 := (hBt_sub hs.2.2.2.2.2.1).2.2.2.2.2; have h2 := (hWsq'.2 _ h1).2 (star pt.2) hpt.2; rwa [mul_one] at h2
  have hsq_t := hWsq_sub hpt_t; have hm_c := hmap_conj (conjAngular pt.1) hpt.1; rw [h4re_conjAngular_invol] at hm_c
  have hdom_t : pt ∈ O.modDom 0 (chartSwap i) := by
    have h1 := (h4re_obar_modDom O (chartSwap i) _).mp hs.2.2.2.2.2.2; rw [h4re_conjAngular_invol, star_one] at h1
    have hsc := ((hM.1 (chartSwap i)).2 (pt.1, 1) h1).2 pt.2 (star_ne_zero.mp hpt.2); rwa [mul_one] at hsc
  have hIn_t : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) (chartSwap i) := ((hM.2.1 (chartSwap i) pt.1 pt.2).mp hdom_t).2
  have hq_dsrc := hsq_t.2.2.1; have hIn_s : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 (conjAngular (ψInv (conjAngular pt.1)))) i := hq_dsrc.1.2.1
  have hyV_s := hR.2.2.1 _ _ _ i hIn_s; have hfc := h4re_atlasMapsTo_coord hAt1 hAt2 (h4re_R_f hR) hIn_s hyV_s hIn_t hm_c
  have hu_ne := ((h4re_R_unit hR) i _ (chartSwap i) hyV_s hfc.1).1
  have hdt_t : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) (chartSwap i)) pt.2 ∈ opCompDtgt Obar O J_rev i (chartSwap i) := by
    have h1 := hq_dsrc.1.2.2.2.2; rw [hfc.2, star_star] at h1; have hsc := (hDtgt i).2.1 _ h1 (J_rev.unit i (chartSwap i) _) hu_ne
    dsimp only [Obar, J_rev] at hsc hu_ne ⊢; rw [h4re_f1ContactToPhase_smul, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul] at hsc; exact hsc
  exact ⟨⟨hJ0.symm ▸ hdom_t, hJ0.symm ▸ hIn_t, hJ0.symm ▸ hdt_t⟩, conjAngular (ψInv (conjAngular pt.1)), by simpa only [star_star] using hq_dsrc.1, hJ0.symm ▸ hm_c⟩

private lemma h4re_gc_mod_sq (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hDtgt : ∀ i, IsOpen (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧ f1IsConic (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      ContinuousOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) ∧
      Set.InjOn (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)))
    (hZ'_u : ∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i))) (i : ι) :
    let ZOp' : ι → F1ZSym := fun k => f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap k)) (JOp (chartSwap k) (f1ZConj (P k)))) (ZOp k)
    let jMod' : ι → OpModSec → OpModSec := fun k v => O.modAct 0 (chartSwap k) (P k) (jMod k v)
    ∀ W_sq', (IsOpen W_sq' ∧ ∀ pt ∈ W_sq', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq') →
      W_sq' ⊆ opRealDmodSqV2 O J_aff chartSwap i → ∀ d v, opModIsAnalytic d W_sq' v →
        opModEqOn W_sq' (jMod' (chartSwap i) (opModSecConj (jMod' i (opModSecConj v)))) (O.modAct 0 i (ZOp' i) v) := by
  intro ZOp' jMod' W_sq' hWsq' hWsq_sub d v hv r pt0 hpt0
  let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
  have hswap := hR.2.1; have hM := h4re_modAt0 hO; have hJ0 : J_rev.base 0 = 0 := (h4re_R_J0 hR); have hZu := hZ'_u i
  obtain ⟨W_s, W_t, hWt_sub, hpt0_Wt, hPair_ci, hPair_i⟩ := h4re_gc_mod_sq_nbhd hG5d hO hR hDtgt i W_sq' hWsq' hWsq_sub pt0 hpt0
  have hWs_o := hPair_ci.1; have hWs_c := hPair_ci.2.1; have hWs_dsrc := hPair_ci.2.2.1
  have hWt_o := hPair_ci.2.2.2.1; have hWt_c := hPair_ci.2.2.2.2.1
  have hv_Wt : opModIsAnalytic d W_t v := h4re_mod_an_mono hWt_o hWt_c hWt_sub hv
  have hv_c : opModIsAnalytic d (opConjModDom W_t) (opModSecConj v) := hTrans.1.2.2.1 d W_t v hv_Wt
  have hjv_c : opModIsAnalytic d (opConjModDom W_s) (jMod i (opModSecConj v)) := (((h4re_R_mod hR) i).1 _ _ hPair_i).2.2.2 d _ hv_c
  have hWs_inv : opConjModDom (opConjModDom W_s) = W_s := by ext ⟨q, t⟩; simp only [opConjModDom, Set.mem_ofPred_eq, h4re_conjAngular_invol, star_star]
  have hcjv : opModIsAnalytic d W_s (opModSecConj (jMod i (opModSecConj v))) := hWs_inv ▸ hTrans.1.2.2.1 d (opConjModDom W_s) _ hjv_c
  have hL_s : OpModDomLiftsInto Obar 0 (chartSwap i) (Obar.UOp (chartSwap i)) W_s :=
    ⟨h4re_conjPhase_open (hO.1.1 (chartSwap i)).1, h4re_conjPhase_conic (hO.1.1 (chartSwap i)).2, Subset.rfl, hWs_o, hWs_c, fun _ h => (hWs_dsrc h).1.1, fun pt hpt => ⟨(hWs_dsrc hpt).1.2.1, by
      have h0 := hM.2.2.1 (chartSwap i) (conjAngular pt.1, star pt.2) ((h4re_obar_modDom O (chartSwap i) pt).mp (hWs_dsrc hpt).1.1)
      change (conjVec (f1ContactToPhase (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 pt.1) (chartSwap i)) pt.2).1,
        conjVec (f1ContactToPhase (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch (chartSwap i)).1 (Obar.modPatch (chartSwap i)).2 pt.1) (chartSwap i)) pt.2).2) ∈ O.UOp (chartSwap i)
      rw [h4re_obar_Q_patch, h4re_obar_coord, h4re_contactToPhase_conj, h4re_conjVec_invol]; exact h0⟩⟩
  have hL_t : OpModDomLiftsInto O 0 i (opRealDsqV2 O J_aff chartSwap i) W_t :=
    ⟨hZu.1.2.1, hZu.1.2.2.1, fun _ h => (interior_subset h).1.1, hWt_o, hWt_c, fun _ h => hJ0 ▸ (hWsq_sub (hWt_sub h)).1.1.1, fun _ h => ⟨(hWsq_sub (hWt_sub h)).2.1, (hWsq_sub (hWt_sub h)).2.2.2⟩⟩
  have hSemi_ci : opModEqOn W_t (jMod (chartSwap i) (Obar.modAct 0 (chartSwap i) (f1ZConj (P i)) (opModSecConj (jMod i (opModSecConj v))))) (O.modAct 0 i (JOp (chartSwap i) (f1ZConj (P i))) (jMod (chartSwap i) (opModSecConj (jMod i (opModSecConj v))))) := by
    simpa only [hswap i] using ((h4re_R_mod hR) (chartSwap i)).2.2.1 (Obar.UOp (chartSwap i)) (opRealDsqV2 O J_aff chartSwap i) W_s W_t (by simpa only [hswap i] using hPair_ci) hL_s (by simpa only [hswap i] using hL_t) (fun _ h => by simpa only [hswap i] using (interior_subset h).1) (fun _ h => by rw [hswap i]; exact (interior_subset h).2.1.1) 0 d (f1ZConj (P i)) _ (hC2a.2.1.1 0 _ _ (hP i).1) hcjv
  have hSq_Wt := ((h4re_R_mod hR) i).2.2.2 W_t ⟨hWt_o, hWt_c⟩ (hWt_sub.trans hWsq_sub) d v hv_Wt
  have hPc_sq := h4re_an_mono hZu.1.2.1 hZu.1.2.2.1 (fun _ h => (interior_subset h).1.1) (by simpa only [hswap i] using (hP (chartSwap i)).1)
  have hJc_sq : f1IsLocalOpMap (Obar.UOp (chartSwap i)) (opRealDsqV2 O J_aff chartSwap i) (JOp (chartSwap i)) (fun f q => f (opCompPhaseMap Obar J_rev (chartSwap i) i q)) := by
    simpa only [hswap i] using ((h4re_R_op hR) (chartSwap i)).1 (Obar.UOp (chartSwap i)) _ (h4re_conjPhase_open (hO.1.1 (chartSwap i)).1) (h4re_conjPhase_conic (hO.1.1 (chartSwap i)).2) Subset.rfl hZu.1.2.1 hZu.1.2.2.1 (fun _ h => by simpa only [hswap i] using (interior_subset h).1) (fun _ h => by rw [hswap i]; exact (interior_subset h).2.1.1)
  have hJP_sq := (hJc_sq.2.2.2.2.1 0 _ (hC2a.2.1.1 0 _ _ (hP i).1)).1; have hZ1_sq := ((h4re_R_op hR) i).2.1
  have hAct1 := (h4re_M_act hM) i _ W_t 0 d _ _ _ _ hL_t hJP_sq hJP_sq (by simpa only [hswap i] using (((h4re_R_mod hR) (chartSwap i)).1 _ _ (by simpa only [hswap i] using hPair_ci)).2.2.2 d _ hcjv) ((zero_add d) ▸ (h4re_M_cong hM) i _ W_t 0 d (ZOp i) v hL_t hZ1_sq hv_Wt) (h4re_eqOn_refl _) hSq_Wt
  have hConj_act : opModSecConj (jMod' i (opModSecConj v)) = Obar.modAct 0 (chartSwap i) (f1ZConj (P i)) (opModSecConj (jMod i (opModSecConj v))) := by
    have h0 := hTrans.1.2.2.2 O (chartSwap i) (f1ZConj (P i)) (opModSecConj (jMod i (opModSecConj v)))
    have hPcc : f1ZConj (f1ZConj (P i)) = P i := hG5d.1.1 (P i)
    have hvc : opModSecConj (opModSecConj (jMod i (opModSecConj v))) = jMod i (opModSecConj v) := by funext k q t; simp only [opModSecConj, h4re_conjAngular_invol, star_star]
    rw [hPcc, hvc] at h0; exact h0.symm
  have hAll : opModEqOn W_t (jMod' (chartSwap i) (opModSecConj (jMod' i (opModSecConj v)))) (O.modAct 0 i (ZOp' i) v) := by
    change opModEqOn W_t (O.modAct 0 (chartSwap (chartSwap i)) (P (chartSwap i)) (jMod (chartSwap i) (opModSecConj (jMod' i (opModSecConj v))))) _
    rw [hswap i, hConj_act]
    have hA_an : opModIsAnalytic d W_t (jMod (chartSwap i) (Obar.modAct 0 (chartSwap i) (f1ZConj (P i)) (opModSecConj (jMod i (opModSecConj v))))) := by
      simpa only [hswap i] using (((h4re_R_mod hR) (chartSwap i)).1 _ _ (by simpa only [hswap i] using hPair_ci)).2.2.2 d _ ((zero_add d) ▸ h4re_conjModAt0_act hTrans hC2a hO (chartSwap i) _ W_s 0 d _ _ hL_s (hC2a.2.1.1 0 _ _ (hP i).1) hcjv)
    have hB_an : opModIsAnalytic d W_t (O.modAct 0 i (JOp (chartSwap i) (f1ZConj (P i))) (O.modAct 0 i (ZOp i) v)) :=
      (zero_add d) ▸ (h4re_M_cong hM) i _ W_t 0 d _ _ hL_t hJP_sq ((zero_add d) ▸ (h4re_M_cong hM) i _ W_t 0 d (ZOp i) v hL_t hZ1_sq hv_Wt)
    exact h4re_modEq_trans ((h4re_M_act hM) i _ W_t 0 d _ _ _ _ hL_t hPc_sq hPc_sq hA_an hB_an (h4re_eqOn_refl _) (h4re_modEq_trans hSemi_ci hAct1))
      (h4re_modEq_trans ((h4re_M_act hM) i _ W_t 0 d _ _ _ _ hL_t hPc_sq hPc_sq hB_an ((zero_add d) ▸ (h4re_M_cong hM) i _ W_t 0 d _ v hL_t (h4re_prod_an hF1 hJP_sq hZ1_sq) hv_Wt) (h4re_eqOn_refl _) (h4re_modEq_symm ((h4re_M_mul hM) i _ W_t 0 0 d _ _ v hL_t hJP_sq hZ1_sq hv_Wt)))
        (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hM) i _ W_t 0 0 d _ _ v hL_t hPc_sq (h4re_prod_an hF1 hJP_sq hZ1_sq) hv_Wt))
          ((h4re_M_act hM) i _ W_t 0 d _ _ _ _ hL_t (h4re_prod_an hF1 hPc_sq (h4re_prod_an hF1 hJP_sq hZ1_sq)) hZu.1 hv_Wt hv_Wt (h4re_eqOn_symm (h4re_prod_assoc hF1 hPc_sq hJP_sq hZ1_sq)) (h4re_modEq_refl _))))
  exact hAll r pt0 hpt0_Wt

private lemma h4re_gc_mod_ov (hF1 : T_f_1_local_model_and_finite_descent_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hT'_u : ∀ i j, g5IsNormalizedUnitary (opCompDov (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i j (chartSwap i) (chartSwap j)) (f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j))))) (i j : ι) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    let TOp' : ι → ι → F1ZSym := fun a b => f1ZProd 0 0 (f1ZProd 0 0 (P a) (TOp a b)) (f1ZAdjoint 0 (O.phiOp (chartSwap a) (chartSwap b) (P b)))
    let jMod' : ι → OpModSec → OpModSec := fun k v => O.modAct 0 (chartSwap k) (P k) (jMod k v)
    ∀ W_src W_ov, (IsOpen W_src ∧ ∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 Obar O J_rev j (chartSwap j) ∩ opModDomOv Obar 0 j i →
      (IsOpen W_ov ∧ ∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 Obar O J_rev i j (chartSwap i) (chartSwap j) →
      (∀ pt ∈ W_ov, ∀ q1 : ℂ × ℂ, AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q1) (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) →
        (p1p1Coord (Obar.modPatch i) (Obar.modPatch j) q1, pt.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (jMod' i (Obar.tauMod 0 i j v)) (O.modAct 0 (chartSwap i) (TOp' i j) (O.tauMod 0 (chartSwap i) (chartSwap j) (jMod' j v))) := by
  intro Obar J_rev TOp' jMod' W_src W_ov hWso hWss hWovo hWovs hWmap d v hv
  have hM := h4re_modAt0 hO; have hJ0 : J_rev.base 0 = 0 := (h4re_R_J0 hR)
  have hAt1 : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.1
  have hAt2 : IsHoloAtlas 5 O.UY O.OY O.phiY := (h4re_calObj hO).1.1
  have hTu := hT'_u i j
  have hT_dov := (h4re_R_ov hR) i j; have hDov_o := hT_dov.1.2.1; have hDov_c := hT_dov.1.2.2.1
  have hL_ov : OpModDomLiftsInto O 0 (chartSwap i) (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) W_ov :=
    ⟨hDov_o, hDov_c, fun _ h => ((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 h.1, hWovo.1, hWovo.2, fun _ h => hJ0 ▸ (hWovs h).1.1.1, fun _ h => ⟨hJ0 ▸ (hWovs h).1.1.2.1, hJ0 ▸ (hWovs h).1.2.2.2.2.2⟩⟩
  let W_j : Set ((ℂ × ℂ) × ℂ) := {pt ∈ opModDomOv O 0 (chartSwap j) (chartSwap i) | (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) pt.1, pt.2) ∈ W_ov}
  have hWj_o : IsOpen W_j := by
    rw [isOpen_iff_mem_nhds]; intro pt ⟨hov, hpt_ov⟩
    have hnz1 : (O.modPatch (chartSwap j)).1 ≠ (O.modPatch (chartSwap i)).1 → pt.1.1 ≠ 0 := hov.2.1
    have hnz2 : (O.modPatch (chartSwap j)).2 ≠ (O.modPatch (chartSwap i)).2 → pt.1.2 ≠ 0 := hov.2.2.1
    have hc_p : ContinuousAt (fun x : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) x.1, x.2)) pt :=
      ((h4re_p1p1Coord_contAt hnz1 hnz2).comp continuousAt_fst).prodMk continuousAt_snd
    have hev_ov := hc_p.eventually (hWovo.1.mem_nhds hpt_ov)
    have hev_dom := (hM.1 (chartSwap j)).1.mem_nhds hov.1
    have hev_nz1 : ∀ᶠ x : (ℂ × ℂ) × ℂ in 𝓝 pt, (O.modPatch (chartSwap j)).1 ≠ (O.modPatch (chartSwap i)).1 → x.1.1 ≠ 0 :=
      if h : (O.modPatch (chartSwap j)).1 ≠ (O.modPatch (chartSwap i)).1 then Filter.Eventually.mono ((isOpen_ne.preimage (continuous_fst.comp continuous_fst)).mem_nhds (hnz1 h)) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    have hev_nz2 : ∀ᶠ x : (ℂ × ℂ) × ℂ in 𝓝 pt, (O.modPatch (chartSwap j)).2 ≠ (O.modPatch (chartSwap i)).2 → x.1.2 ≠ 0 :=
      if h : (O.modPatch (chartSwap j)).2 ≠ (O.modPatch (chartSwap i)).2 then Filter.Eventually.mono ((isOpen_ne.preimage (continuous_snd.comp continuous_fst)).mem_nhds (hnz2 h)) fun _ hx _ => hx else Eventually.of_forall fun _ hn => (h hn).elim
    filter_upwards [hev_ov, hev_dom, hev_nz1, hev_nz2] with x hx_ov hx_dom hx1 hx2
    have hx_sub := hWovs hx_ov; have hx_inv := h4re_p1p1Coord_inv hx1 hx2
    have hx_same := (h4re_calObj hO).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hx_inv.2.2
    have hIn_j := ((hM.2.1 (chartSwap j) x.1 x.2).mp hx_dom).2
    have hIn_i : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap j)).1 (O.modPatch (chartSwap j)).2 x.1) (chartSwap i) :=
      (h4re_atlasSame_trans hAt2 hx_same (h4re_atlasSame_chart (hJ0 ▸ hx_sub.1.1.2.1))).1
    have hOop_ji : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap j)).1 (O.modPatch (chartSwap j)).2 x.1) (chartSwap j)) x.2 ∈ O.OOp (chartSwap j) (chartSwap i) := by
      have hci := hJ0 ▸ hx_sub.1.2.2.2.2.2; have hsym := ((h4re_O_symp hO) (chartSwap i) (chartSwap j)).2 hci.1
      have hcoord : atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap j)).1 (O.modPatch (chartSwap j)).2 x.1) (chartSwap j) = O.phiY (chartSwap i) (chartSwap j) (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) x.1)) (chartSwap i)) := by
        have hs := h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart (hJ0 ▸ hx_sub.1.1.2.1))) (h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 hx_same) (h4re_atlasSame_chart hIn_j)); exact hs.2.symm
      have hpc : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) x.1)) (chartSwap i)) x.2) =
          atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) x.1)) (chartSwap i) :=
        h4re_f1PhaseToContact_contactToPhase _ (hWovo.2 _ hx_ov).1
      have hne : O.cY (chartSwap i) (chartSwap j) (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) x.1)) (chartSwap i)) ≠ 0 :=
        (h4re_c_inv (h4re_calObj hO) (j := chartSwap j) (y2 := O.phiY (chartSwap i) (chartSwap j) _) ⟨hpc ▸ ((h4re_O_symp hO) (chartSwap i) (chartSwap j)).1 hci.1, rfl⟩).2.1
      have hsc := ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.1 _ hsym _ hne
      dsimp only [f1ContactSymplect] at hsc
      rw [hpc, h4re_f1ContactToPhase_p0, h4re_f1ContactToPhase_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← hcoord] at hsc
      exact hsc
    exact ⟨⟨hx_dom, hx1, hx2, hIn_j, hIn_i, hOop_ji, hJ0 ▸ hx_sub.1.1.1⟩, hx_ov⟩
  have hWj_c : ∀ pt ∈ W_j, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_j := fun pt ⟨hov, hpt_ov⟩ =>
    ⟨(hWovo.2 _ hpt_ov).1, fun c hc => ⟨⟨((hM.1 (chartSwap j)).2 _ hov.1).2 c hc, hov.2.1, hov.2.2.1, hov.2.2.2.1, hov.2.2.2.2.1,
      by simpa only [h4re_f1ContactToPhase_smul] using ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.1 _ hov.2.2.2.2.2.1 c hc, ((hM.1 (chartSwap i)).2 _ hov.2.2.2.2.2.2).2 c hc⟩, (hWovo.2 _ hpt_ov).2 c hc⟩⟩
  have hOvPair : OpModOvPair O 0 (chartSwap i) (chartSwap j) W_j W_ov := by
    refine ⟨hWj_o, hWj_c, fun _ h => h.1, hWovo.1, hWovo.2, fun pt hpt => ?_, fun pt hpt => ?_⟩
    · have hs := hWovs hpt; have h1 := hs.1
      exact ⟨hJ0 ▸ h1.1.1, h1.2.1, h1.2.2.1, hJ0 ▸ h1.1.2.1, hJ0 ▸ h1.2.2.2.1, (hJ0 ▸ h1.2.2.2.2.2).1, hJ0 ▸ h1.2.2.2.2.1.1⟩
    · have hs := hWovs hpt; have h1 := hs.1; have hinv := h4re_p1p1Coord_inv h1.2.1 h1.2.2.1
      have hsame := (h4re_calObj hO).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hinv.2.2
      have hIn_j := hJ0 ▸ h1.2.2.2.2.1.2.1; have hIn_i : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap j)).1 (O.modPatch (chartSwap j)).2 (p1p1Coord (O.modPatch (chartSwap i)) (O.modPatch (chartSwap j)) pt.1)) (chartSwap i) :=
        (h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 hsame) (h4re_atlasSame_chart (hJ0 ▸ h1.1.2.1))).1
      have hOop_ji : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap j)).1 (O.modPatch (chartSwap j)).2 (p1p1Coord (O.modPatch (chartSwap i)) (O.modPatch (chartSwap j)) pt.1)) (chartSwap j)) pt.2 ∈ O.OOp (chartSwap j) (chartSwap i) := by
        have hci := hJ0 ▸ h1.2.2.2.2.2; have hsym := ((h4re_O_symp hO) (chartSwap i) (chartSwap j)).2 hci.1
        have hcoord : atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap j)).1 (O.modPatch (chartSwap j)).2 (p1p1Coord (O.modPatch (chartSwap i)) (O.modPatch (chartSwap j)) pt.1)) (chartSwap j) = O.phiY (chartSwap i) (chartSwap j) (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) (chartSwap i)) := by
          have hs' := h4re_atlasSame_trans hAt2 (h4re_atlasSame_symm hAt2 (h4re_atlasSame_chart (hJ0 ▸ h1.1.2.1))) (h4re_atlasSame_trans hAt2 hsame (h4re_atlasSame_chart hIn_j)); exact hs'.2.symm
        have hpc : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) (chartSwap i)) pt.2) =
            atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) (chartSwap i) :=
          h4re_f1PhaseToContact_contactToPhase _ (hWovo.2 _ hpt).1
        have hne : O.cY (chartSwap i) (chartSwap j) (atlasCoord O.phiY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt.1) (chartSwap i)) ≠ 0 :=
          (h4re_c_inv (h4re_calObj hO) (j := chartSwap j) (y2 := O.phiY (chartSwap i) (chartSwap j) _) ⟨hpc ▸ ((h4re_O_symp hO) (chartSwap i) (chartSwap j)).1 hci.1, rfl⟩).2.1
        have hsc := ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.1 _ hsym _ hne
        dsimp only [f1ContactSymplect] at hsc
        rw [hpc, h4re_f1ContactToPhase_p0, h4re_f1ContactToPhase_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← hcoord] at hsc
        exact hsc
      exact ⟨⟨hJ0 ▸ h1.2.2.2.2.1.1, hinv.2.1.1, hinv.2.1.2, hIn_j, hIn_i, hOop_ji, by rw [hinv.1]; exact hJ0 ▸ h1.1.1⟩, by rw [hinv.1]; exact hpt⟩
  have hPair_j : OpCompModPair Obar O J_rev j (chartSwap j) W_src W_j := by
    refine ⟨hWso.1, hWso.2, fun _ h => (hWss h).1, hWj_o, hWj_c, fun pt ⟨hov, hpt_ov⟩ => ?_, fun pt ⟨hov, hpt_ov⟩ => ?_⟩
    · have hinv := h4re_p1p1Coord_inv hov.2.1 hov.2.2.1; have h := (hWovs hpt_ov).2.2; rwa [hinv.1] at h
    · obtain ⟨q1, _, hm1⟩ := (hWovs hpt_ov).2.1.2; have hm1' : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q1) (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 (p1p1Coord (O.modPatch (chartSwap j)) (O.modPatch (chartSwap i)) pt.1)) := by rwa [hJ0] at hm1
      have hq2_W := hWmap _ hpt_ov q1 hm1'
      have hq1_ov : (p1p1Coord (Obar.modPatch i) (Obar.modPatch j) q1, pt.2) ∈ opModDomOv Obar 0 j i := (hWss hq2_W).2
      have hinv1 := h4re_p1p1Coord_inv hq1_ov.2.1 hq1_ov.2.2.1
      have hinv2 := h4re_p1p1Coord_inv hov.2.1 hov.2.2.1
      have hQ1 : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 (Obar.modPatch j).1 (Obar.modPatch j).2 (p1p1Coord (Obar.modPatch i) (Obar.modPatch j) q1)) (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q1) := by
        have h0 := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hinv1.2.2
        rwa [h4re_p1p1Coord_invol (Obar.modPatch i) (Obar.modPatch j) q1] at h0
      have hQ2 := (h4re_calObj hO).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hinv2.2.2
      obtain ⟨p0, hp1, hpV, hp2⟩ := hm1; exact ⟨p1p1Coord (Obar.modPatch i) (Obar.modPatch j) q1, hq2_W, ⟨p0, h4re_atlasSame_trans hAt1 hQ1 hp1, hpV, h4re_atlasSame_trans hAt2 hp2 (hJ0.symm ▸ h4re_atlasSame_symm hAt2 hQ2)⟩⟩
  have hL_j : OpModDomLiftsInto O 0 (chartSwap j) (O.UOp (chartSwap j)) W_j :=
    ⟨(hO.1.1 (chartSwap j)).1, (hO.1.1 (chartSwap j)).2, Subset.rfl, hWj_o, hWj_c, fun _ h => h.1.1, fun pt h => ⟨h.1.2.2.2.1, hM.2.2.1 (chartSwap j) pt h.1.1⟩⟩
  have hR_ov := (h4re_R_modOv hR) i j W_src W_ov hWso hWss hWovo hWovs hWmap d v hv
  have hjjv := (((h4re_R_mod hR) j).1 W_src W_j hPair_j).2.2.2 d v hv
  have htau_jjv := ((h4re_M_tau hM) (chartSwap i) (chartSwap j) W_j W_ov hOvPair).2.2.2 d _ hjjv
  have hM_symp : Set.MapsTo (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j)) (O.cY (chartSwap i) (chartSwap j))) (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (O.UOp (chartSwap j)) :=
    fun _ h => ((h4re_O_OOp hO) (chartSwap j) (chartSwap i)).2.2 (((h4re_O_symp hO) (chartSwap i) (chartSwap j)).2 h.1)
  have hTau_semi := (h4re_M_tauSemi hM) (chartSwap i) (chartSwap j) (O.UOp (chartSwap j)) _ W_j W_ov hOvPair hL_j hL_ov (fun _ h => h.1) hM_symp 0 d (P j) _ (hP j).1 hjjv
  have hPi_d := h4re_unit_mono hDov_o hDov_c (fun _ h => ((h4re_O_OOp hO) (chartSwap i) (chartSwap j)).2.2 h.1) (hP i)
  have hT_d : g5IsNormalizedUnitary (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp i j) := ⟨hT_dov.1, hT_dov.2.1, hT_dov.2.2.1, hT_dov.2.2.2.1⟩
  have hphi_d := hO.2.1 (chartSwap i) (chartSwap j) (O.UOp (chartSwap j)) _ (hO.1.1 (chartSwap j)).1 (hO.1.1 (chartSwap j)).2 Subset.rfl hDov_o hDov_c (fun _ h => h.1) hM_symp
  have hphPj := h4re_unit_map hF1 hphi_d hM_symp (hP j)
  have hT'ph : f1ZEqOn _ (f1ZProd 0 0 (TOp' i j) (O.phiOp (chartSwap i) (chartSwap j) (P j))) (f1ZProd 0 0 (P i) (TOp i j)) :=
    h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hPi_d.1 hT_d.1) (h4re_adj_an hF1 hphPj.1) hphPj.1)
      (h4re_eqOn_trans (h4re_prod_congr hDov_o (h4re_eqOn_refl _) hphPj.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hPi_d.1 hT_d.1)))
  have htau_an : opModIsAnalytic d W_ov (O.tauMod 0 (chartSwap i) (chartSwap j) (jMod' j v)) :=
    ((h4re_M_tau hM) (chartSwap i) (chartSwap j) W_j W_ov hOvPair).2.2.2 d _ ((zero_add d) ▸ (h4re_M_cong hM) (chartSwap j) _ W_j 0 d (P j) _ hL_j (hP j).1 hjjv)
  have hTtau_an : opModIsAnalytic d W_ov (O.modAct 0 (chartSwap i) (TOp i j) (O.tauMod 0 (chartSwap i) (chartSwap j) (jMod j v))) :=
    (zero_add d) ▸ (h4re_M_cong hM) (chartSwap i) _ W_ov 0 d (TOp i j) _ hL_ov hT_d.1 htau_jjv
  have hLHS := h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_ov 0 d (P i) (P i) _ _ hL_ov hPi_d.1 hPi_d.1 (h4re_an_of_modEq hTtau_an (h4re_modEq_symm hR_ov)) hTtau_an (h4re_eqOn_refl _) hR_ov)
    (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) _ W_ov 0 0 d (P i) (TOp i j) _ hL_ov hPi_d.1 hT_d.1 htau_jjv))
  have hRHS := h4re_modEq_trans ((h4re_M_act hM) (chartSwap i) _ W_ov 0 d (TOp' i j) (TOp' i j) _ _ hL_ov hTu.1 hTu.1 htau_an ((zero_add d) ▸ (h4re_M_cong hM) (chartSwap i) _ W_ov 0 d _ _ hL_ov hphPj.1 htau_jjv) (h4re_eqOn_refl _) hTau_semi)
    (h4re_modEq_trans (h4re_modEq_symm ((h4re_M_mul hM) (chartSwap i) _ W_ov 0 0 d (TOp' i j) _ _ hL_ov hTu.1 hphPj.1 htau_jjv))
      ((h4re_M_act hM) (chartSwap i) _ W_ov 0 d _ _ _ _ hL_ov (h4re_prod_an hF1 hTu.1 hphPj.1) (h4re_prod_an hF1 hPi_d.1 hT_d.1) htau_jjv htau_jjv hT'ph (h4re_modEq_refl _)))
  exact h4re_modEq_trans hLHS (h4re_modEq_symm hRHS)

private lemma h4re_part1_gauge_change (hTrans : T_h_4c2d_real_structure_transport_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hInvSrc : ∀ i y, y ∈ (conjCalibratedAffineHom J_aff).Vtgt (chartSwap i) → AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, y)) i →
      atlasCoord (conjOpTuple O).phiY ((conjCalibratedAffineHom J_aff).fInv (chartSwap i, y)) i ∈ (conjCalibratedAffineHom J_aff).Vsrc i)
    (hP : ∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i))
    (hJ'sh : ∀ i, f1IsSheafLocalOpMap ((conjOpTuple O).UOp i) (opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i)) (JOp' i) (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)))
    (hJ' : ∀ i Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple O).UOp i → IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple O) (conjCalibratedAffineHom J_aff) i (chartSwap i)) Vt Vs → ∀ m A, f1ZIsAnalytic m Vs A → f1ZEqOn Vt (JOp' i A) (g5Ad (P i) m (JOp i A))) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff; let TOp' : ι → ι → F1ZSym := fun i j => f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)))
    let ZOp' : ι → F1ZSym := fun i => f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i); let jMod' : ι → OpModSec → OpModSec := fun i v => O.modAct 0 (chartSwap i) (P i) (jMod i v)
    IsRootedOpRealStructureV1 O J_aff chartSwap JOp' TOp' ZOp' jMod' Cbar C ∧
    (∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (ZOp' i)) ∧ (∀ i j, g5IsNormalizedUnitary (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp' i j)) ∧ RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' P ∧
    (∀ (R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => JOp' i) Cbar C), R.P.j = chartSwap R.P.i →
      (h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i) ↔ h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod' i))) ∧
    (∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (hL : OpModDomLiftsInto O 0 (chartSwap i) U W) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W) (w : H1SymbolSection W),
      ∃ hw' : opModIsAnalytic 0 W (O.modAct 0 (chartSwap i) (P i) w.val),
        (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := chartSwap i) (p := p)) ⟨U, W, hL, hp, ⟨O.modAct 0 (chartSwap i) (P i) w.val, hw'⟩⟩ : H1RootGermV1 O 0 (chartSwap i) p) = Quot.mk _ ⟨U, W, hL, hp, w⟩ ∧ opModPrincipal 0 (O.modAct 0 (chartSwap i) (P i) w.val) p.1 p.2 = opModPrincipal 0 w.val p.1 p.2) := by
  intro Obar J_rev TOp' ZOp' jMod'; have hM := h4re_modAt0 hO
  have hDtgt := h4re_gc_dtgt hC2a hG5d hO hR hInvSrc
  have ⟨hZ'_u, hT'_u⟩ := h4re_gc_zu_tu hTrans hF1 hO hR hP
  have hComm := h4re_gc_comm_pair hC2a hG5d hO hR hInvSrc
  have hGe : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff J_aff :=
    h4re_germEq_of_diag ((h4re_G5d_conjObj hG5d) Lam ι O hO).1 (h4re_good_of_comp hR.1.1) EventuallyEq.rfl hR.1.1.2.2.2.1 (fun _ h => ⟨h, h⟩) (fun _ => Subset.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  have ⟨hWop, hWcov⟩ := h4re_self_W_op hC2a hG5d hO hR; obtain ⟨W_sq, hWsq, hWsq_cov⟩ := h4re_rebuild_W_sq hC2a hG5d hO hR hR hGe hWop hWcov
  refine ⟨?_, hZ'_u, hT'_u, ⟨hGe, _, W_sq, hWop, hWcov, fun i => ⟨(hWsq i).1, (hWsq i).2.1, (hWsq i).2.2.1, (hWsq i).2.2.2.1⟩, hWsq_cov, fun i =>
      let hPu := h4re_unit_mono (hWop i).1 (hWop i).2.1 (fun _ h => ((hWop i).2.2.1 h).1.1) (hP i)
      ⟨hPu.1, hPu.2.1, hPu.2.2.1, hPu.2.2.2, fun Vs Vt hVso hVsc hVss hVto hVtc hVts hM _ => hJ' i Vs Vt hVso hVsc hVss hVto hVtc (hVts.trans fun _ h => ((hWop i).2.2.1 h).1) hM, fun _ _ _ _ _ _ _ _ => h4re_modEq_refl _, h4re_eqOn_refl _⟩, fun i j => ?_⟩,
    fun R hj => h4re_slit_mark_gauge_iff hO hR hP R hj,
    fun i U W hL p hp w => let hPu := h4re_unit_mono hL.1 hL.2.1 hL.2.2.1 (hP i); h4re_rootGerm_unit_eq hM hL hPu.1 hPu.2.1 p hp w⟩
  · refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1,
      fun i => h4re_gc_op_sq hTrans hF1 hC2a hO hR hP hJ'sh hJ' hDtgt hZ'_u i,
      fun i j => h4re_gc_op_ov hF1 hG5d hO hR hP hJ' hT'_u hComm i j,
      fun i j k => h4re_gc_op_d3 hTrans hF1 hG5d hO hR hP hJ' hDtgt hT'_u hComm i j k,
      fun i => let hb := h4re_gc_mod_basic hTrans hF1 hC2a hO hR hP hJ' i; ⟨hb.1, hb.2.1, hb.2.2, h4re_gc_mod_sq hTrans hF1 hC2a hG5d hO hR hP hDtgt hZ'_u i⟩,
      fun i j => h4re_gc_mod_ov hF1 hG5d hO hR hP hT'_u i j,
      (h4re_R_modSq hR), ?_⟩
    obtain ⟨cover, hcov_j, hcov_sky, hcov_slit⟩ := (h4re_R_cover hR)
    let tw : {R // R ∈ cover} → H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => JOp' i) Cbar C :=
      fun x => (h4re_twist_slice_window hTrans hF1 hC2a hO hR hP hJ' x.1 (hcov_j x.1 x.2)).choose
    have htw_spec := fun x : {R // R ∈ cover} => (h4re_twist_slice_window hTrans hF1 hC2a hO hR hP hJ' x.1 (hcov_j x.1 x.2)).choose_spec
    refine ⟨cover.attach.image tw, fun R' hR' => ?_, fun a b z => ?_, fun R' hR' => ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hR'; rw [(htw_spec x).1, (htw_spec x).2.1]; exact hcov_j x.1 x.2
    · obtain ⟨R0, hR0, w, hw1, hw2⟩ := hcov_sky a b z
      refine ⟨tw ⟨R0, hR0⟩, Finset.mem_image_of_mem tw (Finset.mem_attach _ _), w, ?_, ?_⟩
      · rw [(htw_spec ⟨R0, hR0⟩).2.1]; exact hw1
      · rw [(htw_spec ⟨R0, hR0⟩).2.2.1]; exact hw2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hR'; exact (htw_spec x).2.2.2 (hcov_slit x.1 x.2)
  · have hT := (h4re_R_ov hR) i j; have hWov := h4re_Wov_props hO (chartSwap i) (chartSwap j) (hT.1.2.1.inter hT.1.2.1) (fun q hq c hc => ⟨hT.1.2.2.1 q hq.1 c hc, hT.1.2.2.1 q hq.2 c hc⟩) (fun _ h => h.1.1) (hWop i).1 (hWop i).2.1 (hWop j).1 (hWop j).2.1
    have hPi := h4re_unit_mono hWov.1 hWov.2 (fun _ h => ((hWop i).2.2.1 h.2.1).1.1) (hP i); have hTa := h4re_an_mono hWov.1 hWov.2 (fun _ h => h.1.1) hT.1
    have hphi := hO.2.1 (chartSwap i) (chartSwap j) (O.UOp (chartSwap j)) _ (hO.1.1 (chartSwap j)).1 (hO.1.1 (chartSwap j)).2 Subset.rfl hWov.1 hWov.2 (fun _ h => h.1.1.1) (fun _ h => ((hWop j).2.2.1 h.2.2).1.1)
    have hphP := h4re_unit_map hF1 hphi (fun _ h => ((hWop j).2.2.1 h.2.2).1.1) (hP j)
    exact h4re_eqOn_trans (h4re_prod_assoc hF1 (h4re_prod_an hF1 hPi.1 hTa) (h4re_adj_an hF1 hphP.1) hphP.1) (h4re_eqOn_trans (h4re_prod_congr hWov.1 (h4re_eqOn_refl _) hphP.2.2.1) (h4re_prod_one_right hF1 (h4re_prod_an hF1 hPi.1 hTa)))
end RealOps

/-! ### 4. Part (2): Rooted Real-Structure Transport Along Paired Physical Comparisons -/

private lemma h4re_semi_of_comp {ι' κ' α' β' : Type} [Fintype α'] [Fintype β'] {Oa : IndependentOperatorTuple ι'} {Ob : IndependentOperatorTuple κ'} {rh : ℝ} {Ef : Point → Matrix Index Index ℂ} {ph ps : Point → Point} {comp : OpPhysicalComparison ι' κ'} {ra : MPt → ι' → H3ModQ → Prop} {rb : MPt → κ' → H3ModQ → Prop}
    {Ca : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => Oa) (fun _ => (0 : MPt)) ra} {Cb : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Ob) (fun _ => comp.affHom.base 0) rb}
    (hc : IsRootedOpPhysicalComparisonV1 Oa Ob rh Ef ph ps comp Ca Cb) (h0 : comp.affHom.base 0 = 0) {a : ι'} {b : κ'} {Ua Ub : Set F1PhasePt} {Wa Wb : Set ((ℂ × ℂ) × ℂ)}
    (hP : OpCompModPair Oa Ob comp.affHom a b Wa Wb) (hLa : OpModDomLiftsInto Oa 0 a Ua Wa) (hLb : OpModDomLiftsInto Ob 0 b Ub Wb) (hUt : Ub ⊆ opCompDtgt Oa Ob comp.affHom a b) (hM : Set.MapsTo (opCompPhaseMap Oa comp.affHom a b) Ub Ua) :
    h4IsOpModSemiOn Ua Wa Wb (Oa.modAct 0 a) (Ob.modAct 0 b) (comp.kOp a b) (comp.FMod a b) :=
  let h := (hc.2.2.2.2.2.2.2.1 a b).1 Wa Wb hP; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by simpa [h0] using (hc.2.2.2.2.2.2.2.1 a b).2.2 Ua Ub Wa Wb hP hLa (by simpa [h0] using hLb) hUt hM⟩

private lemma h4re_part2_transport (hTrans : T_h_4c2d_real_structure_transport_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    {Lam : ℂ} {ι κ α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {J_aff1 : CalibratedAffineHom ι ι} {c1 : ι → ι} {JOp1 : ι → F1ZSym → F1ZSym} {TOp1 : ι → ι → F1ZSym} {ZOp1 : ι → F1ZSym} {jMod1 : ι → OpModSec → OpModSec} {c12 : OpPhysicalComparison ι κ} {c21 : OpPhysicalComparison κ ι} {rbar1 r1 : MPt → ι → H3ModQ → Prop} {r2 : MPt → κ → H3ModQ → Prop}
    {Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar1} {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r1}
    {C1_0 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => (0 : MPt)) r1} {C2_12 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => c12.affHom.base 0) r2}
    {C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => (0 : MPt)) r2} {C1_21 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => c21.affHom.base 0) r1}
    (i : ι) (j cj : κ) (U1 U1c U2 U2c : Set F1PhasePt) (W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ)) (U_c V : F1ZSym)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hR1 : IsRootedOpRealStructureV1 O1 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 Cbar1 C1)
    (hc12 : IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c12 C1_0 C2_12) (hc21 : IsRootedOpPhysicalComparisonV1 O2 O1 rho1 E1 phi1 psi1 c21 C2_0 C1_21) (h12_0 : c12.affHom.base 0 = 0) (h21_0 : c21.affHom.base 0 = 0)
    (hL1 : OpModDomLiftsInto O1 0 i U1 W1) (hL1c : OpModDomLiftsInto O1 0 (c1 i) U1c W1c) (hL2 : OpModDomLiftsInto O2 0 j U2 W2) (hL2c : OpModDomLiftsInto O2 0 cj U2c W2c)
    (hU1_sq : U1 ⊆ opRealDsqV2 O1 J_aff1 c1 i) (hW1_sq : W1 ⊆ opRealDmodSqV2 O1 J_aff1 c1 i) (hU1c_t : U1c ⊆ opCompDtgt (conjOpTuple O1) O1 (conjCalibratedAffineHom J_aff1) i (c1 i)) (hU1_t : U1 ⊆ opCompDtgt (conjOpTuple O1) O1 (conjCalibratedAffineHom J_aff1) (c1 i) i)
    (hU2_t : U2 ⊆ opCompDtgt O1 O2 c12.affHom i j) (hU2c_t : U2c ⊆ opCompDtgt O1 O2 c12.affHom (c1 i) cj) (hU1_21 : U1 ⊆ opCompDtgt O2 O1 c21.affHom j i) (hU1c_21 : U1c ⊆ opCompDtgt O2 O1 c21.affHom cj (c1 i))
    (hM_J1 : Set.MapsTo (opCompPhaseMap (conjOpTuple O1) (conjCalibratedAffineHom J_aff1) i (c1 i)) U1c (f1ConjPhaseSet U1)) (hM_J1c : Set.MapsTo (opCompPhaseMap (conjOpTuple O1) (conjCalibratedAffineHom J_aff1) (c1 i) i) U1 (f1ConjPhaseSet U1c))
    (hM12 : Set.MapsTo (opCompPhaseMap O1 c12.affHom i j) U2 U1) (hM12c : Set.MapsTo (opCompPhaseMap O1 c12.affHom (c1 i) cj) U2c U1c) (hM21 : Set.MapsTo (opCompPhaseMap O2 c21.affHom j i) U1 U2) (hM21c : Set.MapsTo (opCompPhaseMap O2 c21.affHom cj (c1 i)) U1c U2c)
    (hP_J1 : OpCompModPair (conjOpTuple O1) O1 (conjCalibratedAffineHom J_aff1) i (c1 i) (opConjModDom W1) W1c) (hP_J1c : OpCompModPair (conjOpTuple O1) O1 (conjCalibratedAffineHom J_aff1) (c1 i) i (opConjModDom W1c) W1)
    (hP12 : OpCompModPair O1 O2 c12.affHom i j W1 W2) (hP21 : OpCompModPair O2 O1 c21.affHom j i W2 W1) (hP12c : OpCompModPair O1 O2 c12.affHom (c1 i) cj W1c W2c) (hP21c : OpCompModPair O2 O1 c21.affHom cj (c1 i) W2c W1c)
    (hUc : g5IsNormalizedUnitary U1c U_c) (hV : g5IsNormalizedUnitary U2 V)
    (hk_c : ∀ m Q, f1ZIsAnalytic m U1c Q → f1ZEqOn U1c (c21.kOp cj (c1 i) (c12.kOp (c1 i) cj Q)) (g5Ad U_c m Q)) (hk_2 : ∀ m P, f1ZIsAnalytic m U2 P → f1ZEqOn U2 (c12.kOp i j (c21.kOp j i P)) (g5Ad V m P))
    (hF_c : ∀ d v, opModIsAnalytic d W1c v → opModEqOn W1c (c21.FMod cj (c1 i) (c12.FMod (c1 i) cj v)) (O1.modAct 0 (c1 i) U_c v)) (hF_2 : ∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (c12.FMod i j (c21.FMod j i w)) (O2.modAct 0 j V w)) :
    let J2 : F1ZSym → F1ZSym := fun P => c12.kOp (c1 i) cj (JOp1 i (f1ZConj (c21.kOp j i (f1ZConj P))))
    let J2_c : F1ZSym → F1ZSym := fun P => c12.kOp i j (JOp1 (c1 i) (f1ZConj (c21.kOp cj (c1 i) (f1ZConj P))))
    let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (c12.kOp i j (JOp1 (c1 i) (f1ZConj U_c))) (c12.kOp i j (ZOp1 i))) V
    let j2 : OpModSec → OpModSec := fun w => c12.FMod (c1 i) cj (jMod1 i (opModSecConj (c21.FMod j i (opModSecConj w))))
    let j2_c : OpModSec → OpModSec := fun w => c12.FMod i j (jMod1 (c1 i) (opModSecConj (c21.FMod cj (c1 i) (opModSecConj w))))
    g5IsNormalizedUnitary U2 Z2 ∧ (∀ m P, f1ZIsAnalytic m U2 P → f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj P)))) (g5Ad Z2 m P)) ∧
    h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2 ∧ h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2 ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c ∧
    (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w)) ∧
    (∀ (J2' J2'_c : F1ZSym → F1ZSym) (Z2' P P_c : F1ZSym) (j2' j2'_c : OpModSec → OpModSec), g5IsNormalizedUnitary U2 Z2' → g5IsNormalizedUnitary U2 P → g5IsNormalizedUnitary U2c P_c →
      (∀ m Q, f1ZIsAnalytic m U2 Q → f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q)))) (g5Ad Z2' m Q)) → (∀ m Q, f1ZIsAnalytic m (f1ConjPhaseSet U2) Q → f1ZEqOn U2c (J2' Q) (g5Ad P_c m (J2 Q))) →
      (∀ m Q, f1ZIsAnalytic m (f1ConjPhaseSet U2c) Q → f1ZEqOn U2 (J2'_c Q) (g5Ad P m (J2_c Q))) → (∀ d w, opModIsAnalytic d (opConjModDom W2) w → opModEqOn W2c (j2' w) (O2.modAct 0 cj P_c (j2 w))) →
      (∀ d w, opModIsAnalytic d (opConjModDom W2c) w → opModEqOn W2 (j2'_c w) (O2.modAct 0 j P (j2_c w))) →
      let Z_coc : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2
      g5IsNormalizedUnitary U2 Z_coc ∧ f1ZEqOn U2 Z2' Z_coc ∧ (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w)))) (O2.modAct 0 j Z2' w)) ∧
      (∀ (w : H1SymbolSection (opConjModDom W2)) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W2c) (hj2 : opModIsAnalytic 0 W2c (j2 w.val)) (hj2' : opModIsAnalytic 0 W2c (j2' w.val)),
        (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := cj) (p := p)) ⟨U2c, W2c, hL2c, hp, ⟨j2' w.val, hj2'⟩⟩ : H1RootGermV1 O2 0 cj p) = Quot.mk _ ⟨U2c, W2c, hL2c, hp, ⟨j2 w.val, hj2⟩⟩ ∧ opModPrincipal 0 (j2' w.val) p.1 p.2 = opModPrincipal 0 (j2 w.val) p.1 p.2)) := by
  intro J2 J2_c Z2 j2 j2_c
  let ΦJ1 := opCompPhaseMap (conjOpTuple O1) (conjCalibratedAffineHom J_aff1) i (c1 i); let ΦJ1c := opCompPhaseMap (conjOpTuple O1) (conjCalibratedAffineHom J_aff1) (c1 i) i
  let Φk := opCompPhaseMap O1 c12.affHom i j; let ΦkInv := opCompPhaseMap O2 c21.affHom j i; let Φkc := opCompPhaseMap O1 c12.affHom (c1 i) cj; let ΦkcInv := opCompPhaseMap O2 c21.affHom cj (c1 i)
  have hsw := hR1.2.1 i
  have hJ1 : f1IsLocalOpMap (f1ConjPhaseSet U1) U1c (JOp1 i) (fun f q => f (ΦJ1 q)) := ((h4re_R_op hR1) i).1 (f1ConjPhaseSet U1) U1c (h4re_conjPhase_open hL1.1) (h4re_conjPhase_conic hL1.2.1) (fun _ h => hL1.2.2.1 h) hL1c.1 hL1c.2.1 hU1c_t hM_J1
  have hJ1c : f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 (JOp1 (c1 i)) (fun f q => f (ΦJ1c q)) := by simpa [ΦJ1c, hsw] using ((h4re_R_op hR1) (c1 i)).1 (f1ConjPhaseSet U1c) U1 (h4re_conjPhase_open hL1c.1) (h4re_conjPhase_conic hL1c.2.1) (fun _ h => hL1c.2.2.1 h) hL1.1 hL1.2.1 (by simpa [hsw] using hU1_t) (by simpa [hsw] using hM_J1c)
  have hk : f1IsLocalOpMap U1 U2 (c12.kOp i j) (fun f q => f (Φk q)) := hc12.2.2.2.2.1 i j U1 U2 hL1.1 hL1.2.1 hL1.2.2.1 hL2.1 hL2.2.1 hU2_t hM12
  have hkc : f1IsLocalOpMap U1c U2c (c12.kOp (c1 i) cj) (fun f q => f (Φkc q)) := hc12.2.2.2.2.1 (c1 i) cj U1c U2c hL1c.1 hL1c.2.1 hL1c.2.2.1 hL2c.1 hL2c.2.1 hU2c_t hM12c
  have hkInv : f1IsLocalOpMap U2 U1 (c21.kOp j i) (fun f q => f (ΦkInv q)) := hc21.2.2.2.2.1 j i U2 U1 hL2.1 hL2.2.1 hL2.2.2.1 hL1.1 hL1.2.1 hU1_21 hM21
  have hkcInv : f1IsLocalOpMap U2c U1c (c21.kOp cj (c1 i)) (fun f q => f (ΦkcInv q)) := hc21.2.2.2.2.1 cj (c1 i) U2c U1c hL2c.1 hL2c.2.1 hL2c.2.2.1 hL1c.1 hL1c.2.1 hU1c_21 hM21c
  have hZ1 := h4re_unit_mono hL1.1 hL1.2.1 hU1_sq ⟨((h4re_R_op hR1) i).2.1, ((h4re_R_op hR1) i).2.2.1, ((h4re_R_op hR1) i).2.2.2.1, ((h4re_R_op hR1) i).2.2.2.2.1⟩
  have ⟨hZ2u, hOpSq2⟩ := hTrans.2.1.1 U1 U1c U2 ΦJ1 ΦJ1c Φk ΦkInv (JOp1 i) (JOp1 (c1 i)) (c12.kOp i j) (c21.kOp j i) (c12.kOp (c1 i) cj) (c21.kOp cj (c1 i)) (ZOp1 i) U_c V
    hM_J1c hM12 hJ1 hJ1c hk hkInv hZ1 hUc hV (fun m P hP => ((h4re_R_op hR1) i).2.2.2.2.2.1 U1 U1 hL1.1 hL1.2.1 hL1.2.2.1 hL1.1 hL1.2.1 hU1_sq Subset.rfl m P hP) hk_c hk_2
  have hS_j1 : h4IsOpModSemiOn (f1ConjPhaseSet U1) (opConjModDom W1) W1c ((conjOpTuple O1).modAct 0 i) (O1.modAct 0 (c1 i)) (JOp1 i) (jMod1 i) :=
    let h := ((h4re_R_mod hR1) i).1 _ _ hP_J1; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((h4re_R_mod hR1) i).2.2.1 _ _ _ _ hP_J1 (h4re_conjOp_lifts i hL1) hL1c hU1c_t hM_J1⟩
  have hS_j1c : h4IsOpModSemiOn (f1ConjPhaseSet U1c) (opConjModDom W1c) W1 ((conjOpTuple O1).modAct 0 (c1 i)) (O1.modAct 0 i) (JOp1 (c1 i)) (jMod1 (c1 i)) := by
    have h := ((h4re_R_mod hR1) (c1 i)).1 _ _ (by simpa [hsw] using hP_J1c)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by simpa [hsw] using ((h4re_R_mod hR1) (c1 i)).2.2.1 _ _ _ _ (by simpa [hsw] using hP_J1c) (h4re_conjOp_lifts (c1 i) hL1c) (by simpa [hsw] using hL1) (by simpa [hsw] using hU1_t) (by simpa [hsw] using hM_J1c)⟩
  have ⟨hSemi2, hSemi2c, hModSq2⟩ := hTrans.2.2.1 O1 O2 i (c1 i) j cj U1 U1c U2 U2c W1 W1c W2 W2c ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv (JOp1 i) (JOp1 (c1 i)) (c12.kOp i j) (c21.kOp j i) (c12.kOp (c1 i) cj) (c21.kOp cj (c1 i)) (ZOp1 i) U_c V
    (jMod1 i) (jMod1 (c1 i)) (c12.FMod i j) (c21.FMod j i) (c12.FMod (c1 i) cj) (c21.FMod cj (c1 i)) (h4re_modAt0 hO1) (h4re_modAt0 hO2) hL1 hL1c hL2 hL2c hJ1 hJ1c hk hkInv hkcInv hZ1 hUc hV
    hS_j1 hS_j1c (h4re_semi_of_comp hc12 h12_0 hP12 hL1 hL2 hU2_t hM12) (h4re_semi_of_comp hc21 h21_0 hP21 hL2 hL1 hU1_21 hM21) (h4re_semi_of_comp hc12 h12_0 hP12c hL1c hL2c hU2c_t hM12c) (h4re_semi_of_comp hc21 h21_0 hP21c hL2c hL1c hU1c_21 hM21c)
    (((h4re_R_mod hR1) i).2.2.2 W1 ⟨hL1.2.2.2.1, hL1.2.2.2.2.1⟩ hW1_sq) hF_c hF_2
  have hJ1k := h4re_localOpMap_comp (h4re_localOpMap_conj hG5d hkInv) hJ1 hM_J1; have hJ2 := h4re_localOpMap_comp hJ1k hkc hM12c
  have hJ1ck := h4re_localOpMap_comp (h4re_localOpMap_conj hG5d hkcInv) hJ1c hM_J1c; have hJ2c := h4re_localOpMap_comp hJ1ck hk hM12
  refine ⟨hZ2u, hOpSq2, hSemi2, hSemi2c, hModSq2, fun J2' J2'_c Z2' P P_c j2' j2'_c hZ2' hPu hPcu hSq' hJ2' hJ2c' hj2' hj2c' =>
    hTrans.2.2.2.1 O2 j cj U2 U2c W2 W2c _ _ J2 J2_c J2' J2'_c Z2 Z2' P P_c j2 j2_c j2' j2'_c (h4re_modAt0 hO2) hL2 hL2c (fun q hq => by simpa [f1ConjPhaseSet, h4re_conjVec_invol] using hM21c (hM_J1c (hM12 hq)))
      hJ2 hJ2c hZ2u hZ2' hPu hPcu hOpSq2 hSq' hJ2' hJ2c' hSemi2 hSemi2c hModSq2 hj2' hj2c'⟩

/-! ### 5. Part (3): Identity Reality, Rooted Real Faithfulness, and Real Composition Closure -/

private lemma h4re_id_real_compat (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {J : CalibratedAffineHom ι ι} {spin : FullSpinGroup.Spin}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J) (hsp : IsRealLorentzSpin spin) : IsRealCompatibleOpComparisonV1 O O J J (h4IdOpComparison O spin) := by
  have hC := h4re_calObj hO; have hCb := ((h4re_G5d_conjObj hG5d) Lam ι O hO).1
  refine ⟨hsp, by simpa only [h4IdOpComparison, h4re_conj_idHom] using h4re_germEq_trans hC hCb (h4re_good_of_comp hJ.1) (h4re_germEq_id_comp hC hCb hJ.1) (h4re_germEq_symm hC (h4re_germEq_comp_id hC hCb hJ.1))⟩

private lemma h4re_part3_real_faithfulness (hTrans : T_h_4c2d_real_structure_transport_v1) (hFaith : T_h_4c2c_rooted_faithfulness_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1)
    {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {chartSwap : ι → ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym}
    {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {c1 c2 : OpPhysicalComparison ι ι} {rbar r : MPt → ι → H3ModQ → Prop}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar) (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c1.affHom.base 0) r) (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c2.affHom.base 0) r)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hObar : IsIndependentOperatorObjectV2 Lam (conjOpTuple O)) (hSky : h4HasLocalSkyModuleDataV1 O (c1.affHom.base 0)) (hStd : h4RootSliceStandardAtV1 C1) (hCeq : ∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ C1 = C2)
    (h1a : c1.affHom = conjCalibratedAffineHom J_aff1) (h2a : c2.affHom = conjCalibratedAffineHom J_aff2) (hsp : c1.spin = c2.spin)
    (hkm : ∀ i, c1.kOp i (chartSwap i) = JOp1 i ∧ c2.kOp i (chartSwap i) = JOp2 i ∧ c1.FMod i (chartSwap i) = jMod1 i ∧ c2.FMod i (chartSwap i) = jMod2 i) (hTm : ∀ i j, c1.TOp i j (chartSwap i) (chartSwap j) = TOp1 i j ∧ c2.TOp i j (chartSwap i) (chartSwap j) = TOp2 i j)
    (hc1 : IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c1 Cbar C1) (hc2 : IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c2 Cbar C2)
    (hR1' : ∀ h1 : c1.affHom.base 0 = (conjCalibratedAffineHom J_aff1).base 0, IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar (h1 ▸ C1))
    (hR2' : ∀ h2 : c2.affHom.base 0 = (conjCalibratedAffineHom J_aff2).base 0, IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar (h2 ▸ C2)) :
    RootedOpRealEquivV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 ↔ CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff1 J_aff2 := by
  refine ⟨fun ⟨_, hIso⟩ => hIso.1, fun hGe => ?_⟩
  have hR1 := hR1' (congrArg (fun h => h.base 0) h1a); have hR2 := hR2' (congrArg (fun h => h.base 0) h2a)
  have hGe_rev : CalibratedAffineComparisonGermEq (opToCalibratedAffine (conjOpTuple O)) (opToCalibratedAffine O) c1.affHom c2.affHom := by have h := h4re_germEq_conj hGe; rw [((h4re_G5d_conjObj hG5d) Lam ι O hO).2.1] at h; rw [h1a, h2a]; exact h
  obtain ⟨P2, _, W2, hW2p, hW2c, hP2, hT2⟩ := (hFaith.1 Cbar C1 C2 hObar hO hSky hStd hCeq hc1 hc2).mpr ⟨hGe_rev, hsp⟩
  have hWop : h4re_WopSpec O chartSwap J_aff1 J_aff2 (fun i => W2 i (chartSwap i)) := fun i => by simpa only [h1a, h2a] using hW2p i (chartSwap i)
  have hWcov : h4re_WcovSpec O chartSwap J_aff1 J_aff2 (fun i => W2 i (chartSwap i)) := fun i a1 a2 z a1' a2' z' t' ht' => by simpa only [h1a, h2a, (h4re_R_J0 hR1)] using hW2c i (chartSwap i) a1 a2 z a1' a2' z' t' ht'
  obtain ⟨W_sq, hWsq, hWsq_cov⟩ := h4re_rebuild_W_sq hC2a hG5d hO hR1 hR2 hGe hWop hWcov
  have hP : h4re_PConjSpec O chartSwap J_aff1 J_aff2 (fun i => W2 i (chartSwap i)) JOp1 JOp2 (fun i => P2 i (chartSwap i)) := fun i => by
    have h := hP2 i (chartSwap i); simp only [h1a, h2a, (h4re_R_J0 hR1), (hkm i).1, (hkm i).2.1, (hkm i).2.2.1, (hkm i).2.2.2] at h; exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩
  refine ⟨fun i => P2 i (chartSwap i), hGe, fun i => W2 i (chartSwap i), W_sq, hWop, hWcov, fun i => ⟨(hWsq i).1, (hWsq i).2.1, (hWsq i).2.2.1, (hWsq i).2.2.2.1⟩, hWsq_cov, fun i => ?_, fun i j => by simpa only [h1a, h2a, (hTm i j).1, (hTm i j).2] using hT2 i j (chartSwap i) (chartSwap j)⟩
  have h := hP2 i (chartSwap i); simp only [h1a, h2a, (h4re_R_J0 hR1), (hkm i).1, (hkm i).2.1, (hkm i).2.2.1, (hkm i).2.2.2] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h4re_ZOp_cocycle hTrans hF1 hC2a hG5d hO hR1 hR2 hWop hWsq hP i⟩

private lemma h4re_comp_nbhd_assoc {Lam1 Lam2 Lam3 : ℂ} {ι κ μ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {C3 : CalibratedAffineTuple μ} {h12 : CalibratedAffineHom ι κ} {h23 : CalibratedAffineHom κ μ} {W3 : μ → Set P9Pt}
    (hC1 : IsCalibratedAffineObject Lam1 C1) (hC2 : IsCalibratedAffineObject Lam2 C2) (hC3 : IsCalibratedAffineObject Lam3 C3) (hc12 : IsCalibratedAffineComparison C1 C2 h12) (hc23 : IsCalibratedAffineComparison C2 C3 h23) (hW3 : IsAtlasNbhd C3.U C3.O C3.phi W3 {p | ∃ a b z, p = C3.Q 0 a b z}) :
    let W := fun i => {y ∈ h12.Vsrc i | AtlasIn C2.O C2.phi (fun j => {z ∈ h23.Vsrc j | AtlasIn C3.O C3.phi W3 (h23.f (j, z))}) (h12.f (i, y))}
    IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z} ∧ ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi (h4CompAffHom C2 h12 h23).Vsrc p ∧
      ∀ {ν : Type} {h34 : CalibratedAffineHom μ ν}, (∀ k, W3 k ⊆ h34.Vsrc k) → AtlasIn C1.O C1.phi (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34).Vsrc p := by
  have hcp := h4re_compAff_props hC1 hC2 hC3 (h4re_good_of_comp hc12) (h4re_good_of_comp hc23)
  refine ⟨h4re_comp_nbhd hC2 hc12 (h4re_comp_nbhd hC3 hc23 hW3), fun p ⟨⟨i, y⟩, hpi, hy12, ⟨j, z⟩, hfj, hz23, ⟨k, w⟩, hgk, hw⟩ => ?_⟩
  have h1 := hcp.2.1 i y j hy12 hfj.1 (by simpa [atlasCoord, hfj.2] using hz23); refine ⟨⟨(i, y), hpi, h1.1⟩, fun hWsub => ?_⟩
  have hfk := h4re_atlasSame_trans hC3.1.1 h1.2.1 (by simpa [atlasCoord, hfj.2] using hgk); exact ⟨(i, y), hpi, h1.1, k, hfk.1, by simpa [atlasCoord, hfk.2] using hWsub k hw⟩

private lemma h4re_part3_comp_real (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) {Lam : ℂ} {ι κ μ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {O3 : IndependentOperatorTuple μ}
    {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ} {J3 : CalibratedAffineHom μ μ} {c12 : OpPhysicalComparison ι κ} {c23 : OpPhysicalComparison κ μ} {c13 : OpPhysicalComparison ι μ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hJ1 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J1) (hJ2 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J2) (hJ3 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O3) J3)
    (hc12 : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) c12.affHom) (hc23 : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O3) c23.affHom) (hc13 : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O3) c13.affHom)
    (hRC12 : IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c12) (hRC23 : IsRealCompatibleOpComparisonV1 O2 O3 J2 J3 c23) (hsp13 : c13.spin = c23.spin * c12.spin)
    (hGe13 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O3) c13.affHom (h4CompAffHom (opToCalibratedAffine O2) c12.affHom c23.affHom)) : IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13 := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2; let C3 := opToCalibratedAffine O3; let C1b := conjCalibratedAffineTuple C1; let C2b := conjCalibratedAffineTuple C2; let C3b := conjCalibratedAffineTuple C3
  have hC1 := h4re_calObj hO1; have hC2 := h4re_calObj hO2; have hC3 := h4re_calObj hO3; have hC1b := ((h4re_G5d_conjObj hG5d) Lam ι O1 hO1).1; have hC2b := ((h4re_G5d_conjObj hG5d) Lam κ O2 hO2).1; have hC3b := ((h4re_G5d_conjObj hG5d) Lam μ O3 hO3).1
  have g12 := h4re_good_of_comp hc12; have g23 := h4re_good_of_comp hc23; have g13 := h4re_good_of_comp hc13; have gJ1 := h4re_good_of_comp hJ1.1; have gJ2 := h4re_good_of_comp hJ2.1; have gJ3 := h4re_good_of_comp hJ3.1
  have gc12 := h4re_good_conj g12; have gc23 := h4re_good_conj g23; have gc13 := h4re_good_conj g13; have g123 := (h4re_compAff_props hC1 hC2 hC3 g12 g23).1
  have hN13 := h4re_comp_nbhd hC3 hc13 hJ3.1.2.2.2.1; have hN1 := h4re_comp_nbhd_assoc hC1 hC2 hC3 hc12 hc23 hJ3.1.2.2.2.1
  have hN2 := h4re_comp_nbhd_assoc hC1 hC2 hC2b hc12 hJ2.1 (h4re_conj_isAtlasNbhd hc23.2.2.2.1); have hN12 := h4re_comp_nbhd hC2 hc12 hc23.2.2.2.1
  let W3 : ι → Set P9Pt := fun i => {y ∈ J1.Vsrc i | AtlasIn C1b.O C1b.phi (conjAtlasSets fun i => {y ∈ c12.affHom.Vsrc i | AtlasIn C2.O C2.phi c23.affHom.Vsrc (c12.affHom.f (i, y))}) (J1.f (i, y))}
  have hN3 : IsAtlasNbhd C1.U C1.O C1.phi W3 {p | ∃ a b z, p = C1.Q 0 a b z} := h4re_comp_nbhd hC1b hJ1.1 (h4re_conj_isAtlasNbhd hN12)
  have hN3in : ∀ p, AtlasIn C1.O C1.phi W3 p → AtlasIn C1.O C1.phi (h4CompAffHom C2b (h4CompAffHom C1b J1 (conjCalibratedAffineHom c12.affHom)) (conjCalibratedAffineHom c23.affHom)).Vsrc p := by
    rintro p ⟨⟨i, y⟩, hpi, hyJ, ⟨a, u⟩, hfa, hy12, ⟨b, v⟩, hfb, hv23⟩; have hu_eq : atlasCoord C1b.phi (J1.f (i, y)) a = u := hfa.2
    have h1 := (h4re_compAff_props hC1 hC1b hC2b gJ1 gc12).2.1 i y a hyJ hfa.1 (by rw [hu_eq]; exact hy12)
    have hfb' : AtlasSame C2b.O C2b.phi ((conjCalibratedAffineHom c12.affHom).f (a, u)) (b, conjVec v) := by simpa [conjCalibratedAffineHom, conjAtlasPt, h4re_conjVec_invol] using (h4re_conj_atlasSame (C := C2)).mpr hfb
    have hfk := h4re_atlasSame_trans hC2b.1.1 h1.2.1 (by rw [hu_eq]; exact hfb'); have hfk_eq : atlasCoord C2b.phi ((h4CompAffHom C1b J1 (conjCalibratedAffineHom c12.affHom)).f (i, y)) b = conjVec v := hfk.2
    exact ⟨(i, y), hpi, h1.1, b, hfk.1, by rw [hfk_eq]; simpa [conjCalibratedAffineHom, conjAtlasSets, h4re_conjVec_invol] using hv23⟩
  have h1 := h4re_germEq_comp_left hC1 hC3 hC3b g13 g123 gJ3 hN13 (fun _ ⟨⟨i, y⟩, hpi, hy, ⟨k, w⟩, hfk, hw⟩ => ⟨(i, y), hpi, hy, k, hfk.1, by simpa [atlasCoord, hfk.2] using hw⟩) hGe13
  have h2 := h4re_germEq_comp_assoc hC1 hC2 hC3 hC3b g12 g23 gJ3 hN1.1 (fun p hp => (hN1.2 p hp).2 fun _ => Subset.rfl)
  have h3 := h4re_germEq_comp_right hC1 hC2 hC3b hc12 (h4re_compAff_props hC2 hC3 hC3b g23 gJ3).1 (h4re_compAff_props hC2 hC2b hC3b gJ2 gc23).1 hRC23.2
  have h4 := h4re_germEq_symm hC1 (h4re_germEq_comp_assoc hC1 hC2 hC2b hC3b g12 gJ2 gc23 hN2.1 (fun p hp => (hN2.2 p hp).2 fun _ => Subset.rfl))
  have h5 := h4re_germEq_comp_left hC1 hC2b hC3b (h4re_compAff_props hC1 hC2 hC2b g12 gJ2).1 (h4re_compAff_props hC1 hC1b hC2b gJ1 gc12).1 gc23 hN2.1 (fun p hp => (hN2.2 p hp).2 fun _ => Subset.rfl) hRC12.2
  have h6 := h4re_germEq_comp_assoc hC1 hC1b hC2b hC3b gJ1 gc12 gc23 hN3 hN3in
  have h7 := h4re_germEq_comp_right hC1 hC1b hC3b hJ1.1 (h4re_compAff_props hC1b hC2b hC3b gc12 gc23).1 (h4re_good_conj g123)
    (h4re_germEq_symm hC1b (h4re_germEq_conj_comp hC1 hC2 hC3 hC1b hC2b hC3b g12 g23 hN12 (fun _ ⟨⟨i, y⟩, hpi, hy, ⟨j, z⟩, hfj, hz⟩ => ⟨(i, y), hpi, hy, j, hfj.1, by simpa [atlasCoord, hfj.2] using hz⟩)))
  have h8 := h4re_germEq_comp_right hC1 hC1b hC3b hJ1.1 (h4re_good_conj g123) gc13 (h4re_germEq_symm hC1b (h4re_germEq_conj hGe13))
  exact ⟨hsp13 ▸ hG5d.2.1.2.2.2.1.2.2.2.2.1 _ _ hRC23.1 hRC12.1, h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC3 hC3b g123 gJ3).1 h1
    (h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC2 hC3b g12 (h4re_compAff_props hC2 hC3 hC3b g23 gJ3).1).1 h2
    (h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC2 hC3b g12 (h4re_compAff_props hC2 hC2b hC3b gJ2 gc23).1).1 h3
    (h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC2b hC3b (h4re_compAff_props hC1 hC2 hC2b g12 gJ2).1 gc23).1 h4
    (h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC2b hC3b (h4re_compAff_props hC1 hC1b hC2b gJ1 gc12).1 gc23).1 h5
    (h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC1b hC3b gJ1 (h4re_compAff_props hC1b hC2b hC3b gc12 gc23).1).1 h6
    (h4re_germEq_trans hC1 hC3b (h4re_compAff_props hC1 hC1b hC3b gJ1 (h4re_good_conj g123)).1 h7 h8))))))⟩

/-! ### 5b. Part (4a): Constructive Linked Ruling-Swapped Real-Structure Witness -/

section Witness

private def h4reSwapPhase (q : F1PhasePt) : F1PhasePt := (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1])
private def h4reSwapSym (P : F1ZSym) : F1ZSym := fun d y p => P d ![y 0, y 2, y 1] ![p 0, p 2, p 1]
private def h4reConjModPt (qt : G1ModPt) : G1ModPt := (![star (qt.1 1), star (qt.1 0)], star qt.2)

private lemma h4re_conicSector_oc : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd), fun _ hq _ hc => mul_ne_zero hc hq⟩

private lemma h4re_dirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hOU : IsOpen U) (v : E) :
    ∀ (k : ℕ) {f g : E → ℂ}, Set.EqOn f g U → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) ((fun h z => fderiv ℂ h z v)^[k] g) U
  | 0, _, _, h => h
  | k + 1, _, _, h => fun z hz => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hz) (h4re_dirD_iter_congr hOU v k h)))

private lemma h4re_dirD_iter_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hOU : IsOpen U) (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, Set.EqOn f (fun _ => 0) U → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) U
  | 0, _, h => h
  | k + 1, _, h => fun z hz => by
    rw [Function.iterate_succ_apply', congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hz) (h4re_dirD_iter_zero hOU v k h))), fderiv_const_apply]; rfl

private lemma h4re_dirD_iter_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] f) U
  | 0, _, hf => hf
  | k + 1, _, hf => by rw [Function.iterate_succ']; exact fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h4re_dirD_iter_ana v k hf z hz).fderiv

private lemma h4re_dirD_iter_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hOU : IsOpen U) (v : E) :
    ∀ (k : ℕ) {f g : E → ℂ}, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => f z + g z))
        (fun z => ((fun h x => fderiv ℂ h x v)^[k] f) z + ((fun h x => fderiv ℂ h x v)^[k] g) z) U
  | 0, _, _, _, _ => fun _ _ => rfl
  | k + 1, _, _, hf, hg => fun z hz => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hz) (h4re_dirD_iter_add hOU v k hf hg)))
    exact h1.trans (by rw [fderiv_fun_add (h4re_dirD_iter_ana v k hf z hz).differentiableAt (h4re_dirD_iter_ana v k hg z hz).differentiableAt]; rfl)

private lemma h4re_dirD_iter_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hOU : IsOpen U) (v : E) (c : ℂ) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => c * f z))
        (fun z => c * ((fun h x => fderiv ℂ h x v)^[k] f) z) U
  | 0, _, _ => fun _ _ => rfl
  | k + 1, _, hf => fun z hz => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hz) (h4re_dirD_iter_smul hOU v c k hf)))
    exact h1.trans (by rw [fderiv_const_mul (h4re_dirD_iter_ana v k hf z hz).differentiableAt]; rfl)

private lemma h4re_dirD_iter_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {U : Set E} (hOU : IsOpen U) (v w : E) (k l : ℕ) :
    ∀ {f : E → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] ((fun h z => fderiv ℂ h z w)^[l] f))
        ((fun h z => fderiv ℂ h z w)^[l] ((fun h z => fderiv ℂ h z v)^[k] f)) U := by
  have hcomm1 : ∀ {g : E → ℂ}, AnalyticOnNhd ℂ g U → ∀ q ∈ U, fderiv ℂ (fun z => fderiv ℂ g z w) q v = fderiv ℂ (fun z => fderiv ℂ g z v) q w := fun {g} hg q hq => by
    have h1 : fderiv ℂ (fun z => fderiv ℂ g z w) q v = (fderiv ℂ (fderiv ℂ g) q v) w :=
      congrArg (fun L : E →L[ℂ] ℂ => L v) ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp q (hg q hq).fderiv.differentiableAt.hasFDerivAt).fderiv
    have h2 : fderiv ℂ (fun z => fderiv ℂ g z v) q w = (fderiv ℂ (fderiv ℂ g) q w) v :=
      congrArg (fun L : E →L[ℂ] ℂ => L w) ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp q (hg q hq).fderiv.differentiableAt.hasFDerivAt).fderiv
    rw [h1, h2]; exact ((hg q hq).contDiffAt.isSymmSndFDerivAt le_top).eq v w
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ihk =>
    have hstep : ∀ (n : ℕ) {g : E → ℂ}, AnalyticOnNhd ℂ g U →
        Set.EqOn (fun z => fderiv ℂ ((fun h x => fderiv ℂ h x w)^[n] g) z v) ((fun h x => fderiv ℂ h x w)^[n] (fun z => fderiv ℂ g z v)) U := fun n => by
      induction n with
      | zero => intro _ _ _ _; rfl
      | succ n ihn => intro g hg q hq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact (hcomm1 (h4re_dirD_iter_ana w n hg) q hq).trans (h4re_dirD_iter_congr hOU w 1 (ihn hg) hq)
    intro f hf q hq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h4re_dirD_iter_congr hOU v 1 (ihk hf) hq).trans (hstep l (h4re_dirD_iter_ana v k hf) hq)

private lemma h4re_antilin_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (σ : E → E)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hsmul : ∀ (c : ℂ) a, σ (c • a) = star c • σ a) (hnorm : ∀ a, ‖σ a‖ = ‖a‖)
    {f : E → ℂ} {q : E} (hf : DifferentiableAt ℂ f (σ q)) (v : E) :
    fderiv ℂ (fun x => star (f (σ x))) q v = star (fderiv ℂ f (σ q) (σ v)) := by
  let L := fderiv ℂ f (σ q); have hL : HasFDerivAt f L (σ q) := hf.hasFDerivAt
  let Lc : E →L[ℂ] ℂ := LinearMap.mkContinuous { toFun := fun w => star (L (σ w)), map_add' := fun a b => by rw [hadd, map_add, star_add], map_smul' := fun c a => by rw [hsmul, map_smul]; simp }
    ‖L‖ fun w => by change ‖star (L (σ w))‖ ≤ _; rw [norm_star, ← hnorm w]; exact L.le_opNorm _
  have hLc : HasFDerivAt (fun x => star (f (σ x))) Lc q := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hL ⊢; intro c hc
    have hcont0 : Filter.Tendsto σ (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds_nhds]; intro ε hε; refine ⟨ε, hε, fun h hh => ?_⟩
      simpa [dist_zero_right, hnorm h] using hh
    filter_upwards [hcont0.eventually (hL hc)] with h hh
    have heq : star (f (σ (q + h))) - star (f (σ q)) - Lc h = star (f (σ q + σ h) - f (σ q) - L (σ h)) := by rw [hadd]; simp [Lc]
    rw [heq, norm_star, ← hnorm h]; exact hh
  exact congrArg (fun M : E →L[ℂ] ℂ => M v) hLc.fderiv

private lemma h4re_antilin_dirD_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (σ : E → E)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hsmul : ∀ (c : ℂ) a, σ (c • a) = star c • σ a) (hnorm : ∀ a, ‖σ a‖ = ‖a‖)
    {U : Set E} (hOU : IsOpen U) (hUσ : ∀ q ∈ U, σ q ∈ U) (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (f (σ z)))) (fun z => star (((fun h x => fderiv ℂ h x (σ v))^[k] f) (σ z))) U
  | 0, _, _ => fun _ _ => rfl
  | k + 1, _, hf => fun q hq => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hq) (h4re_antilin_dirD_iter σ hadd hsmul hnorm hOU hUσ v k hf)))
    exact h1.trans (h4re_antilin_fderiv σ hadd hsmul hnorm (h4re_dirD_iter_ana (σ v) k hf (σ q) (hUσ q hq)).differentiableAt v)

private lemma h4re_swapPhase_norm (q : F1PhasePt) : ‖h4reSwapPhase q‖ = ‖q‖ := by
  have hvec : ∀ v : F1Coord, ‖(![v 0, v 2, v 1] : F1Coord)‖ = ‖v‖ := fun v => by
    have hle : ∀ w : F1Coord, ‖(![w 0, w 2, w 1] : F1Coord)‖ ≤ ‖w‖ := fun w =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => by fin_cases i <;> [exact norm_le_pi_norm w 0; exact norm_le_pi_norm w 2; exact norm_le_pi_norm w 1]
    exact le_antisymm (hle v) (by have h2 := hle ![v 0, v 2, v 1]; convert h2 using 2; funext i; fin_cases i <;> rfl)
  simp only [h4reSwapPhase, Prod.norm_def, hvec]

private def h4reSwapCLM : F1PhasePt →L[ℂ] F1PhasePt :=
  LinearMap.mkContinuous
    { toFun := h4reSwapPhase
      map_add' := fun _ _ => by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])
      map_smul' := fun _ _ => by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase]) }
    1 fun q => by rw [one_mul]; exact (h4re_swapPhase_norm q).le

private lemma h4re_swap_dirD_iter {U : Set F1PhasePt} (hOU : IsOpen U) (hUsw : ∀ q ∈ U, h4reSwapPhase q ∈ U) (v : F1PhasePt) :
    ∀ (k : ℕ) {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => f (h4reSwapPhase z))) (fun z => ((fun h x => fderiv ℂ h x (h4reSwapPhase v))^[k] f) (h4reSwapPhase z)) U
  | 0, _, _ => fun _ _ => rfl
  | k + 1, _, hf => fun q hq => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := h4re_dirD_iter_congr hOU v 1 (h4re_swap_dirD_iter hOU hUsw v k hf) hq
    have hcomp := (h4re_dirD_iter_ana (h4reSwapPhase v) k hf (h4reSwapPhase q) (hUsw q hq)).differentiableAt.hasFDerivAt.comp q h4reSwapCLM.hasFDerivAt
    exact h1.trans (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv)

private lemma h4re_swap_iterPY {U : Set F1PhasePt} (hOU : IsOpen U) (hUsw : ∀ q ∈ U, h4reSwapPhase q ∈ U) (a0 a1 a2 : ℕ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterP ![a0, a1, a2] (fun z => f (h4reSwapPhase z)) q = f1IterP ![a0, a2, a1] f (h4reSwapPhase q) ∧
    f1IterY ![a0, a1, a2] (fun z => f (h4reSwapPhase z)) q = f1IterY ![a0, a2, a1] f (h4reSwapPhase q) := by
  have hgen : ∀ (v0 v1 v2 : F1PhasePt), h4reSwapPhase v0 = v0 → h4reSwapPhase v1 = v2 → h4reSwapPhase v2 = v1 →
      ((fun h z => fderiv ℂ h z v2)^[a2] ((fun h z => fderiv ℂ h z v1)^[a1] ((fun h z => fderiv ℂ h z v0)^[a0] (fun z => f (h4reSwapPhase z))))) q =
      ((fun h z => fderiv ℂ h z v2)^[a1] ((fun h z => fderiv ℂ h z v1)^[a2] ((fun h z => fderiv ℂ h z v0)^[a0] f))) (h4reSwapPhase q) := fun v0 v1 v2 h0 h1 h2 => by
    have hs0 : Set.EqOn ((fun h z => fderiv ℂ h z v0)^[a0] (fun z => f (h4reSwapPhase z))) (fun z => ((fun h x => fderiv ℂ h x v0)^[a0] f) (h4reSwapPhase z)) U := by simpa [h0] using h4re_swap_dirD_iter hOU hUsw v0 a0 hf
    have hf0 := h4re_dirD_iter_ana v0 a0 hf
    have hs1 : Set.EqOn ((fun h z => fderiv ℂ h z v1)^[a1] ((fun h z => fderiv ℂ h z v0)^[a0] (fun z => f (h4reSwapPhase z)))) (fun z => ((fun h x => fderiv ℂ h x v2)^[a1] ((fun h x => fderiv ℂ h x v0)^[a0] f)) (h4reSwapPhase z)) U :=
      fun z hz => (h4re_dirD_iter_congr hOU v1 a1 hs0 hz).trans (by simpa [h1] using h4re_swap_dirD_iter hOU hUsw v1 a1 hf0 hz)
    have hf1 := h4re_dirD_iter_ana v2 a1 hf0
    have hs2 : ((fun h z => fderiv ℂ h z v2)^[a2] (fun z => ((fun h x => fderiv ℂ h x v2)^[a1] ((fun h x => fderiv ℂ h x v0)^[a0] f)) (h4reSwapPhase z))) q =
        ((fun h x => fderiv ℂ h x v1)^[a2] ((fun h x => fderiv ℂ h x v2)^[a1] ((fun h x => fderiv ℂ h x v0)^[a0] f))) (h4reSwapPhase q) := by
      simpa only [h2] using h4re_swap_dirD_iter hOU hUsw v2 a2 hf1 hq
    exact (h4re_dirD_iter_congr hOU v2 a2 hs1 hq).trans (hs2.trans (h4re_dirD_iter_comm hOU v1 v2 a2 a1 hf0 (hUsw q hq)))
  constructor
  · exact hgen (0, Pi.single 0 1) (0, Pi.single 1 1) (0, Pi.single 2 1)
      (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])) (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])) (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase]))
  · exact hgen (Pi.single 0 1, 0) (Pi.single 1 1, 0) (Pi.single 2 1, 0)
      (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])) (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])) (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase]))

private lemma h4re_swapSym_localOpMap {U : Set F1PhasePt} (hUsw : ∀ q ∈ U, h4reSwapPhase q ∈ U) :
    f1IsLocalOpMap U U h4reSwapSym (fun g q => g (h4reSwapPhase q)) := by
  refine ⟨fun _ _ hPQ d q hq => hPQ d (h4reSwapPhase q) (hUsw q hq),
    fun d q _ => by unfold h4reSwapSym f1ZOne f1OfDrop f1DropOne; split_ifs <;> rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun m P hP => ⟨⟨fun d hd q hq => hP.1 d hd (h4reSwapPhase q) (hUsw q hq), hP.2.1, hP.2.2.1,
      fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 (h4reSwapPhase q) (hUsw q hq)).comp (h4reSwapCLM.analyticAt q),
        fun q hq c hc => by
          have hsm : h4reSwapPhase (q.1, c • q.2) = ((h4reSwapPhase q).1, c • (h4reSwapPhase q).2) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])
          change f1Piece (f1ToDrop m P) r (h4reSwapPhase (q.1, c • q.2)) = _; rw [hsm]; exact (hP.2.2.2.1 r).2 (h4reSwapPhase q) (hUsw q hq) c hc⟩,
      fun K hK hKU => let ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 _ (hK.image h4reSwapCLM.continuous) (by rintro _ ⟨q, hq, rfl⟩; exact hUsw q (hKU hq))
        ⟨M, A, hM, hA, fun r q hq => hG r (h4reSwapPhase q) ⟨q, hq, rfl⟩⟩⟩, fun _ _ => rfl⟩,
    fun m n P Q hP hQ d q hq => by
      change f1ZProd m n P Q d (h4reSwapPhase q).1 (h4reSwapPhase q).2 = f1ZProd m n (h4reSwapSym P) (h4reSwapSym Q) d q.1 q.2
      unfold f1ZProd f1OfDrop; split_ifs with hd
      · unfold f1DropProd f1MultiSum
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a0 ha0 => ?_
        set M : ℕ := (m + n - d).toNat - r - s - a0
        have hM : (m + n - d).toNat - r - s + 1 - a0 = M + 1 := by have := Finset.mem_range.mp ha0; omega
        rw [hM, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1M : a1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have h1 : M + 1 - 1 - a1 = M - a1 := by omega
        have h2 : (m + n - d).toNat - r - s - a0 - (M - a1) = a1 := by omega
        have h3 : (m + n - d).toNat - r - s - a0 - a1 = M - a1 := by omega
        rw [h1, h2, h3]
        have hP1 := (h4re_swap_iterPY hP.2.1 hUsw a0 a1 (M - a1) (hP.2.2.2.1 r).1 hq).1
        have hQ1 := (h4re_swap_iterPY hP.2.1 hUsw a0 a1 (M - a1) (hQ.2.2.2.1 s).1 hq).2
        have hmf : f1MultiFact ![a0, M - a1, a1] = f1MultiFact ![a0, a1, M - a1] := by unfold f1MultiFact; simp; ring
        change _ * f1IterP ![a0, M - a1, a1] (f1Piece (f1ToDrop m P) r) (h4reSwapPhase q) * f1IterY ![a0, M - a1, a1] (f1Piece (f1ToDrop n Q) s) (h4reSwapPhase q) = _
        rw [← hP1, ← hQ1, hmf]; rfl
      · rfl,
    fun m P hP d q hq => by
      change f1ZAdjoint m P d (h4reSwapPhase q).1 (h4reSwapPhase q).2 = f1ZAdjoint m (h4reSwapSym P) d q.1 q.2
      unfold f1ZAdjoint f1OfDrop; split_ifs with hd
      · unfold f1DropAdjoint f1MultiSum
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 ha0 => ?_
        set M : ℕ := (m - d).toNat - r - a0
        have hM : (m - d).toNat - r + 1 - a0 = M + 1 := by have := Finset.mem_range.mp ha0; omega
        rw [hM, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1M : a1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have h1 : M + 1 - 1 - a1 = M - a1 := by omega
        have h2 : (m - d).toNat - r - a0 - (M - a1) = a1 := by omega
        have h3 : (m - d).toNat - r - a0 - a1 = M - a1 := by omega
        rw [h1, h2, h3]
        have hneg_ana : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U := fun z hz =>
          ((hP.2.2.2.1 r).1 (z.1, -z.2) (by simpa [neg_one_smul] using hP.2.2.1 z hz (-1) (by norm_num))).comp (f := fun w : F1PhasePt => (w.1, -w.2)) (analyticAt_fst.prod analyticAt_snd.neg)
        have hneg_sw : f1NegMom (f1Piece (f1ToDrop m (h4reSwapSym P)) r) = fun z => f1NegMom (f1Piece (f1ToDrop m P) r) (h4reSwapPhase z) := by
          funext z; unfold f1NegMom f1Piece f1ToDrop h4reSwapSym h4reSwapPhase; congr 1; funext i; fin_cases i <;> simp
        have hY_eq : Set.EqOn (f1IterY ![a0, a1, M - a1] (f1NegMom (f1Piece (f1ToDrop m (h4reSwapSym P)) r))) (fun z => f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r)) (h4reSwapPhase z)) U := fun z hz => by
          rw [hneg_sw]; exact (h4re_swap_iterPY hP.2.1 hUsw a0 a1 (M - a1) hneg_ana hz).2
        have hY_ana : AnalyticOnNhd ℂ (f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r))) U :=
          h4re_dirD_iter_ana _ _ (h4re_dirD_iter_ana _ _ (h4re_dirD_iter_ana _ _ hneg_ana))
        have hP1 : f1IterP ![a0, a1, M - a1] (f1IterY ![a0, a1, M - a1] (f1NegMom (f1Piece (f1ToDrop m (h4reSwapSym P)) r))) q =
            f1IterP ![a0, M - a1, a1] (f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r))) (h4reSwapPhase q) :=
          (h4re_dirD_iter_congr hP.2.1 (0, Pi.single 2 1) _ (h4re_dirD_iter_congr hP.2.1 (0, Pi.single 1 1) _ (h4re_dirD_iter_congr hP.2.1 (0, Pi.single 0 1) _ hY_eq)) hq).trans
            (h4re_swap_iterPY hP.2.1 hUsw a0 a1 (M - a1) hY_ana hq).1
        have hmf : f1MultiFact ![a0, M - a1, a1] = f1MultiFact ![a0, a1, M - a1] := by unfold f1MultiFact; simp; ring
        change _ * f1IterP ![a0, M - a1, a1] (f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r))) (h4reSwapPhase q) = _
        rw [← hP1, hmf]
      · rfl⟩

private lemma h4re_expInvP0_analytic (c : ℂ) : f1ZIsAnalytic 0 f1ConicSector (g5ExpInvP0 c) := by
  have ⟨hO, hC⟩ := h4re_conicSector_oc
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ 0 := (by omega); simp [g5ExpInvP0, hnd], hO, hC, fun r => ?_, fun K hK hKs => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r = fun q : F1PhasePt => ((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r := by funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [hEq]; refine ⟨fun q hq => analyticAt_const.mul ((analyticAt_const.div (((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q) hq).pow r), fun q _ s _ => ?_⟩
    change ((r.factorial : ℂ))⁻¹ * (c / (s * q.2 0)) ^ r = s ^ ((0 : ℤ) - (r : ℤ)) * (((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r)
    rw [div_mul_eq_div_div, div_pow, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  · by_cases hKe : K.Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hKe ((((continuous_apply 0).comp continuous_snd).norm).continuousOn)
      have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKs hq0)
      refine ⟨1, max 1 (‖c‖ / ‖q0.2 0‖), zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r q hq => ?_⟩
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
      change ‖g5ExpInvP0 c ((0 : ℤ) - (r : ℤ)) q.1 q.2‖ ≤ _; simp only [g5ExpInvP0, hle, ↓reduceIte, htn, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_div]
      have hinv_le : ((r.factorial : ℝ))⁻¹ ≤ (r.factorial : ℝ) := by
        have hf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        exact (inv_le_one_of_one_le₀ hf).trans hf
      have hdiv_le : ‖c‖ / ‖q.2 0‖ ≤ max 1 (‖c‖ / ‖q0.2 0‖) := (div_le_div_of_nonneg_left (norm_nonneg c) hpos (hmin hq)).trans (le_max_right _ _)
      calc ((r.factorial : ℝ))⁻¹ * (‖c‖ / ‖q.2 0‖) ^ r ≤ (r.factorial : ℝ) * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r := mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hdiv_le r) (by positivity) (by positivity)
        _ = 1 * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r * (r.factorial : ℝ) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKe; subst hKe; exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private lemma h4re_expInvP0_dir_zero (c : ℂ) (r : ℕ) {v : F1PhasePt} (hv : v.2 0 = 0) :
    Set.EqOn (fun q => fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q v) (fun _ => 0) f1ConicSector := fun q hq => by
  let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  let g : ℂ → ℂ := fun z => ((r.factorial : ℂ))⁻¹ * (c / z) ^ r
  have hEq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r = g ∘ L := funext fun z => by simp [f1Piece, f1ToDrop, g5ExpInvP0, g, L]
  have hg : DifferentiableAt ℂ g (L q) := (analyticAt_const.mul ((analyticAt_const.div analyticAt_id hq).pow r)).differentiableAt
  dsimp only; rw [hEq, (hg.hasDerivAt.comp_hasFDerivAt q L.hasFDerivAt).fderiv]; simp [L, hv]

private lemma h4re_expInvP0_iterY0 (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ) (hα : α 0 + α 1 + α 2 ≠ 0) :
    Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
  have hO := h4re_conicSector_oc.1
  by_cases h0 : α 0 ≠ 0
  · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0; unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
    exact h4re_dirD_iter_zero hO _ (α 2) (h4re_dirD_iter_zero hO _ (α 1) (h4re_dirD_iter_zero hO _ k0 (h4re_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
  · by_cases h1 : α 1 ≠ 0
    · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1; unfold f1IterY; rw [not_not.mp h0, Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
      exact h4re_dirD_iter_zero hO _ (α 2) (h4re_dirD_iter_zero hO _ k1 (h4re_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
    · have h0' := not_not.mp h0; have h1' := not_not.mp h1; obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (show α 2 ≠ 0 by omega)
      unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
      exact h4re_dirD_iter_zero hO _ k2 (h4re_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)

private lemma h4re_expInvP0_algebra (c c1 c2 : ℂ) :
    f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne ∧ f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) ∧
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 c1) (g5ExpInvP0 c2)) (g5ExpInvP0 (c1 + c2)) ∧ g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 c) := by
  have hO := h4re_conicSector_oc.1
  have h0 : f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne := fun d q _ => by
    unfold g5ExpInvP0 f1ZOne f1OfDrop f1DropOne; split_ifs with h1 h2
    · rw [h2]; simp
    · simp [zero_div, zero_pow (show (-d).toNat ≠ 0 by omega)]
    · rfl
  have hadj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) := fun d q hq => by
    unfold f1ZAdjoint f1OfDrop; split_ifs with hd
    · unfold f1DropAdjoint; set k := (0 - d).toNat
      have hneg_eq : ∀ r : ℕ, Set.EqOn (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)) (f1Piece (f1ToDrop 0 (g5ExpInvP0 (-c))) r) f1ConicSector := fun r z _ => by
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
        simp only [f1NegMom, f1Piece, f1ToDrop, g5ExpInvP0, hle, ↓reduceIte, htn, Pi.neg_apply]; rw [div_neg, ← neg_div]
      rw [Finset.sum_eq_single k]
      · have hdk : (0 : ℤ) - (k : ℤ) = d := by omega
        change f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) k))) q) = g5ExpInvP0 (-c) d q.1 q.2
        rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]; rw [hneg_eq k hq]; change g5ExpInvP0 (-c) ((0 : ℤ) - (k : ℤ)) q.1 q.2 = _; rw [hdk]
      · intro r hr hne; have hrlt : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have hlen : (![a0, a1, k - r - a0 - a1] 0) + (![a0, a1, k - r - a0 - a1] 1) + (![a0, a1, k - r - a0 - a1] 2) ≠ 0 := by have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
        have hYeq : Set.EqOn (f1IterY ![a0, a1, k - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))) (fun _ => 0) f1ConicSector := fun z hz =>
          (h4re_dirD_iter_congr hO _ _ (h4re_dirD_iter_congr hO _ _ (h4re_dirD_iter_congr hO _ _ (hneg_eq r))) hz).trans (h4re_expInvP0_iterY0 (-c) r _ hlen hz)
        have hPz := h4re_dirD_iter_zero hO (0, Pi.single 2 1) (k - r - a0 - a1) (h4re_dirD_iter_zero hO (0, Pi.single 1 1) a1 (h4re_dirD_iter_zero hO (0, Pi.single 0 1) a0 hYeq)) hq
        change ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ * f1IterP ![a0, a1, k - r - a0 - a1] _ q = 0; rw [show f1IterP ![a0, a1, k - r - a0 - a1] _ q = 0 from hPz, mul_zero]
      · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
    · simp [g5ExpInvP0, hd]
  have hprod : ∀ a b : ℂ, f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 a) (g5ExpInvP0 b)) (g5ExpInvP0 (a + b)) := fun a b d q hq => by
    unfold f1ZProd f1OfDrop; rw [zero_add]; split_ifs with hd
    · set k := (0 - d).toNat; unfold f1DropProd
      have hterm : ∀ r ∈ Finset.range (k + 1), (∑ s ∈ Finset.range (k + 1 - r), f1MultiSum (k - r - s) fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r) (q.1, q.2) * f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 b)) s) (q.1, q.2)) =
          ((r.factorial : ℂ))⁻¹ * (a / q.2 0) ^ r * (((k - r).factorial : ℂ))⁻¹ * (b / q.2 0) ^ (k - r) := fun r hr => by
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); rw [Finset.sum_eq_single (k - r)]
        · rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, g5ExpInvP0]; ring
        · intro s hs hne; have hsk : s < k - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have hlen : (![a0, a1, k - r - s - a0 - a1] 0) + (![a0, a1, k - r - s - a0 - a1] 1) + (![a0, a1, k - r - s - a0 - a1] 2) ≠ 0 := by have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
          dsimp only; rw [h4re_expInvP0_iterY0 b s _ hlen hq, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
      rw [Finset.sum_congr rfl hterm]; simp only [g5ExpInvP0, hd, ↓reduceIte]; change _ = ((k.factorial : ℂ))⁻¹ * ((a + b) / q.2 0) ^ k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hkf; rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul, add_div, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hch : (k.factorial : ℂ) = (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) := by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).symm
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      rw [hch]; field_simp [hrf, hkrf]
    · simp [g5ExpInvP0, hd]
  refine ⟨h0, hadj, hprod c1 c2, h4re_expInvP0_analytic c, ⟨(h4re_expInvP0_analytic c).1, fun _ _ => by simp [g5ExpInvP0]⟩,
    h4re_eqOn_trans (h4re_prod_congr hO hadj (h4re_eqOn_refl _)) (h4re_eqOn_trans (by simpa [neg_add_cancel] using hprod (-c) c) h0),
    h4re_eqOn_trans (h4re_prod_congr hO (h4re_eqOn_refl _) hadj) (h4re_eqOn_trans (by simpa [add_neg_cancel] using hprod c (-c)) h0)⟩

private lemma h4re_expInvP0_g1Act (c : ℂ) (f : G1ModForm) (r : ℕ) (q : G1Q) (t : ℂ) :
    g1Act 0 (g5ExpInvP0 c) f r q t = ∑ r0 ∈ Finset.range (r + 1), (((r - r0).factorial : ℂ))⁻¹ * c ^ (r - r0) * t ^ (-((r - r0 : ℕ) : ℤ)) * f r0 q t := by
  have hO := h4re_conicSector_oc.1
  have hTay : ∀ (l h b0 b1 : ℕ), g1SymTaylorCoeff 0 (g5ExpInvP0 c) l h ![b0, b1] q = if h = 0 ∧ b0 = 0 ∧ b1 = 0 then ((l.factorial : ℂ))⁻¹ * c ^ l else 0 := fun l h b0 b1 => by
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ f1ConicSector := by simp [f1ConicSector]
    unfold g1SymTaylorCoeff; change _ * ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l)))) (![0, q 0, q 1], ![1, 0, 0]) = _
    by_cases hcond : h = 0 ∧ b0 = 0 ∧ b1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hcond; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    · simp only [hcond, ↓reduceIte]; suffices ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l)))) (![0, q 0, q 1], ![1, 0, 0]) = 0 by rw [this, mul_zero]
      by_cases hb1 : b1 ≠ 0
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb1; rw [Function.iterate_succ_apply]
        exact h4re_dirD_iter_zero hO _ h (h4re_dirD_iter_zero hO _ b0 (h4re_dirD_iter_zero hO _ k (h4re_expInvP0_dir_zero c l (v := (0, Pi.single 2 1)) (by simp)))) hpt
      · push Not at hb1; subst hb1; rw [Function.iterate_zero_apply]
        by_cases hb0 : b0 ≠ 0
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0; rw [Function.iterate_succ_apply]
          exact h4re_dirD_iter_zero hO _ h (h4re_dirD_iter_zero hO _ k (h4re_expInvP0_dir_zero c l (v := (0, Pi.single 1 1)) (by simp))) hpt
        · push Not at hb0; subst hb0; rw [Function.iterate_zero_apply]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 from fun h0 => hcond ⟨h0, rfl, rfl⟩); rw [Function.iterate_succ_apply]
          exact h4re_dirD_iter_zero hO _ k (h4re_expInvP0_dir_zero c l (v := (Pi.single 0 1, 0)) rfl) hpt
  unfold g1Act; refine Finset.sum_congr rfl fun r0 hr0 => ?_
  have hr0r : r0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0); rw [Finset.sum_eq_single (r - r0)]
  · have hsub : r + 1 - r0 - (r - r0) = 1 := by omega
    rw [hsub, Finset.sum_range_one]; simp only [Nat.sub_zero, Finset.sum_range_one, Nat.sub_self]; rw [hTay (r - r0) 0 0 0]; simp [g1ModIterQ, g1ModPiece]; ring
  · intro l hl hne; have hlt : l < r - r0 := lt_of_le_of_ne (by have := Finset.mem_range.mp hl; omega) hne
    refine Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun b0 hb0 => ?_
    have hnot : ¬ (h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by have := Finset.mem_range.mp hh; have := Finset.mem_range.mp hb0; omega
    dsimp only; rw [hTay l h b0 (r - r0 - l - h - b0)]; simp [hnot]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim

private lemma h4re_expInvP0_ad_y0_neg2 (c : ℂ) :
    let q0 : F1PhasePt := (0, ![1, 0, 0]); q0 ∈ f1ConicSector ∧ g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
  intro q0; have hO := h4re_conicSector_oc.1; have hq0 : q0 ∈ f1ConicSector := by simp [q0, f1ConicSector]
  refine ⟨hq0, ?_⟩
  have hDY_y0 : ∀ (i : Fin 3) (q : F1PhasePt), f1DY i (fun z : F1PhasePt => z.1 0) q = if i = 0 then 1 else 0 := fun i q => by
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    rw [f1DY, show (fun z : F1PhasePt => z.1 0) = L from rfl, L.fderiv]; fin_cases i <;> simp [L]
  have hconst0 : ∀ (i : Fin 3) (k : ℕ) (val : ℂ) (z : F1PhasePt), (f1DY i)^[k] (fun _ : F1PhasePt => val) z = if k = 0 then val else 0 := fun i k val => by
    induction k with
    | zero => intro _; simp
    | succ k _ =>
      intro z; rw [Function.iterate_succ_apply, show f1DY i (fun _ : F1PhasePt => val) = fun _ => 0 from funext fun _ => by unfold f1DY; rw [fderiv_const_apply]; rfl]
      have h0 : ∀ m w, (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) w = 0 := fun m => by induction m with | zero => intro _; rfl | succ m ihm => intro w; rw [Function.iterate_succ_apply', show (f1DY i)^[m] (fun _ => 0) = fun _ => 0 from funext ihm]; unfold f1DY; rw [fderiv_const_apply]; rfl
      simp [h0]
  have hIterY_y0 : ∀ (α : Fin 3 → ℕ) (q : F1PhasePt), f1IterY α (fun z : F1PhasePt => z.1 0) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 0 else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then 1 else 0 := fun α q => by
    unfold f1IterY
    have hz1 : ∀ i, f1DY i (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := fun i => funext fun _ => by unfold f1DY; rw [fderiv_const_apply]; rfl
    have h0fun : ∀ i n, (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := fun i n => funext fun w => by rw [hconst0]; split_ifs <;> rfl
    cases h0 : α 0 with
    | zero =>
      rw [Function.iterate_zero_apply]; cases h1 : α 1 with
      | zero => rw [Function.iterate_zero_apply]; cases h2 : α 2 with | zero => simp | succ k2 => rw [Function.iterate_succ_apply, show f1DY 2 (fun z : F1PhasePt => z.1 0) = fun _ => 0 from funext fun z => by simp [hDY_y0], hconst0]; simp
      | succ k1 => rw [Function.iterate_succ_apply, show f1DY 1 (fun z : F1PhasePt => z.1 0) = fun _ => 0 from funext fun z => by simp [hDY_y0], h0fun, hconst0]; simp
    | succ k0 =>
      rw [Function.iterate_succ_apply, show f1DY 0 (fun z : F1PhasePt => z.1 0) = fun _ => 1 from funext fun z => by simp [hDY_y0]]
      cases k0 with
      | zero =>
        rw [Function.iterate_zero_apply]; cases h1 : α 1 with
        | zero => rw [Function.iterate_zero_apply]; cases h2 : α 2 with | zero => simp | succ k2 => rw [Function.iterate_succ_apply, hz1, hconst0]; simp
        | succ k1 => rw [Function.iterate_succ_apply, hz1, h0fun, hconst0]; simp
      | succ k0' => rw [Function.iterate_succ_apply, hz1, h0fun, h0fun, hconst0]; simp
  have hDP0_inv : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 = -c := by
    rw [show f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1 = fun q : F1PhasePt => c * (q.2 0)⁻¹ from funext fun q => by simp [f1Piece, f1ToDrop, g5ExpInvP0, div_eq_mul_inv], f1DP]
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have h2 := ((hasDerivAt_inv (by simp [L, q0])).comp_hasFDerivAt q0 L.hasFDerivAt).const_mul c
    change (fderiv ℂ (fun q => c * ((fun y => y⁻¹) ∘ L) q) q0) (0, Pi.single 0 1) = -c; rw [h2.fderiv]; simp [L, q0]
  have hDP0_one : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 = 0 := by
    rw [show f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0 = fun _ : F1PhasePt => (1 : ℂ) from funext fun _ => by simp [f1Piece, f1ToDrop, g5ExpInvP0], f1DP, fderiv_const_apply]; rfl
  unfold g5Ad; rw [h4re_prod_congr hO (h4re_eqOn_refl _) (h4re_expInvP0_algebra c c c).2.1 (-2) q0 hq0]
  have houter : f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 =
      ∑ r ∈ Finset.range 3, f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(r : ℤ)) q0.1 q0.2 * g5ExpInvP0 (-c) (-((2 - r : ℕ) : ℤ)) q0.1 q0.2 := by
    unfold f1ZProd f1OfDrop f1DropProd; simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte, show (0 - (-2 : ℤ)).toNat = 2 by norm_num]
    refine Finset.sum_congr rfl fun r hr => ?_; have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); rw [Finset.sum_eq_single (2 - r)]
    · rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    · intro s hs hne; have hslt : s < 2 - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      have hlen : (![a0, a1, 2 - r - s - a0 - a1] 0) + (![a0, a1, 2 - r - s - a0 - a1] 1) + (![a0, a1, 2 - r - s - a0 - a1] 2) ≠ 0 := by have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
      dsimp only; rw [h4re_expInvP0_iterY0 (-c) s _ hlen hq0, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  have hY0 : ∀ α : Fin 3 → ℕ, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) q0 = 0 := fun α => by
    unfold f1IterY; have h0f : ∀ i m, (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := fun i m => funext fun w => by rw [hconst0]; split_ifs <;> rfl
    rw [h0f, h0f, h0f]
  have hy0_piece : ∀ r : ℕ, f1Piece (f1ToDrop 0 (f1ZCoordY 0)) r = if r = 0 then (fun z : F1PhasePt => z.1 0) else (fun _ => 0) := fun r => by
    funext z; cases r with
    | zero => simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ k => simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hP_at : ∀ k : ℕ, f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(k : ℤ)) q0.1 q0.2 =
      if k = 0 then 0 else f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) (k - 1)) q0 := fun k => by
    unfold f1ZProd f1OfDrop; simp only [zero_add, show (-(k : ℤ)) ≤ 0 by omega, ↓reduceIte, show (0 - (-(k : ℤ))).toNat = k by omega]
    unfold f1DropProd
    have hinner : ∀ r ∈ Finset.range (k + 1), (∑ s ∈ Finset.range (k + 1 - r), f1MultiSum (k - r - s) fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 * f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) s) q0) =
        if k - r = 1 then f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 else 0 := fun r hr => by
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, hy0_piece 0]; simp only [↓reduceIte]
        by_cases hkr : k - r = 1
        · rw [hkr]; simp only [↓reduceIte]; unfold f1MultiSum
          rw [Finset.sum_eq_single 1]
          · rw [show 1 + 1 - 1 = 1 by decide, Finset.sum_range_one]; simp [f1MultiFact, f1IterP, hIterY_y0]
          · intro a0 ha0 hne; have ha00 : a0 = 0 := by have := Finset.mem_range.mp ha0; omega
            subst ha00; refine Finset.sum_eq_zero fun a1 _ => ?_; dsimp only; rw [hIterY_y0]; simp [q0]
          · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
        · simp only [hkr, ↓reduceIte]; refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          dsimp only; rw [hIterY_y0]
          have h1 : ¬ (a0 = 1 ∧ a1 = 0 ∧ k - r - a0 - a1 = 0) := by have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; omega
          simp [q0, h1]
      · intro s _ hs0; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only; rw [hy0_piece s]; simp only [hs0, ↓reduceIte]; rw [hY0, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
    rw [Finset.sum_congr rfl hinner]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [Finset.sum_eq_single k']
      · simp
      · intro r hr hne; simp only [show k' + 1 - r ≠ 1 by have := Finset.mem_range.mp hr; omega, ↓reduceIte]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  have hP0 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) 0 q0.1 q0.2 = 0 := by simpa using hP_at 0
  have hP1 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-1) q0.1 q0.2 = 0 := by simpa [hDP0_one] using hP_at 1
  have hP2 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by simpa [hDP0_inv] using hP_at 2
  rw [houter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp only [Nat.cast_zero, neg_zero, Nat.cast_one, Nat.cast_ofNat, Nat.sub_self]
  rw [hP0, hP1, hP2]; simp [g5ExpInvP0]

private lemma h4re_extend_analytic_op (U : Set F1PhasePt) (hOU : IsOpen U) (hCU : f1IsConic U) (Qt : ℤ → F1ZSym → F1ZSym)
    (hloc : ∀ m P P', f1ZIsAnalytic m U P → f1ZIsAnalytic m U P' → f1ZEqOn U P P' → f1ZEqOn U (Qt m P) (Qt m P'))
    (hfilt : ∀ m m' P, m ≤ m' → f1ZIsAnalytic m U P → f1ZEqOn U (Qt m' P) (Qt m P))
    (hlin : ∀ m c P1 P2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → f1ZEqOn U (Qt m (f1ZAdd P1 P2)) (f1ZAdd (Qt m P1) (Qt m P2)) ∧ f1ZEqOn U (Qt m (f1ZSmul c P1)) (f1ZSmul c (Qt m P1))) :
    ∃ k : F1ZSym → F1ZSym, (∀ P Q, f1ZEqOn U P Q → f1ZEqOn U (k P) (k Q)) ∧ (∀ P Q, f1ZEqOn U (k (f1ZAdd P Q)) (f1ZAdd (k P) (k Q))) ∧ (∀ c P, f1ZEqOn U (k (f1ZSmul c P)) (f1ZSmul c (k P))) ∧ (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k P) (Qt m P)) := by
  have hZeroA : ∀ m : ℤ, f1ZIsAnalytic m U f1ZZero := fun m => ⟨fun _ _ _ _ => rfl, hOU, hCU, fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩, fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
  have hAddA : ∀ {m : ℤ} {P Q : F1ZSym}, f1ZIsAnalytic m U P → f1ZIsAnalytic m U Q → f1ZIsAnalytic m U (f1ZAdd P Q) := fun {m P Q} hP hQ =>
    ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq], hP.2.1, hP.2.2.1,
     fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).add ((hQ.2.2.2.1 r).1 q hq), fun q hq c hc => by change f1Piece (f1ToDrop m P) r _ + f1Piece (f1ToDrop m Q) r _ = _; rw [(hP.2.2.2.1 r).2 q hq c hc, (hQ.2.2.2.1 r).2 q hq c hc, ← mul_add]; rfl⟩,
     fun K hK hKU => let ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKU; let ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKU
       ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left A1 A2), fun r q hq => (norm_add_le _ _).trans (by
         have h1 := (hG1 r q hq).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r) hM1) (Nat.cast_nonneg _))
         have h2 := (hG2 r q hq).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r) hM2) (Nat.cast_nonneg _))
         exact (add_le_add h1 h2).trans_eq (by ring))⟩⟩
  have hSmulA : ∀ {m : ℤ} (c : ℂ) {P : F1ZSym}, f1ZIsAnalytic m U P → f1ZIsAnalytic m U (f1ZSmul c P) := fun {m} c {P} hP =>
    ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq], hP.2.1, hP.2.2.1,
     fun r => ⟨fun q hq => analyticAt_const.mul ((hP.2.2.2.1 r).1 q hq), fun q hq s hs => by change c * f1Piece (f1ToDrop m P) r _ = s ^ (m - (r : ℤ)) * (c * f1Piece (f1ToDrop m P) r q); rw [(hP.2.2.2.1 r).2 q hq s hs]; ring⟩,
     fun K hK hKU => let ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
       ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r q hq => by change ‖c * P _ _ _‖ ≤ _; rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg _)).trans_eq (by ring)⟩⟩
  have hShiftA : ∀ {m m' : ℤ} {P : F1ZSym}, m ≤ m' → f1ZIsAnalytic m U P → f1ZIsAnalytic m' U P := fun {m m' P} hle hP => by
    set k : ℕ := (m' - m).toNat; have hk : m' - (k : ℤ) = m := by omega
    refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
    · by_cases hr : r < k
      · exact ⟨fun q hq => (analyticAt_const (v := (0 : ℂ))).congr (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => (hP.1 (m' - r) (by omega) z hz).symm),
          fun q hq c hc => by change P (m' - (r : ℤ)) q.1 (c • q.2) = c ^ (m' - (r : ℤ)) * P (m' - (r : ℤ)) q.1 q.2; rw [hP.1 (m' - r) (by omega) (q.1, c • q.2) (hP.2.2.1 q hq c hc), hP.1 (m' - r) (by omega) q hq, mul_zero]⟩
      · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
        have heq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - k) := funext fun q => by change P (m' - r) q.1 q.2 = P (m - (r - k : ℕ)) q.1 q.2; rw [hsub]
        rw [heq]; exact ⟨(hP.2.2.2.1 (r - k)).1, fun q hq c hc => by rw [hsub]; exact (hP.2.2.2.1 (r - k)).2 q hq c hc⟩
    · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
      refine ⟨M, max A 1, hM, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun r q hq => ?_⟩
      by_cases hr : r < k
      · change ‖P (m' - r) q.1 q.2‖ ≤ _; rw [hP.1 (m' - r) (by omega) q (hKU hq), norm_zero]; positivity
      · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
        change ‖P (m' - r) q.1 q.2‖ ≤ _; rw [hsub]
        have h1 := hG (r - k) q hq
        have hA1 : A ^ (r - k) ≤ (max A 1) ^ r := (pow_le_pow_left₀ hA.le (le_max_left _ _) _).trans (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le r k))
        have hf1 : ((r - k).factorial : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.sub_le r k)
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA1 hM) hf1 (Nat.cast_nonneg _) (mul_nonneg hM (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)))
  let V := ℤ × U → ℂ; let res : F1ZSym → V := fun P x => P x.1 x.2.1.1 x.2.1.2
  let S : Submodule ℂ V :=
    { carrier := {v : V | ∃ m P, f1ZIsAnalytic m U P ∧ res P = v}
      zero_mem' := ⟨0, f1ZZero, hZeroA 0, rfl⟩
      add_mem' := by rintro _ _ ⟨m1, P1, hP1, rfl⟩ ⟨m2, P2, hP2, rfl⟩; exact ⟨max m1 m2, f1ZAdd P1 P2, hAddA (hShiftA (le_max_left _ _) hP1) (hShiftA (le_max_right _ _) hP2), rfl⟩
      smul_mem' := by rintro c _ ⟨m, P, hP, rfl⟩; exact ⟨m, f1ZSmul c P, hSmulA c hP, rfl⟩ }
  have hwd : ∀ (v : S) (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P → res P = v.1 → ∀ x : ℤ × U, Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2 = Qt m P x.1 x.2.1.1 x.2.1.2 := fun v m P hP hres x => by
    set m0 := Classical.choose v.2; set P0 := Classical.choose (Classical.choose_spec v.2); have hspec := Classical.choose_spec (Classical.choose_spec v.2)
    have hEq : f1ZEqOn U P0 P := fun d q hq => congrFun (hspec.2.trans hres.symm) (d, ⟨q, hq⟩)
    exact (hfilt m0 (max m0 m) P0 (le_max_left _ _) hspec.1 x.1 x.2.1 x.2.2).symm.trans
      ((hloc (max m0 m) P0 P (hShiftA (le_max_left _ _) hspec.1) (hShiftA (le_max_right _ _) hP) hEq x.1 x.2.1 x.2.2).trans (hfilt m (max m0 m) P (le_max_right _ _) hP x.1 x.2.1 x.2.2))
  classical
  let T0 : S →ₗ[ℂ] V :=
    { toFun := fun v x => Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
      map_add' := fun v1 v2 => by
        obtain ⟨m1, P1, hP1, hr1⟩ := v1.2; obtain ⟨m2, P2, hP2, hr2⟩ := v2.2; set M := max m1 m2; funext x
        have hP1M := hShiftA (le_max_left m1 m2) hP1; have hP2M := hShiftA (le_max_right m1 m2) hP2
        have hadd_res : res (f1ZAdd P1 P2) = (v1 + v2).1 := funext fun y => by change P1 _ _ _ + P2 _ _ _ = v1.1 y + v2.1 y; rw [← congrFun hr1 y, ← congrFun hr2 y]
        rw [hwd (v1 + v2) M (f1ZAdd P1 P2) (hAddA hP1M hP2M) hadd_res x, (hlin M 1 P1 P2 hP1M hP2M).1 x.1 x.2.1 x.2.2]
        change Qt M P1 x.1 x.2.1.1 x.2.1.2 + Qt M P2 x.1 x.2.1.1 x.2.1.2 = Qt (Classical.choose v1.2) (Classical.choose (Classical.choose_spec v1.2)) x.1 x.2.1.1 x.2.1.2 + Qt (Classical.choose v2.2) (Classical.choose (Classical.choose_spec v2.2)) x.1 x.2.1.1 x.2.1.2
        rw [hwd v1 M P1 hP1M hr1 x, hwd v2 M P2 hP2M hr2 x]
      map_smul' := fun c v => by
        obtain ⟨m, P, hP, hr⟩ := v.2; funext x
        have hsm_res : res (f1ZSmul c P) = (c • v).1 := funext fun y => by change c * P _ _ _ = c * v.1 y; rw [← congrFun hr y]
        rw [hwd (c • v) m (f1ZSmul c P) (hSmulA c hP) hsm_res x, (hlin m c P P hP hP).2 x.1 x.2.1 x.2.2]
        change c * Qt m P x.1 x.2.1.1 x.2.1.2 = c * Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
        rw [hwd v m P hP hr x] }
  obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
  let T : V →ₗ[ℂ] V := T0.comp (Submodule.projectionOnto S Rcomp hRcomp)
  let k : F1ZSym → F1ZSym := fun P d y p => if h : (y, p) ∈ U then T (res P) (d, ⟨(y, p), h⟩) else 0
  exact ⟨k, fun P Q hPQ d q hq => by have hres : res P = res Q := funext fun x => hPQ x.1 x.2.1 x.2.2; simp only [k, hq, ↓reduceDIte, hres],
    fun P Q d q hq => by simp only [k, hq, ↓reduceDIte, show res (f1ZAdd P Q) = res P + res Q from rfl, map_add, f1ZAdd]; rfl,
    fun c P d q hq => by simp only [k, hq, ↓reduceDIte, show res (f1ZSmul c P) = c • res P from rfl, map_smul, f1ZSmul]; rfl,
    fun m P hP d q hq => by
      have hmem : res P ∈ S := ⟨m, P, hP, rfl⟩
      simp only [k, hq, ↓reduceDIte, T, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hRcomp ⟨res P, hmem⟩]
      exact hwd ⟨res P, hmem⟩ m P hP rfl (d, ⟨q, hq⟩)⟩

private lemma h4re_conjModPt_props :
    (∀ a b, h4reConjModPt (a + b) = h4reConjModPt a + h4reConjModPt b) ∧
    (∀ (c : ℂ) a, h4reConjModPt (c • a) = star c • h4reConjModPt a) ∧
    (∀ a, ‖h4reConjModPt a‖ = ‖a‖) ∧ Continuous h4reConjModPt := by
  have hnorm : ∀ qt : G1ModPt, ‖h4reConjModPt qt‖ = ‖qt‖ := fun qt => by
    have hle : ∀ w : G1Q, ‖(![star (w 1), star (w 0)] : G1Q)‖ ≤ ‖w‖ := fun w =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => by fin_cases i <;> [simpa [norm_star] using norm_le_pi_norm w 1; simpa [norm_star] using norm_le_pi_norm w 0]
    have hq : ‖(![star (qt.1 1), star (qt.1 0)] : G1Q)‖ = ‖qt.1‖ := le_antisymm (hle qt.1) (by have h2 := hle ![star (qt.1 1), star (qt.1 0)]; convert h2 using 2; funext i; fin_cases i <;> simp)
    simp only [h4reConjModPt, Prod.norm_def, hq, norm_star]
  refine ⟨fun _ _ => by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4reConjModPt],
    fun _ _ => by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4reConjModPt], hnorm,
    (continuous_pi fun i => by fin_cases i <;> [exact continuous_star.comp ((continuous_apply 1).comp continuous_fst); exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)]).prodMk (continuous_star.comp continuous_snd)⟩

private lemma h4re_modFormConj_analytic {d : ℤ} {f : G1ModForm} (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := by
  have ⟨hadd, hsm, hnorm, hcont⟩ := h4re_conjModPt_props
  have hMem : ∀ qt ∈ g1ConeDom Set.univ, h4reConjModPt qt ∈ g1ConeDom Set.univ := fun _ hqt => ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩, fun K hK hKW => ?_⟩
  · obtain ⟨p, rad, hp⟩ := (hf.2.2.2.1 r).1 (h4reConjModPt qt) (hMem qt hqt)
    let pC : FormalMultilinearSeries ℂ G1ModPt ℂ := fun n => MultilinearMap.mkContinuous
      { toFun := fun v => star (p n (fun i => h4reConjModPt (v i)))
        map_update_add' := fun v i x y => by classical
          have h1 : (fun j => h4reConjModPt (Function.update v i (x + y) j)) = Function.update (fun j => h4reConjModPt (v j)) i (h4reConjModPt x + h4reConjModPt y) := funext fun j => by by_cases hj : j = i <;> simp [hj, hadd]
          have h2 : (fun j => h4reConjModPt (Function.update v i x j)) = Function.update (fun j => h4reConjModPt (v j)) i (h4reConjModPt x) := funext fun j => by by_cases hj : j = i <;> simp [hj]
          have h3 : (fun j => h4reConjModPt (Function.update v i y j)) = Function.update (fun j => h4reConjModPt (v j)) i (h4reConjModPt y) := funext fun j => by by_cases hj : j = i <;> simp [hj]
          rw [h1, h2, h3, (p n).map_update_add, star_add]
        map_update_smul' := fun v i c x => by classical
          have h1 : (fun j => h4reConjModPt (Function.update v i (c • x) j)) = Function.update (fun j => h4reConjModPt (v j)) i (star c • h4reConjModPt x) := funext fun j => by by_cases hj : j = i <;> simp [hj, hsm]
          have h2 : (fun j => h4reConjModPt (Function.update v i x j)) = Function.update (fun j => h4reConjModPt (v j)) i (h4reConjModPt x) := funext fun j => by by_cases hj : j = i <;> simp [hj]
          rw [h1, h2, (p n).map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
      ‖p n‖ fun v => by change ‖star (p n _)‖ ≤ _; rw [norm_star]; exact ((p n).le_opNorm _).trans_eq (by simp_rw [hnorm])
    have hrad : p.radius ≤ pC.radius := by
      rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]; refine iSup_le fun r' => iSup_le fun C => iSup_le fun hC => le_iSup_of_le r' (le_iSup_of_le C (le_iSup_of_le ?_ le_rfl))
      intro n; exact (mul_le_mul_of_nonneg_right (MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (pow_nonneg r'.coe_nonneg n)).trans (hC n)
    refine ⟨pC, rad, hp.r_le.trans hrad, hp.r_pos, fun {y} hy => ?_⟩
    have hy' : h4reConjModPt y ∈ Metric.eball (0 : G1ModPt) rad := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy ⊢
      have hnn : ‖h4reConjModPt y‖₊ = ‖y‖₊ := NNReal.eq (hnorm y)
      rw [hnn]; exact hy
    have hsum := HasSum.map (hp.hasSum hy') (starAddEquiv : ℂ ≃+ ℂ) continuous_star
    rw [show ((starAddEquiv : ℂ ≃+ ℂ) ∘ fun n => p n (fun _ => h4reConjModPt y)) = fun n => pC n (fun _ => y) from funext fun _ => rfl, ← hadd] at hsum; exact hsum
  · change star (g1ModPiece f r (h4reConjModPt (qt.1, c * qt.2))) = _
    rw [show h4reConjModPt (qt.1, c * qt.2) = ((h4reConjModPt qt).1, star c * (h4reConjModPt qt).2) by simp [h4reConjModPt], (hf.2.2.2.1 r).2 (h4reConjModPt qt) (hMem qt hqt) (star c) (star_ne_zero.mpr hc), star_mul', star_zpow₀, star_star]; rfl
  · obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 _ (hK.image hcont) (by rintro _ ⟨qt, hqt, rfl⟩; exact hMem qt (hKW hqt))
    exact ⟨M, A, hM, hA, fun r qt hqt => by change ‖star (f r (h4reConjModPt qt).1 (h4reConjModPt qt).2)‖ ≤ _; rw [norm_star]; exact hG r (h4reConjModPt qt) ⟨qt, hqt, rfl⟩⟩

private lemma h4re_modFormConj_g1Act (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) {m d : ℤ} {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P) (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    g1ModEqOn (g1ConeDom Set.univ) (g5ModFormConj (g1Act m P f)) (g1Act m (h4reSwapSym (f1ZConj P)) (g5ModFormConj f)) := by
  have hOW := hf.1; have hOTube := hP.2.1; have ⟨haddM, hsmM, hnormM, _⟩ := h4re_conjModPt_props
  have hMemW : ∀ qt ∈ g1ConeDom Set.univ, h4reConjModPt qt ∈ g1ConeDom Set.univ := fun _ hqt => ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  have hTubeConj : ∀ z ∈ g1Tube Set.univ 1 1, g5ConjPhasePt z ∈ g1Tube Set.univ 1 1 := fun z hz =>
    ⟨star_ne_zero.mpr hz.1, Set.mem_univ _, by simpa [g5ConjPhasePt, conjVec, norm_star] using hz.2.2.1, by simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.1, by simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.2⟩
  have hTubeConjEq : f1ConjPhaseSet (g1Tube Set.univ 1 1) = g1Tube Set.univ 1 1 := by
    ext z; exact ⟨fun hz => by have h := hTubeConj (conjVec z.1, conjVec z.2) hz; change g5ConjPhasePt (g5ConjPhasePt z) ∈ _ at h; rwa [hG5d.1.2.1 z] at h, fun hz => hTubeConj z hz⟩
  have hTubeSw : ∀ z ∈ g1Tube Set.univ 1 1, h4reSwapPhase z ∈ g1Tube Set.univ 1 1 := fun _ hz => ⟨hz.1, Set.mem_univ _, hz.2.2.1, hz.2.2.2.2, hz.2.2.2.1⟩
  have hConjPh_add : ∀ a b : F1PhasePt, g5ConjPhasePt (a + b) = g5ConjPhasePt a + g5ConjPhasePt b := fun _ _ => by apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
  have hConjPh_sm : ∀ (c : ℂ) (a : F1PhasePt), g5ConjPhasePt (c • a) = star c • g5ConjPhasePt a := fun _ _ => by apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
  have hConjPh_norm : ∀ a : F1PhasePt, ‖g5ConjPhasePt a‖ = ‖a‖ := fun a => by
    have hv : ∀ v : F1Coord, ‖conjVec v‖ = ‖v‖ := fun v => le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => by simpa [conjVec, norm_star] using norm_le_pi_norm v i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (conjVec v))).mpr fun i => by simpa [conjVec, norm_star] using norm_le_pi_norm (conjVec v) i)
    simp only [g5ConjPhasePt, Prod.norm_def, hv]
  have hIterQConj : ∀ (b0 b1 : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1ModIterQ ![b0, b1] (fun z => star (g (h4reConjModPt z)))) (fun z => star (g1ModIterQ ![b1, b0] g (h4reConjModPt z))) (g1ConeDom Set.univ) := fun b0 b1 g hg qt hqt => by
    have hv0 : h4reConjModPt (Pi.single 0 1, 0) = (Pi.single 1 1, 0) := by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4reConjModPt]
    have hv1 : h4reConjModPt (Pi.single 1 1, 0) = (Pi.single 0 1, 0) := by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4reConjModPt]
    unfold g1ModIterQ; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : Set.EqOn ((g1ModDq 0)^[b0] (fun z => star (g (h4reConjModPt z)))) (fun z => star (((g1ModDq 1)^[b0] g) (h4reConjModPt z))) (g1ConeDom Set.univ) := by
      have h := h4re_antilin_dirD_iter h4reConjModPt haddM hsmM hnormM hOW hMemW (Pi.single 0 1, 0) b0 hg; rw [hv0] at h; exact h
    have hg0 : AnalyticOnNhd ℂ ((g1ModDq 1)^[b0] g) (g1ConeDom Set.univ) := h4re_dirD_iter_ana (Pi.single 1 1, 0) b0 hg
    have h1a := h4re_dirD_iter_congr hOW (Pi.single 1 1, 0) b1 h0 hqt
    have h1b : (g1ModDq 1)^[b1] (fun z => star (((g1ModDq 1)^[b0] g) (h4reConjModPt z))) qt = star (((g1ModDq 0)^[b1] ((g1ModDq 1)^[b0] g)) (h4reConjModPt qt)) := by
      have h := h4re_antilin_dirD_iter h4reConjModPt haddM hsmM hnormM hOW hMemW (Pi.single 1 1, 0) b1 hg0 hqt; rw [hv1] at h; exact h
    exact h1a.trans (h1b.trans (congrArg star (h4re_dirD_iter_comm hOW (Pi.single 0 1, 0) (Pi.single 1 1, 0) b1 b0 hg (hMemW qt hqt))))
  have hWeylCongr : ∀ (k : ℕ) {g1 g2 : G1ModPt → ℂ}, Set.EqOn g1 g2 (g1ConeDom Set.univ) → Set.EqOn (g1WeylZ^[k] g1) (g1WeylZ^[k] g2) (g1ConeDom Set.univ) := fun k => by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro g1 g2 he x hx; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1)) (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hx) (ih he)))
      change -(fderiv ℂ (g1WeylZ^[k] g1) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g1 x) = -(fderiv ℂ (g1WeylZ^[k] g2) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g2 x); rw [hfd, ih he hx]
  have hWeylAna : ∀ (k : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) → AnalyticOnNhd ℂ (g1WeylZ^[k] g) (g1ConeDom Set.univ) := fun k => by
    induction k with
    | zero => intro _ hg; exact hg
    | succ k ih => intro g hg; rw [Function.iterate_succ']; exact fun qt hqt => (((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : G1ModPt)).analyticAt _).comp (ih hg qt hqt).fderiv).neg.add ((analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero (by norm_num) hqt.2)).mul (ih hg qt hqt))
  have hWeylConj : ∀ (k : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) → Set.EqOn (g1WeylZ^[k] (fun z => star (g (h4reConjModPt z)))) (fun z => star ((g1WeylZ^[k] g) (h4reConjModPt z))) (g1ConeDom Set.univ) := fun k => by
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg qt hqt; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hc := hWeylCongr 1 (ih hg) hqt
      have hvt : h4reConjModPt (0, 1) = (0, 1) := by apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [h4reConjModPt]
      have hdt := h4re_antilin_fderiv h4reConjModPt haddM hsmM hnormM (hWeylAna k hg (h4reConjModPt qt) (hMemW qt hqt)).differentiableAt (0, 1); rw [hvt] at hdt
      exact hc.trans (by change -(fderiv ℂ _ qt (0, 1)) + 1 / (2 * qt.2) * star _ = star (-(fderiv ℂ _ _ (0, 1)) + 1 / (2 * (h4reConjModPt qt).2) * _); rw [hdt]; simp [h4reConjModPt])
  have hTayConj : ∀ (l h b0 b1 : ℕ) (q : G1Q), g1SymTaylorCoeff m (h4reSwapSym (f1ZConj P)) l h ![b0, b1] q = star (g1SymTaylorCoeff m P l h ![b1, b0] ![star (q 1), star (q 0)]) := fun l h b0 b1 q => by
    have hPconj_ana : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZConj P) := by rw [← hTubeConjEq]; exact h4re_G5d_conjAna hG5d m _ P hP
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube Set.univ 1 1 := ⟨by norm_num, Set.mem_univ _, by simp, by simp, by simp⟩
    have hv0 : h4reSwapPhase (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])
    have hv1 : h4reSwapPhase (0, Pi.single 1 1) = (0, Pi.single 2 1) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])
    have hv2 : h4reSwapPhase (0, Pi.single 2 1) = (0, Pi.single 1 1) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [h4reSwapPhase])
    have hPc_f := (hPconj_ana.2.2.2.1 l).1; have hP_f := (hP.2.2.2.1 l).1
    have hs1 : Set.EqOn ((f1DP 2)^[b1] (f1ZPiece (h4reSwapSym (f1ZConj P)) (m - (l : ℤ)))) (fun z => ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (h4reSwapPhase z)) (g1Tube Set.univ 1 1) := by
      have h' := h4re_swap_dirD_iter hOTube hTubeSw (0, Pi.single 2 1) b1 hPc_f; rw [hv2] at h'; exact h'
    have hs1a := h4re_dirD_iter_ana (0, Pi.single 1 1) b1 hPc_f
    have hs2 : Set.EqOn ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4reSwapSym (f1ZConj P)) (m - (l : ℤ))))) (fun z => ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (h4reSwapPhase z)) (g1Tube Set.univ 1 1) :=
      fun z hz => (h4re_dirD_iter_congr hOTube (0, Pi.single 1 1) b0 hs1 hz).trans (by have h' := h4re_swap_dirD_iter hOTube hTubeSw (0, Pi.single 1 1) b0 hs1a hz; rw [hv1] at h'; exact h')
    have hs3a : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4reSwapSym (f1ZConj P)) (m - (l : ℤ)))))) (![0, q 0, q 1], ![1, 0, 0]) =
        ((f1DY 0)^[h] (fun z => ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (h4reSwapPhase z))) (![0, q 0, q 1], ![1, 0, 0]) :=
      h4re_dirD_iter_congr hOTube (Pi.single 0 1, 0) h hs2 hpt
    have hs3b : ((f1DY 0)^[h] (fun z => ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (h4reSwapPhase z))) (![0, q 0, q 1], ![1, 0, 0]) =
        ((f1DY 0)^[h] ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))) (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) := by
      have h' := h4re_swap_dirD_iter hOTube hTubeSw (Pi.single 0 1, 0) h (h4re_dirD_iter_ana (0, Pi.single 2 1) b0 hs1a) hpt; rw [hv0] at h'; exact h'
    have hs3c : ((f1DY 0)^[h] ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))) (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) =
        ((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))) (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) :=
      h4re_dirD_iter_congr hOTube (Pi.single 0 1, 0) h (h4re_dirD_iter_comm hOTube (0, Pi.single 2 1) (0, Pi.single 1 1) b0 b1 hPc_f) (hTubeSw _ hpt)
    have hvc2 : g5ConjPhasePt (0, Pi.single 2 1) = (0, Pi.single 2 1) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
    have hvc1 : g5ConjPhasePt (0, Pi.single 1 1) = (0, Pi.single 1 1) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
    have hvc0 : g5ConjPhasePt (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
    have hc1 : Set.EqOn ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (fun z => star (((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))) (g5ConjPhasePt z))) (g1Tube Set.univ 1 1) := by
      have h' := h4re_antilin_dirD_iter g5ConjPhasePt hConjPh_add hConjPh_sm hConjPh_norm hOTube hTubeConj (0, Pi.single 2 1) b0 hP_f; rw [hvc2] at h'; exact h'
    have hc1a := h4re_dirD_iter_ana (0, Pi.single 2 1) b0 hP_f
    have hc2 : Set.EqOn ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (fun z => star (((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z))) (g1Tube Set.univ 1 1) :=
      fun z hz => (h4re_dirD_iter_congr hOTube (0, Pi.single 1 1) b1 hc1 hz).trans (by
        have h' := h4re_antilin_dirD_iter g5ConjPhasePt hConjPh_add hConjPh_sm hConjPh_norm hOTube hTubeConj (0, Pi.single 1 1) b1 hc1a hz; rw [hvc1] at h'; exact h')
    have hc3a : ((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))) (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) =
        ((f1DY 0)^[h] (fun z => star (((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))) (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) :=
      h4re_dirD_iter_congr hOTube (Pi.single 0 1, 0) h hc2 (hTubeSw _ hpt)
    have hc3b : ((f1DY 0)^[h] (fun z => star (((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))) (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) =
        star (((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))))) (![0, star (q 1), star (q 0)], ![1, 0, 0])) := by
      have hpe : g5ConjPhasePt (h4reSwapPhase (![0, q 0, q 1], ![1, 0, 0])) = (![0, star (q 1), star (q 0)], ![1, 0, 0]) := by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, h4reSwapPhase, conjVec])
      rw [← hpe]; have h' := h4re_antilin_dirD_iter g5ConjPhasePt hConjPh_add hConjPh_sm hConjPh_norm hOTube hTubeConj (Pi.single 0 1, 0) h (h4re_dirD_iter_ana (0, Pi.single 1 1) b1 hc1a) (hTubeSw _ hpt); rw [hvc0] at h'; exact h'
    unfold g1SymTaylorCoeff; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_inv₀, star_natCast]
    have hmain : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4reSwapSym (f1ZConj P)) (m - (l : ℤ)))))) (![0, q 0, q 1], ![1, 0, 0]) =
        star (((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))))) (![0, star (q 1), star (q 0)], ![1, 0, 0])) :=
      hs3a.trans (hs3b.trans (hs3c.trans (hc3a.trans hc3b)))
    rw [hmain]; ring
  intro r qt hqt; change star (g1Act m P f r (h4reConjModPt qt).1 (h4reConjModPt qt).2) = g1Act m (h4reSwapSym (f1ZConj P)) (g5ModFormConj f) r qt.1 qt.2
  unfold g1Act; simp only [star_sum]
  refine Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun h hh => ?_
  have hle : r0 + l + h ≤ r := by have := Finset.mem_range.mp hr0; have := Finset.mem_range.mp hl; have := Finset.mem_range.mp hh; omega
  set N : ℕ := r - r0 - l - h; rw [show r + 1 - r0 - l - h = N + 1 by omega, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b0 hb0 => ?_; have hb0N : b0 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
  rw [show N + 1 - 1 - b0 = N - b0 by omega, show r - r0 - l - h - (N - b0) = b0 by omega, show r - r0 - l - h - b0 = N - b0 by omega, Nat.add_comm (N - b0) b0, star_mul', show (h4reConjModPt qt).1 = ![star (qt.1 1), star (qt.1 0)] from rfl, ← hTayConj l h b0 (N - b0) qt.1]
  congr 1; set s : ℤ := m - (l : ℤ) - ((b0 + (N - b0) : ℕ) : ℤ); have hf_r0 := (hf.2.2.2.1 r0).1
  have hIn_ana : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) x) (g1ConeDom Set.univ) := fun x hx => (analyticAt_snd.zpow hx.2).mul (h4re_dirD_iter_ana (Pi.single 1 1, 0) b0 (h4re_dirD_iter_ana (Pi.single 0 1, 0) (N - b0) hf_r0) x hx)
  have hIn_eq : Set.EqOn (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, N - b0] (g1ModPiece (g5ModFormConj f) r0) x) (fun x : G1ModPt => star ((h4reConjModPt x).2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) (h4reConjModPt x))) (g1ConeDom Set.univ) := fun x hx => by
    dsimp only; rw [show g1ModPiece (g5ModFormConj f) r0 = fun z => star (g1ModPiece f r0 (h4reConjModPt z)) from rfl, hIterQConj b0 (N - b0) hf_r0 hx]; simp [h4reConjModPt, star_mul', star_zpow₀]
  exact ((hWeylCongr h hIn_eq hqt).trans (hWeylConj h hIn_ana hqt)).symm

private lemma h4re_part4_witness (hF1 : T_f_1_local_model_and_finite_descent_v1) (hG1 : T_g_1_local_model_v1) (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) :
    ∃ (J_U J_cU : F1ZSym → F1ZSym) (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
      let W := g1ConeDom Set.univ
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧ f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧ g5SatisfiesRealModSquare W W j_cU j_U Z_cU ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧ (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
       (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧ (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
       (∃ j_U_inv : G1ModForm → G1ModForm, ∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U_inv f) ∧ g1ModEqOn W (j_U_inv (j_U f)) f ∧ g1ModEqOn W (j_U (j_U_inv f)) f) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm), f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f → g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f))) (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧ (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
       (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧ (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
       (∃ j_cU_inv : G1ModForm → G1ModForm, ∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU_inv f) ∧ g1ModEqOn W (j_cU_inv (j_cU f)) f ∧ g1ModEqOn W (j_cU (j_cU_inv f)) f) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm), f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f → g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f))) (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
      (∀ q ∈ f1ConicSector, EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧ EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
      ∃ q ∈ f1ConicSector, Z_U (-1) q.1 q.2 ≠ 0 ∧ g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠ f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧ j_U g1ModGen 1 ![0, 0] 1 ≠ 0 := by
  have ⟨hOs, hCs⟩ := h4re_conicSector_oc
  have hEhalf_alg := h4re_expInvP0_algebra (1 / 2 : ℂ) (1 / 2 : ℂ) (1 / 2 : ℂ)
  have hEhalf_u := hEhalf_alg.2.2.2; have hEhalf_s := h4re_unit_adj hF1 hEhalf_u
  have hE1_u := (h4re_expInvP0_algebra 1 1 1).2.2.2; have hEneg_u := (h4re_expInvP0_algebra (-(1 / 2)) 1 1).2.2.2
  have hEhalf_mul : f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2))) (g5ExpInvP0 1) := by
    have h := hEhalf_alg.2.2.1; rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] at h; exact h
  have hEhalf_conj : f1ZConj (g5ExpInvP0 (1 / 2)) = g5ExpInvP0 (1 / 2) := funext fun d => funext fun y => funext fun p => by unfold f1ZConj g5ExpInvP0; split_ifs <;> simp [conjVec, star_div₀]
  have hE1_conj : f1ZConj (g5ExpInvP0 1) = g5ExpInvP0 1 := funext fun d => funext fun y => funext fun p => by unfold f1ZConj g5ExpInvP0; split_ifs <;> simp [conjVec]
  have hSectConj : f1ConjPhaseSet f1ConicSector = f1ConicSector := by ext q; simp [f1ConjPhaseSet, f1ConicSector, conjVec]
  -- Linear extension of Ad(exp(1/(2p0))) on f1ConicSector
  have hlin_r : ∀ (m1 m2 : ℤ) (s : ℂ) (A B1 B2 : F1ZSym), f1ZIsAnalytic m1 f1ConicSector A → f1ZIsAnalytic m2 f1ConicSector B1 → f1ZIsAnalytic m2 f1ConicSector B2 →
      f1ZEqOn f1ConicSector (f1ZProd m1 m2 A (f1ZAdd B1 B2)) (f1ZAdd (f1ZProd m1 m2 A B1) (f1ZProd m1 m2 A B2)) ∧
      f1ZEqOn f1ConicSector (f1ZProd m1 m2 A (f1ZSmul s B1)) (f1ZSmul s (f1ZProd m1 m2 A B1)) := fun m1 m2 s A B1 B2 _ hB1 hB2 => by
    have hYadd : ∀ (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f f1ConicSector → AnalyticOnNhd ℂ g f1ConicSector → Set.EqOn (f1IterY α (fun z => f z + g z)) (fun z => f1IterY α f z + f1IterY α g z) f1ConicSector := fun α {f g} hf hg q hq => by
      have h0 := h4re_dirD_iter_add hOs (Pi.single 0 1, 0) (α 0) hf hg; have hf0 := h4re_dirD_iter_ana (Pi.single 0 1, 0) (α 0) hf; have hg0 := h4re_dirD_iter_ana (Pi.single 0 1, 0) (α 0) hg
      have h1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (fun z => f z + g z))) (fun z => ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f)) z + ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g)) z) f1ConicSector :=
        fun z hz => (h4re_dirD_iter_congr hOs (Pi.single 1 1, 0) (α 1) h0 hz).trans (h4re_dirD_iter_add hOs (Pi.single 1 1, 0) (α 1) hf0 hg0 hz)
      exact (h4re_dirD_iter_congr hOs (Pi.single 2 1, 0) (α 2) h1 hq).trans (h4re_dirD_iter_add hOs (Pi.single 2 1, 0) (α 2) (h4re_dirD_iter_ana (Pi.single 1 1, 0) (α 1) hf0) (h4re_dirD_iter_ana (Pi.single 1 1, 0) (α 1) hg0) hq)
    have hYsm : ∀ (α : Fin 3 → ℕ) {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f f1ConicSector → Set.EqOn (f1IterY α (fun z => s * f z)) (fun z => s * f1IterY α f z) f1ConicSector := fun α {f} hf q hq => by
      have h0 := h4re_dirD_iter_smul hOs (Pi.single 0 1, 0) s (α 0) hf; have hf0 := h4re_dirD_iter_ana (Pi.single 0 1, 0) (α 0) hf
      have h1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (fun z => s * f z))) (fun z => s * ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f)) z) f1ConicSector :=
        fun z hz => (h4re_dirD_iter_congr hOs (Pi.single 1 1, 0) (α 1) h0 hz).trans (h4re_dirD_iter_smul hOs (Pi.single 1 1, 0) s (α 1) hf0 hz)
      exact (h4re_dirD_iter_congr hOs (Pi.single 2 1, 0) (α 2) h1 hq).trans (h4re_dirD_iter_smul hOs (Pi.single 2 1, 0) s (α 2) (h4re_dirD_iter_ana (Pi.single 1 1, 0) (α 1) hf0) hq)
    refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
    · simp only [f1ZAdd, f1ZProd, f1OfDrop]; split_ifs with hd
      · unfold f1DropProd; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_; unfold f1MultiSum; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
        change _ * f1IterY _ (fun z => f1Piece (f1ToDrop m2 B1) t z + f1Piece (f1ToDrop m2 B2) t z) q = _; rw [hYadd _ (hB1.2.2.2.1 t).1 (hB2.2.2.2.1 t).1 hq]; ring
      · simp
    · simp only [f1ZSmul, f1ZProd, f1OfDrop]; split_ifs with hd
      · unfold f1DropProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; unfold f1MultiSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
        change _ * f1IterY _ (fun z => s * f1Piece (f1ToDrop m2 B1) t z) q = _; rw [hYsm _ (hB1.2.2.2.1 t).1 hq]; ring
      · simp
  have hlin_l : ∀ (m1 m2 : ℤ) (s : ℂ) (A1 A2 B : F1ZSym), f1ZIsAnalytic m1 f1ConicSector A1 → f1ZIsAnalytic m1 f1ConicSector A2 → f1ZIsAnalytic m2 f1ConicSector B →
      f1ZEqOn f1ConicSector (f1ZProd m1 m2 (f1ZAdd A1 A2) B) (f1ZAdd (f1ZProd m1 m2 A1 B) (f1ZProd m1 m2 A2 B)) ∧
      f1ZEqOn f1ConicSector (f1ZProd m1 m2 (f1ZSmul s A1) B) (f1ZSmul s (f1ZProd m1 m2 A1 B)) := fun m1 m2 s A1 A2 B hA1 hA2 _ => by
    have hPadd : ∀ (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f f1ConicSector → AnalyticOnNhd ℂ g f1ConicSector → Set.EqOn (f1IterP α (fun z => f z + g z)) (fun z => f1IterP α f z + f1IterP α g z) f1ConicSector := fun α {f g} hf hg q hq => by
      have h0 := h4re_dirD_iter_add hOs (0, Pi.single 0 1) (α 0) hf hg; have hf0 := h4re_dirD_iter_ana (0, Pi.single 0 1) (α 0) hf; have hg0 := h4re_dirD_iter_ana (0, Pi.single 0 1) (α 0) hg
      have h1 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (fun z => f z + g z))) (fun z => ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) z + ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] g)) z) f1ConicSector :=
        fun z hz => (h4re_dirD_iter_congr hOs (0, Pi.single 1 1) (α 1) h0 hz).trans (h4re_dirD_iter_add hOs (0, Pi.single 1 1) (α 1) hf0 hg0 hz)
      exact (h4re_dirD_iter_congr hOs (0, Pi.single 2 1) (α 2) h1 hq).trans (h4re_dirD_iter_add hOs (0, Pi.single 2 1) (α 2) (h4re_dirD_iter_ana (0, Pi.single 1 1) (α 1) hf0) (h4re_dirD_iter_ana (0, Pi.single 1 1) (α 1) hg0) hq)
    have hPsm : ∀ (α : Fin 3 → ℕ) {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f f1ConicSector → Set.EqOn (f1IterP α (fun z => s * f z)) (fun z => s * f1IterP α f z) f1ConicSector := fun α {f} hf q hq => by
      have h0 := h4re_dirD_iter_smul hOs (0, Pi.single 0 1) s (α 0) hf; have hf0 := h4re_dirD_iter_ana (0, Pi.single 0 1) (α 0) hf
      have h1 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (fun z => s * f z))) (fun z => s * ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) z) f1ConicSector :=
        fun z hz => (h4re_dirD_iter_congr hOs (0, Pi.single 1 1) (α 1) h0 hz).trans (h4re_dirD_iter_smul hOs (0, Pi.single 1 1) s (α 1) hf0 hz)
      exact (h4re_dirD_iter_congr hOs (0, Pi.single 2 1) (α 2) h1 hq).trans (h4re_dirD_iter_smul hOs (0, Pi.single 2 1) s (α 2) (h4re_dirD_iter_ana (0, Pi.single 1 1) (α 1) hf0) hq)
    refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
    · simp only [f1ZAdd, f1ZProd, f1OfDrop]; split_ifs with hd
      · unfold f1DropProd; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_; unfold f1MultiSum; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
        change _ * f1IterP _ (fun z => f1Piece (f1ToDrop m1 A1) r z + f1Piece (f1ToDrop m1 A2) r z) q * _ = _; rw [hPadd _ (hA1.2.2.2.1 r).1 (hA2.2.2.2.1 r).1 hq]; ring
      · simp
    · simp only [f1ZSmul, f1ZProd, f1OfDrop]; split_ifs with hd
      · unfold f1DropProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; unfold f1MultiSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
        change _ * f1IterP _ (fun z => s * f1Piece (f1ToDrop m1 A1) r z) q * _ = _; rw [hPsm _ (hA1.2.2.2.1 r).1 hq]; ring
      · simp
  obtain ⟨kAd, hk_cong, hk_add, hk_smul, hk_ana⟩ := h4re_extend_analytic_op f1ConicSector hOs hCs (fun m P => g5Ad (g5ExpInvP0 (1 / 2)) m P)
    (fun m _ _ _ _ hPQ => h4re_prod_congr hOs (h4re_prod_congr hOs (h4re_eqOn_refl _) hPQ) (h4re_eqOn_refl _))
    (fun m m' P hle hP => h4re_eqOn_trans (h4re_prod_congr hOs (hF1.2.1 f1ConicSector 0 0 m m' _ P le_rfl hle hEhalf_u.1 hP).1 (h4re_eqOn_refl _))
      (hF1.2.1 f1ConicSector m m' 0 0 _ _ hle le_rfl (h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP)) hEhalf_s.1).1)
    (fun m s P1 P2 hP1 hP2 =>
      let hEP1 : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P1) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP1)
      let hEP2 : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P2) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP2)
      ⟨h4re_eqOn_trans (h4re_prod_congr hOs (hlin_r 0 m s _ P1 P2 hEhalf_u.1 hP1 hP2).1 (h4re_eqOn_refl _)) (hlin_l m 0 s _ _ _ hEP1 hEP2 hEhalf_s.1).1,
       h4re_eqOn_trans (h4re_prod_congr hOs (hlin_r 0 m s _ P1 P2 hEhalf_u.1 hP1 hP2).2 (h4re_eqOn_refl _)) (hlin_l m 0 s _ _ _ hEP1 hEP2 hEhalf_s.1).2⟩)
  have hk_loc : f1IsLocalOpMap f1ConicSector f1ConicSector kAd id := by
    have h1A : f1ZIsAnalytic 0 f1ConicSector f1ZOne := (h4re_an_of_eqOn (h4re_expInvP0_analytic 0) (h4re_expInvP0_algebra 0 0 0).1)
    refine ⟨hk_cong, h4re_eqOn_trans (hk_ana 0 f1ZOne h1A) (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_prod_one_right hF1 hEhalf_u.1) (h4re_eqOn_refl _)) hEhalf_u.2.2.2), hk_add, hk_smul,
      fun m P hP => ?_, fun m n P Q hP hQ => ?_, fun m P hP => ?_⟩
    · have hAdA : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 (1 / 2)) m P) := h4re_an_cast (add_zero m) (h4re_prod_an hF1 (h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP)) hEhalf_s.1)
      refine ⟨h4re_an_of_eqOn hAdA (h4re_eqOn_symm (hk_ana m P hP)), fun q hq => ?_⟩
      change kAd P m q.1 q.2 = P m q.1 q.2; rw [hk_ana m P hP m q hq]
      have he1 := hEhalf_u.2.1.2 q hq; have hes1 := hEhalf_s.2.1.2 q hq
      have h1 : g5Ad (g5ExpInvP0 (1 / 2)) m P m q.1 q.2 = f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P m q.1 q.2 * f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)) 0 q.1 q.2 := by
        have h := h4re_prod_top m 0 (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) q; rwa [add_zero] at h
      have h2 : f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P m q.1 q.2 = g5ExpInvP0 (1 / 2) 0 q.1 q.2 * P m q.1 q.2 := by
        have h := h4re_prod_top 0 m (g5ExpInvP0 (1 / 2)) P q; rwa [zero_add] at h
      rw [h1, h2, he1, hes1, one_mul, mul_one]
    · have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP)
      have hEQ : f1ZIsAnalytic n f1ConicSector (f1ZProd 0 n (g5ExpInvP0 (1 / 2)) Q) := h4re_an_cast (zero_add n) (h4re_prod_an hF1 hEhalf_u.1 hQ)
      have hAdQ : f1ZIsAnalytic n f1ConicSector (g5Ad (g5ExpInvP0 (1 / 2)) n Q) := h4re_an_cast (add_zero n) (h4re_prod_an hF1 hEQ hEhalf_s.1)
      exact h4re_eqOn_trans (hk_ana (m + n) _ (h4re_prod_an hF1 hP hQ))
        (h4re_eqOn_trans (h4re_prod_congr hOs (by simpa using h4re_eqOn_symm (h4re_prod_assoc hF1 hEhalf_u.1 hP hQ)) (h4re_eqOn_refl _))
        (h4re_eqOn_trans (by simpa using h4re_prod_assoc hF1 hEP hQ hEhalf_s.1)
        (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_eqOn_refl _) (h4re_prod_congr hOs (h4re_eqOn_symm (h4re_prod_one_left hF1 hQ)) (h4re_eqOn_refl _)))
        (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_eqOn_refl _) (h4re_prod_congr hOs (h4re_prod_congr hOs (h4re_eqOn_symm hEhalf_u.2.2.1) (h4re_eqOn_refl _)) (h4re_eqOn_refl _)))
        (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_eqOn_refl _) (h4re_prod_congr hOs (by simpa using h4re_prod_assoc hF1 hEhalf_s.1 hEhalf_u.1 hQ) (h4re_eqOn_refl _)))
        (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_eqOn_refl _) (by simpa [g5Ad] using h4re_prod_assoc hF1 hEhalf_s.1 hEQ hEhalf_s.1))
        (h4re_eqOn_trans (by simpa [g5Ad] using h4re_eqOn_symm (h4re_prod_assoc hF1 hEP hEhalf_s.1 hAdQ))
          (h4re_prod_congr hOs (h4re_eqOn_symm (hk_ana m P hP)) (h4re_eqOn_symm (hk_ana n Q hQ))))))))))
    · have hPs := h4re_adj_an hF1 hP; have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP)
      exact h4re_eqOn_trans (hk_ana m _ hPs)
        (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_prod_congr hOs (h4re_eqOn_symm (h4re_adj_invol hF1 hEhalf_u.1)) (h4re_eqOn_refl _)) (h4re_eqOn_refl _))
        (h4re_eqOn_trans (by simpa using h4re_prod_assoc hF1 (h4re_adj_an hF1 hEhalf_s.1) hPs hEhalf_s.1)
        (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_eqOn_refl _) (by simpa using h4re_eqOn_symm (h4re_adj_prod hF1 hEhalf_u.1 hP)))
        (h4re_eqOn_trans (by simpa [g5Ad] using h4re_eqOn_symm (h4re_adj_prod hF1 hEP hEhalf_s.1)) (h4re_adj_congr hOs hCs (h4re_eqOn_symm (hk_ana m P hP)))))))
  let EJ_U : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun g q => g (h4reSwapPhase q)
  let J_sw : F1ZSym → F1ZSym := fun P => kAd (h4reSwapSym P)
  let j_U : G1ModForm → G1ModForm := g3ActDeg0 (g5ExpInvP0 (1 / 2))
  let j_inv : G1ModForm → G1ModForm := g3ActDeg0 (g5ExpInvP0 (-(1 / 2)))
  have hSectSw : ∀ q ∈ f1ConicSector, h4reSwapPhase q ∈ f1ConicSector := fun _ h => h
  have hSwapLoc : f1IsLocalOpMap f1ConicSector f1ConicSector h4reSwapSym EJ_U := h4re_swapSym_localOpMap hSectSw
  have hJsw_loc : f1IsLocalOpMap f1ConicSector f1ConicSector J_sw EJ_U := h4re_localOpMap_comp hSwapLoc hk_loc hSectSw
  have hSw_exp : ∀ c : ℂ, h4reSwapSym (g5ExpInvP0 c) = g5ExpInvP0 c := fun c => funext fun d => funext fun y => funext fun p => by unfold h4reSwapSym g5ExpInvP0; split_ifs <;> rfl
  have hSw_conj : ∀ P, h4reSwapSym (f1ZConj P) = f1ZConj (h4reSwapSym P) := fun P => funext fun d => funext fun y => funext fun p => by
    unfold h4reSwapSym f1ZConj; dsimp only
    rw [show conjVec (![y 0, y 2, y 1] : F1Coord) = ![conjVec y 0, conjVec y 2, conjVec y 1] by funext i; fin_cases i <;> simp [conjVec],
        show conjVec (![p 0, p 2, p 1] : F1Coord) = ![conjVec p 0, conjVec p 2, conjVec p 1] by funext i; fin_cases i <;> simp [conjVec]]
  have hSw_inv : ∀ P, h4reSwapSym (h4reSwapSym P) = P := fun P => funext fun d => funext fun y => funext fun p => by
    unfold h4reSwapSym; rw [show (![(![y 0, y 2, y 1] : F1Coord) 0, (![y 0, y 2, y 1] : F1Coord) 2, (![y 0, y 2, y 1] : F1Coord) 1] : F1Coord) = y by funext i; fin_cases i <;> rfl,
      show (![(![p 0, p 2, p 1] : F1Coord) 0, (![p 0, p 2, p 1] : F1Coord) 2, (![p 0, p 2, p 1] : F1Coord) 1] : F1Coord) = p by funext i; fin_cases i <;> rfl]
  have hActU := hG1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
  have hTube_oc : IsOpen (g1Tube Set.univ 1 1) ∧ f1IsConic (g1Tube Set.univ 1 1) := by
    have hP0 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hZ : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < (1 : ℝ)} := isOpen_lt (((continuous_apply 0).comp continuous_fst).norm) continuous_const
    have hT1 := ((((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage hP0 (isOpen_Iio (a := (1 : ℝ)))
    have hT2 := ((((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage hP0 (isOpen_Iio (a := (1 : ℝ)))
    have hEq : g1Tube Set.univ 1 1 = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 1 / pt.2 0‖ < 1}) ∩ ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 2 / pt.2 0‖ < 1}) ∩ {pt | ‖pt.1 0‖ < 1} := by
      ext pt; exact ⟨fun h => ⟨⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩, h.2.2.1⟩, fun h => ⟨h.1.1.1, Set.mem_univ _, h.2, h.1.1.2, h.1.2.2⟩⟩
    exact ⟨by rw [hEq]; exact (hT1.inter hT2).inter hZ, fun pt hpt c hc => ⟨mul_ne_zero hc hpt.1, Set.mem_univ _, hpt.2.2.1,
      by change ‖(c * pt.2 1) / (c * pt.2 0)‖ < 1; rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.1,
      by change ‖(c * pt.2 2) / (c * pt.2 0)‖ < 1; rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.2⟩⟩
  have hSubTube : g1Tube Set.univ 1 1 ⊆ f1ConicSector := fun _ h => h.1
  have hEh_t := h4re_an_mono hTube_oc.1 hTube_oc.2 hSubTube hEhalf_u.1
  have hEhs_t := h4re_an_mono hTube_oc.1 hTube_oc.2 hSubTube hEhalf_s.1
  have hEneg_t := h4re_an_mono hTube_oc.1 hTube_oc.2 hSubTube hEneg_u.1
  have hModSq : g5SatisfiesRealModSquare (g1ConeDom Set.univ) (g1ConeDom Set.univ) j_U j_U (g5ExpInvP0 1) := by
    have hConj_comm : ∀ f : G1ModForm, g5ModFormConj (j_U (g5ModFormConj f)) = j_U f := fun f => funext fun r => funext fun q => funext fun t => by
      unfold g5ModFormConj j_U g3ActDeg0; rw [h4re_expInvP0_g1Act (1 / 2), h4re_expInvP0_g1Act (1 / 2), star_sum]
      refine Finset.sum_congr rfl fun r0 _ => ?_
      have hqeq : (![star ((![star (q 1), star (q 0)] : G1Q) 1), star ((![star (q 1), star (q 0)] : G1Q) 0)] : G1Q) = q := by funext i; fin_cases i <;> simp
      simp only [star_mul', star_inv₀, star_natCast, star_pow, star_div₀, star_one, star_ofNat, star_zpow₀, star_star, hqeq]
    intro d m hm r qt hqt; rw [hConj_comm m]
    have hstep : g1Act 0 (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2))) m r qt.1 qt.2 = j_U (j_U m) r qt.1 qt.2 :=
      hActU.2.2.2.2.2.2.2.1 0 0 d (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2)) m hEh_t hEh_t hm r qt hqt
    exact hstep.symm.trans (hActU.2.1 0 _ _ m m (h4re_eqOn_mono hSubTube hEhalf_mul) (fun _ _ _ => rfl) r qt hqt)
  have hJ_props :
      let W := g1ConeDom Set.univ
      (∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧ (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
      (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧ (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
      (∃ j_U_inv : G1ModForm → G1ModForm, ∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U_inv f) ∧ g1ModEqOn W (j_U_inv (j_U f)) f ∧ g1ModEqOn W (j_U (j_U_inv f)) f) ∧
      (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm), f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f → g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f))) (g1Act m (J_sw (f1ZConj P)) (j_U (g5ModFormConj f)))) := by
    refine ⟨fun f g hfg r qt hqt => by simp only [j_U, g3ActDeg0, h4re_expInvP0_g1Act]; exact Finset.sum_congr rfl fun r0 _ => by rw [hfg r0 qt hqt],
      fun f g r qt _ => by simp only [j_U, g3ActDeg0, g1ModAdd, h4re_expInvP0_g1Act, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r0 _ => by ring,
      fun c f r qt _ => by simp only [j_U, g3ActDeg0, g1ModSmul, h4re_expInvP0_g1Act, Finset.mul_sum]; exact Finset.sum_congr rfl fun r0 _ => by ring,
      fun d f hf => (zero_add d) ▸ hActU.1 0 d _ _ hEh_t hf,
      ⟨j_inv, fun d f hf => by
        have h1 : f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 (-(1 / 2))) (g5ExpInvP0 (1 / 2))) f1ZOne :=
          h4re_eqOn_trans (by simpa [neg_add_cancel] using (h4re_expInvP0_algebra 0 (-(1 / 2)) (1 / 2)).2.2.1) (h4re_expInvP0_algebra 0 0 0).1
        have h2 : f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (-(1 / 2)))) f1ZOne :=
          h4re_eqOn_trans (by simpa [add_neg_cancel] using (h4re_expInvP0_algebra 0 (1 / 2) (-(1 / 2))).2.2.1) (h4re_expInvP0_algebra 0 0 0).1
        exact ⟨(zero_add d) ▸ hActU.1 0 d _ _ hEneg_t hf,
          fun r qt hqt => by
            have hstep : g1Act 0 (f1ZProd 0 0 (g5ExpInvP0 (-(1 / 2))) (g5ExpInvP0 (1 / 2))) f r qt.1 qt.2 = j_inv (j_U f) r qt.1 qt.2 :=
              hActU.2.2.2.2.2.2.2.1 0 0 d _ _ f hEneg_t hEh_t hf r qt hqt
            exact hstep.symm.trans ((hActU.2.1 0 _ _ f f (h4re_eqOn_mono hSubTube h1) (fun _ _ _ => rfl) r qt hqt).trans (hActU.2.2.1 d f hf r qt hqt)),
          fun r qt hqt => by
            have hstep : g1Act 0 (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (-(1 / 2)))) f r qt.1 qt.2 = j_U (j_inv f) r qt.1 qt.2 :=
              hActU.2.2.2.2.2.2.2.1 0 0 d _ _ f hEh_t hEneg_t hf r qt hqt
            exact hstep.symm.trans ((hActU.2.1 0 _ _ f f (h4re_eqOn_mono hSubTube h2) (fun _ _ _ => rfl) r qt hqt).trans (hActU.2.2.1 d f hf r qt hqt))⟩⟩,
      fun m d P f hP hf => by
        set Q := h4reSwapSym (f1ZConj P)
        have hPc : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by rw [← hSectConj]; exact h4re_G5d_conjAna hG5d m _ P hP
        have hQ_s : f1ZIsAnalytic m f1ConicSector Q := (hSwapLoc.2.2.2.2.1 m _ hPc).1
        have hQ_t := h4re_an_mono hTube_oc.1 hTube_oc.2 hSubTube hQ_s
        have hP_t := h4re_an_mono hTube_oc.1 hTube_oc.2 hSubTube hP
        have hfc := h4re_modFormConj_analytic hf
        have hJQ_eq : f1ZEqOn (g1Tube Set.univ 1 1) (J_sw (f1ZConj P)) (g5Ad (g5ExpInvP0 (1 / 2)) m Q) := h4re_eqOn_mono hSubTube (hk_ana m Q hQ_s)
        have hEQ : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEh_t hQ_t)
        have hAdQ : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (g5Ad (g5ExpInvP0 (1 / 2)) m Q) := h4re_an_cast (add_zero m) (h4re_prod_an hF1 hEQ hEhs_t)
        have hJQ_a := h4re_an_of_eqOn hAdQ (h4re_eqOn_symm hJQ_eq)
        have hProdEq : f1ZEqOn (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) (f1ZProd m 0 (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2))) :=
          h4re_eqOn_trans (h4re_eqOn_symm (h4re_prod_one_right hF1 hEQ))
            (h4re_eqOn_trans (h4re_prod_congr hTube_oc.1 (h4re_eqOn_refl _) (h4re_eqOn_symm (h4re_eqOn_mono hSubTube hEhalf_u.2.2.1)))
            (h4re_eqOn_trans (by simpa [g5Ad] using h4re_eqOn_symm (h4re_prod_assoc hF1 hEQ hEhs_t hEh_t)) (h4re_prod_congr hTube_oc.1 (h4re_eqOn_symm hJQ_eq) (h4re_eqOn_refl _))))
        intro r qt hqt
        have hL1 : j_U (g5ModFormConj (g1Act m P f)) r qt.1 qt.2 = g1Act 0 (g5ExpInvP0 (1 / 2)) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 :=
          hActU.2.1 0 _ _ _ _ (fun _ _ _ => rfl) (h4re_modFormConj_g1Act hG5d hP_t hf) r qt hqt
        have hL2 : g1Act 0 (g5ExpInvP0 (1 / 2)) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 = g1Act m (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) (g5ModFormConj f) r qt.1 qt.2 := by
          have h := (hActU.2.2.2.2.2.2.2.1 0 m d _ Q (g5ModFormConj f) hEh_t hQ_t hfc r qt hqt).symm; rwa [zero_add] at h
        have hL3 := hActU.2.1 m _ _ (g5ModFormConj f) (g5ModFormConj f) hProdEq (fun _ _ _ => rfl) r qt hqt
        have hL4 : g1Act m (f1ZProd m 0 (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2))) (g5ModFormConj f) r qt.1 qt.2 = g1Act m (J_sw (f1ZConj P)) (j_U (g5ModFormConj f)) r qt.1 qt.2 := by
          have h := hActU.2.2.2.2.2.2.2.1 m 0 d _ _ (g5ModFormConj f) hJQ_a hEh_t hfc r qt hqt; rwa [add_zero] at h
        exact hL1.trans (hL2.trans (hL3.trans hL4))⟩
  refine ⟨J_sw, J_sw, EJ_U, EJ_U, g5ExpInvP0 1, g5ExpInvP0 1, j_U, j_U, hJsw_loc, hJsw_loc, ?_, hModSq, hModSq, hJ_props, hJ_props, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · -- g5SatisfiesRealSquare
    refine ⟨hE1_u, hE1_u, fun m P hP => ?_, ?_⟩
    · have hPc : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by rw [← hSectConj]; exact h4re_G5d_conjAna hG5d m _ P hP
      have hPsw_c : f1ZIsAnalytic m f1ConicSector (h4reSwapSym (f1ZConj P)) := (hSwapLoc.2.2.2.2.1 m _ hPc).1
      have hEPc : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (h4reSwapSym (f1ZConj P))) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hPsw_c)
      have hPcc : f1ZConj (h4reSwapSym (f1ZConj P)) = h4reSwapSym P := by rw [hSw_conj, hG5d.1.1]
      have hConj_JP : f1ZEqOn f1ConicSector (f1ZConj (J_sw (f1ZConj P))) (g5Ad (g5ExpInvP0 (1 / 2)) m (h4reSwapSym P)) := by
        have h1 : f1ZEqOn f1ConicSector (f1ZConj (J_sw (f1ZConj P))) (f1ZConj (g5Ad (g5ExpInvP0 (1 / 2)) m (h4reSwapSym (f1ZConj P)))) := fun d q hq => by
          have hq' : g5ConjPhasePt q ∈ f1ConicSector := by change q ∈ f1ConjPhaseSet f1ConicSector; rwa [hSectConj]
          exact congrArg star (hk_ana m _ hPsw_c d (conjVec q.1, conjVec q.2) hq')
        have h2 : f1ZEqOn f1ConicSector (f1ZConj (g5Ad (g5ExpInvP0 (1 / 2)) m (h4reSwapSym (f1ZConj P)))) (f1ZProd m 0 (f1ZConj (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (h4reSwapSym (f1ZConj P)))) (f1ZConj (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))))) := fun d q hq => h4re_G5d_conjProd hG5d m 0 _ _ _ hEPc hEhalf_s.1 d q (by rwa [hSectConj])
        have hL : f1ZEqOn f1ConicSector (f1ZConj (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (h4reSwapSym (f1ZConj P)))) (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (h4reSwapSym P)) := fun e z hz => by
          have h := h4re_G5d_conjProd hG5d 0 m _ _ _ hEhalf_u.1 hPsw_c e z (by rwa [hSectConj]); rwa [hEhalf_conj, hPcc] at h
        have hR : f1ZEqOn f1ConicSector (f1ZConj (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) := fun e z hz => by
          have h := (h4re_G5d_conjAdj hG5d) 0 _ _ hEhalf_u.1 e z (by rwa [hSectConj]); rwa [hEhalf_conj] at h
        exact h4re_eqOn_trans h1 (h4re_eqOn_trans h2 (h4re_prod_congr hOs hL hR))
      have hSw_CJP : f1ZEqOn f1ConicSector (h4reSwapSym (f1ZConj (J_sw (f1ZConj P)))) (g5Ad (g5ExpInvP0 (1 / 2)) m P) := by
        have hPsw := (hSwapLoc.2.2.2.2.1 m _ hP).1; have hEPsw : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (h4reSwapSym P)) := h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hPsw)
        have hL : f1ZEqOn f1ConicSector (h4reSwapSym (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (h4reSwapSym P))) (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := fun e z hz => by
          have h := hSwapLoc.2.2.2.2.2.1 0 m _ _ hEhalf_u.1 hPsw e z hz; rwa [hSw_exp, hSw_inv] at h
        have hR : f1ZEqOn f1ConicSector (h4reSwapSym (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) := fun e z hz => by
          have h := hSwapLoc.2.2.2.2.2.2 0 _ hEhalf_u.1 e z hz; rwa [hSw_exp] at h
        exact h4re_eqOn_trans (hSwapLoc.1 _ _ hConj_JP) (h4re_eqOn_trans (hSwapLoc.2.2.2.2.2.1 m 0 _ _ hEPsw hEhalf_s.1) (h4re_prod_congr hOs hL hR))
      have hAd1 : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 (1 / 2)) m P) := h4re_an_cast (add_zero m) (h4re_prod_an hF1 (h4re_an_cast (zero_add m) (h4re_prod_an hF1 hEhalf_u.1 hP)) hEhalf_s.1)
      exact h4re_eqOn_trans (hk_cong _ _ hSw_CJP) (h4re_eqOn_trans (hk_ana m _ hAd1) (h4re_eqOn_trans (h4re_g5Ad_comp hF1 hEhalf_u.1 hEhalf_u.1 hP)
        (h4re_prod_congr hOs (h4re_prod_congr hOs hEhalf_mul (h4re_eqOn_refl _)) (h4re_adj_congr hOs hCs hEhalf_mul))))
    · change f1ZEqOn f1ConicSector (kAd (h4reSwapSym (f1ZConj (g5ExpInvP0 1)))) (g5ExpInvP0 1); rw [hE1_conj, hSw_exp]
      exact h4re_eqOn_trans (hk_ana 0 _ hE1_u.1) (h4re_eqOn_trans (h4re_prod_congr hOs (h4re_expInvP0_algebra (1 / 2) (1 / 2) 1).2.2.1 (h4re_expInvP0_algebra (1 / 2) (1 / 2) (1 / 2)).2.1)
        (by simpa [show (1 / 2 : ℂ) + 1 + -(1 / 2) = 1 by ring] using (h4re_expInvP0_algebra (1 / 2) (1 / 2 + 1) (-(1 / 2))).2.2.1))
  · -- Concrete nontrivial witness at (0, ![1, 0, 0])
    obtain ⟨hq0, hAd_neg2⟩ := h4re_expInvP0_ad_y0_neg2 1
    refine ⟨(0, ![1, 0, 0]), hq0, by simp [g5ExpInvP0], by rw [hAd_neg2]; norm_num, ?_, ?_⟩
    · have h1A : f1ZIsAnalytic 0 f1ConicSector f1ZOne := h4re_an_of_eqOn (h4re_expInvP0_analytic 0) (h4re_expInvP0_algebra 0 0 0).1
      have hI_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZConj (f1ZSmul Complex.I f1ZOne)) := by
        rw [← hSectConj]; refine h4re_G5d_conjAna hG5d 0 _ _ ⟨fun d hd q hq => by simp [f1ZSmul, h1A.1 d hd q hq], hOs, hCs,
          fun r => ⟨fun q hq => analyticAt_const.mul ((h1A.2.2.2.1 r).1 q hq), fun q hq s hs => by change Complex.I * f1Piece (f1ToDrop 0 f1ZOne) r _ = s ^ ((0 : ℤ) - (r : ℤ)) * (Complex.I * f1Piece (f1ToDrop 0 f1ZOne) r q); rw [(h1A.2.2.2.1 r).2 q hq s hs]; ring⟩,
          fun K hK hKU => let ⟨M, A, hM, hA, hG⟩ := h1A.2.2.2.2 K hK hKU; ⟨‖Complex.I‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r q hq => by change ‖Complex.I * f1ZOne _ _ _‖ ≤ _; rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg _)).trans_eq (by ring)⟩⟩
      have hSwI : h4reSwapSym (f1ZConj (f1ZSmul Complex.I f1ZOne)) = f1ZConj (f1ZSmul Complex.I f1ZOne) := funext fun d => funext fun y => funext fun p => by unfold h4reSwapSym f1ZConj f1ZSmul f1ZOne f1OfDrop f1DropOne; split_ifs <;> simp
      have hJ_val : J_sw (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] = -Complex.I := by
        change kAd (h4reSwapSym (f1ZConj (f1ZSmul Complex.I f1ZOne))) 0 0 ![1, 0, 0] = -Complex.I
        rw [hSwI, hk_ana 0 _ hI_ana 0 (0, ![1, 0, 0]) hq0]
        have he1 := hEhalf_u.2.1.2 (0, ![1, 0, 0]) hq0; have hes1 := hEhalf_s.2.1.2 (0, ![1, 0, 0]) hq0
        have h1 : f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (f1ZConj (f1ZSmul Complex.I f1ZOne))) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 =
            f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 * f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 := h4re_prod_top 0 0 _ _ (0, ![1, 0, 0])
        have h2 : f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 =
            g5ExpInvP0 (1 / 2) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 * f1ZConj (f1ZSmul Complex.I f1ZOne) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 := h4re_prod_top 0 0 _ _ (0, ![1, 0, 0])
        change f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (f1ZConj (f1ZSmul Complex.I f1ZOne))) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) 0 (0, ![1, 0, 0]).1 (0, ![1, 0, 0]).2 = -Complex.I
        rw [h1, h2, he1, hes1, one_mul, mul_one]; simp [f1ZConj, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
      have hAdj_val : f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 0 ![1, 0, 0] = Complex.I := by simp [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1DropOne]
      rw [hJ_val, hAdj_val]; intro hEq; have hIm := congrArg Complex.im hEq; norm_num at hIm
    · change g1Act 0 (g5ExpInvP0 (1 / 2)) g1ModGen 1 ![0, 0] 1 ≠ 0
      rw [h4re_expInvP0_g1Act (1 / 2), Finset.sum_range_succ, Finset.sum_range_one]; simp [g1ModGen]

end Witness

/-! ### 6. Main Theorem Assembly (`S_h_4c2d_rooted_real_structure_equivalence_v1_v1`) -/

theorem S_h_4c2d_rooted_real_structure_equivalence_v1_v1 (hTrans : T_h_4c2d_real_structure_transport_v1) (hFaith : T_h_4c2c_rooted_faithfulness_v1) (hAssem : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hG5d : T_g_5d_coupled_lorentz_op_lift_v1) (hG1 : T_g_1_local_model_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) (hC2a : T_h_4c2a_local_quant_and_unitary_v1) (hB2d : T_h_4b2d_flat_and_witnesses_v1) :
    T_h_4c2d_rooted_real_structure_equivalence_v1 := by
  have hS := hG5d.2.1.2.2.2.1
  refine ⟨fun _ hO => ⟨fun _ hR => h4re_part1_refl hTrans hF1 hC2a hG5d hO hR, fun _ _ hR1 hR2 hIso => ⟨h4re_part1_symm hTrans hF1 hC2a hG5d hO hR1 hR2 hIso, fun hIso' => h4re_P_unique hC2a hG5d hO hR1 hIso hIso'⟩,
      fun _ _ _ hR1 hR2 hR3 h12 h23 => h4re_part1_trans hTrans hF1 hC2a hG5d hO hR1 hR2 hR3 h12 h23, fun _ hR hInvSrc hP hJ'sh hJ' => h4re_part1_gauge_change hTrans hF1 hC2a hG5d hO hR hInvSrc hP hJ'sh hJ'⟩,
    fun _ _ _ _ _ _ i j cj U1 U1c U2 U2c W1 W1c W2 W2c U_c V => h4re_part2_transport hTrans hG5d i j cj U1 U1c U2 U2c W1 W1c W2 W2c U_c V,
    ⟨fun Cbar C1 C2 => h4re_part3_real_faithfulness hTrans hFaith hF1 hC2a hG5d Cbar C1 C2, fun hO1 hO2 hJ1 hJ2 => ⟨fun Cs Ct1 Ct2 hSky hStd hCeq hc1 hc2 =>
      ⟨fun hRC1 hEq => by
        have ⟨hGe12, hsp12⟩ := hEq.choose_spec.1; dsimp only at hsp12
        have hC1 := h4re_calObj hO1; have hC2 := h4re_calObj hO2; have hC1b := ((h4re_G5d_conjObj hG5d) _ _ _ hO1).1; have hC2b := ((h4re_G5d_conjObj hG5d) _ _ _ hO2).1
        have g1 := h4re_good_of_arrow hc1.1; have g2 := h4re_good_of_arrow hc2.1; have gJ2 := h4re_good_of_comp hJ2.1; obtain ⟨_, Wrc, hWrc, hWinrc, _, _⟩ := hRC1.2
        have hL := h4re_germEq_comp_left hC1 hC2 hC2b g1 g2 gJ2 hWrc (fun p hp => (hWinrc p hp).1) hGe12; have hR := h4re_germEq_comp_right hC1 hC1b hC2b hJ1.1 (h4re_good_conj g1) (h4re_good_conj g2) (h4re_germEq_conj hGe12)
        exact ⟨hsp12 ▸ hRC1.1, h4re_germEq_trans hC1 hC2b (h4re_compAff_props hC1 hC2 hC2b g1 gJ2).1 (h4re_germEq_symm hC1 hL) (h4re_germEq_trans hC1 hC2b (h4re_compAff_props hC1 hC1b hC2b (h4re_good_of_comp hJ1.1) (h4re_good_conj g1)).1 hRC1.2 hR)⟩,
       fun _ _ => hFaith.1 Cs Ct1 Ct2 hO1 hO2 hSky hStd hCeq hc1 hc2⟩,
      fun Cbar1 CtA CtB hO1bar hSky hStd hCeq hc hAa hAs hBa hBs hcA hcB => by
        rw [hFaith.1 Cbar1 CtA CtB hO1bar hO2 hSky hStd hCeq hcA hcB]; simp only [CalibratedAffinePhysicalArrowGermEq, hAa, hAs, hBa, hBs, IsRealCompatibleOpComparisonV1]
        have hC1 := h4re_calObj hO1; have hC2 := h4re_calObj hO2; have hC1b := ((h4re_G5d_conjObj hG5d) _ _ _ hO1).1; have hC2b := ((h4re_G5d_conjObj hG5d) _ _ _ hO2).1
        have h1bb := ((h4re_G5d_conjObj hG5d) _ _ _ hO1).2.1; have h2bb := ((h4re_G5d_conjObj hG5d) _ _ _ hO2).2.1
        have gC := h4re_good_of_arrow hc; have gCb := h4re_good_conj gC; have gJ1 := h4re_good_of_comp hJ1.1; have gJ2 := h4re_good_of_comp hJ2.1; have gJ1r := h4re_good_of_comp hJ1.2.1; have gJ2r := h4re_good_of_comp hJ2.2.1
        refine ⟨fun ⟨hAB, hsp⟩ => ⟨(hS.1 _).2.1.mpr hsp.symm, ?_⟩, fun ⟨hsp, hBA⟩ => ⟨?_, ((hS.1 _).2.1.mp hsp).symm⟩⟩
        · have ⟨_, W, hW, hWin, _, _⟩ := hAB
          have h1 := h4re_germEq_conj_comp hC1b hC1 hC2 (by rw [h1bb, star_star]; exact hC1) hC1b hC2b gJ1r gC hW (fun p hp => (hWin p hp).1)
          have h2 := h4re_germEq_conj_comp hC1b hC2b hC2 (by rw [h1bb, star_star]; exact hC1) (by rw [h2bb, star_star]; exact hC2) hC2b gCb gJ2r hW (fun p hp => (hWin p hp).2)
          have h3 : CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple (conjCalibratedAffineTuple _)) _ _ _ := h4re_germEq_conj hAB
          rw [h1bb, h4re_conj_hom_invol] at h1; rw [h1bb, h2bb, h4re_conj_hom_invol, h4re_conj_hom_invol] at h2; rw [h1bb] at h3
          exact h4re_germEq_trans hC1 hC2b (by have hg := h4re_good_conj (h4re_compAff_props hC1b hC2b hC2 gCb gJ2r).1; rwa [h1bb] at hg) (h4re_germEq_symm hC1 h2)
            (h4re_germEq_trans hC1 hC2b (by have hg := h4re_good_conj (h4re_compAff_props hC1b hC1 hC2 gJ1r gC).1; rwa [h1bb] at hg) (h4re_germEq_symm hC1 h3) h1)
        · have ⟨_, W, hW, hWin, _, _⟩ := hBA
          have h1 := h4re_germEq_conj_comp hC1 hC2 hC2b hC1b hC2b (by rw [h2bb, star_star]; exact hC2) gC gJ2 hW (fun p hp => (hWin p hp).1)
          have h2 := h4re_germEq_conj_comp hC1 hC1b hC2b hC1b (by rw [h1bb, star_star]; exact hC1) (by rw [h2bb, star_star]; exact hC2) gJ1 gCb hW (fun p hp => (hWin p hp).2)
          have h3 := h4re_germEq_conj hBA; rw [h2bb] at h1 h3; rw [h1bb, h2bb, h4re_conj_hom_invol] at h2
          exact h4re_germEq_trans hC1b hC2 (by have hg := h4re_good_conj (h4re_compAff_props hC1 hC1b hC2b gJ1 gCb).1; rwa [h2bb] at hg) (h4re_germEq_symm hC1b h2)
            (h4re_germEq_trans hC1b hC2 (by have hg := h4re_good_conj (h4re_compAff_props hC1 hC2 hC2b gC gJ2).1; rwa [h2bb] at hg) (h4re_germEq_symm hC1b h3) h1)⟩,
     ⟨⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, fun A => (hS.1 A).2.1⟩, h4re_part3_comp_real hG5d, fun Lam ι _ O rho E phi psi hO hArr =>
        let ⟨n, R, ref, hR, hRef, hId1, hIdC, hNe, hSlit⟩ := hAssem.2 Lam ι O rho E phi psi hO hArr
        ⟨n, R, ref, hR, hRef, hId1, hIdC, hNe, fun J_R hJR => ⟨h4re_id_real_compat hG5d hR hJR hS.2.1, h4re_id_real_compat hG5d hR hJR hS.2.2.1⟩, hSlit⟩⟩⟩,
    ⟨h4re_part4_witness hF1 hG1 hG5d,
     ⟨hG5d.2.2.1.1, hG5d.2.2.1.2.2.1, hG5d.2.2.1.2.2.2.2.2.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hS.2.2.2.2.2.2.2.2.2.2.2.1 _ hS.2.2.1).2.1⟩,
     (let ⟨O_flat, _, rho2, E2, phi2, psi2, _, J_aff, _, _, _, _, hFlat, _, _, _, _, _, _, _, _, _, hId1, hIdC, hNe, _, _, hReal⟩ := hB2d
      ⟨O_flat, rho2, E2, phi2, psi2, J_aff, hFlat, hReal.1, hId1, hIdC, h4re_id_real_compat hG5d hFlat hReal.1 hS.2.1, h4re_id_real_compat hG5d hFlat hReal.1 hS.2.2.1, hNe⟩)⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
