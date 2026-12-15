module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_op_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solution: Appendix H.4 Block C2c Unconditional Rooted Faithfulness, Exact Counit Uniqueness,
Equivalence Relation, and `OpNormalizedCompIsoV2` Invariance
(`S_h_4c2c_rooted_faithfulness_v1_v1`)

Proves `T_h_4c2c_rooted_faithfulness_v1` with ZERO `h4HasOrder0SymbolLaw` and ZERO raw `opModGen0`
framing assumptions:
- Clauses (2) and (3) follow immediately from `T_h_4c2c_rooted_op_intertwiner_v1`.
- Clause (1) combines the operator intertwiner `P` from `T_h_4c2c_rooted_op_intertwiner_v1`,
  local straightening + `End(ℳ_0) = ℂ` from `T_h_4c2b1_faithfulness_and_biholo_v1`, and a
  3-chart rooted slit-read comparison via `H1SymbolFiberRel.balance`, `Cs.angular`, `Ct1.angular`,
  and `h4RootSliceStandardAtV1 Ct1` to prove the local scalar `c_sc = 1`.
- Clause (4) proves invariance of `h4GluedSliceWindowSlitMarkComparisonV1` under
  `OpPhysicalHomEquivV2` via a 2-chart overlap comparison + `H1SymbolFiberRel.balance`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Lightweight `f1Z`, `opMod`, Contact, Sky, Atlas, and Root-Germ Helpers -/

private lemma h4rf_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4rf_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma h4rf_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4rf_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private lemma h4rf_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  simp [f1ToDrop, f1OfDrop, hle]

private lemma h4rf_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hsub)⟩

private lemma h4rf_f1ZOne_analytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun k hk _ _ => by
      have hn : ¬ k ≤ 0 := not_le.mpr hk
      simp [f1ZOne, f1OfDrop, hn],
    hUo, hUc, fun r => ⟨by
      by_cases hr : r = 0
      · subst hr; exact analyticOnNhd_const
      · have hz : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => 0 := by
          funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
        rw [hz]; exact analyticOnNhd_const,
      fun q _ c _ => by
        by_cases hr : r = 0
        · subst hr; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        · simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩,
    fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => by
      by_cases hr : r = 0
      · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩⟩

private lemma h4rf_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hsub : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), fun q hq => hP.2 q (hsub hq)⟩

private lemma h4rf_f1FirstUnitClass_localOp {D_src D_tgt : Set F1PhasePt}
    {psi : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hpsi : f1IsLocalOpMap D_src D_tgt psi (fun f q => f (Φ q)))
    (hmaps : Set.MapsTo Φ D_tgt D_src) {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 D_src P) (hU1 : f1FirstUnitClass D_src P) :
    f1FirstUnitClass D_tgt (psi P) := by
  have hpsiP := hpsi.2.2.2.2.1 0 P hP
  refine ⟨hpsiP.1.1, fun q hq => ?_⟩
  change f1Principal 0 (psi P) q = 1
  rw [hpsiP.2 q hq]
  exact hU1.2 (Φ q) (hmaps hq)

private lemma h4rf_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ m + n := not_le.mpr hd
      simp [f1ZProd, f1OfDrop, hnot], ?_⟩
  rw [f1ZProd, h4rf_f1ToDrop_ofDrop]
  exact (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2

private lemma h4rf_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  have h1 := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  simp only [f1ZProd, h4rf_f1ToDrop_ofDrop, f1OfDrop]
  have hadd : m + n + l = m + (n + l) := add_assoc m n l
  rw [hadd]
  split_ifs with hd
  · exact h1 (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4rf_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).2.1
  simp only [f1ZProd, f1ZOne, h4rf_f1ToDrop_ofDrop, f1OfDrop, add_zero]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4rf_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ m := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], ?_⟩
  rw [f1ZAdjoint, h4rf_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4rf_f1DY_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (h : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, h⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4rf_f1DP_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (h : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, h⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4rf_f1DY_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4rf_f1DY_iter_congr hUo i k (h4rf_f1DY_congr hUo hfg i) q hq

private lemma h4rf_f1DP_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4rf_f1DP_iter_congr hUo i k (h4rf_f1DP_congr hUo hfg i) q hq

private lemma h4rf_f1ZProd_congr {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hp := h4rf_f1DP_iter_congr hUo 2 ((m + n - d).toNat - r - s - a0 - a1)
      (h4rf_f1DP_iter_congr hUo 1 a1
        (h4rf_f1DP_iter_congr hUo 0 a0 (fun x hx => hP (m - r) x hx))) q hq
    have hq' := h4rf_f1DY_iter_congr hUo 2 ((m + n - d).toNat - r - s - a0 - a1)
      (h4rf_f1DY_iter_congr hUo 1 a1
        (h4rf_f1DY_iter_congr hUo 0 a0 (fun x hx => hQ (n - s) x hx))) q hq
    exact congrArg₂ (· * ·) (congrArg _ hp) hq'
  · rfl

private lemma h4rf_opModEqOn_refl (W : Set ((ℂ × ℂ) × ℂ)) (v : OpModSec) : opModEqOn W v v :=
  fun _ _ _ => rfl

private lemma h4rf_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn W v u := fun d pt hpt => (h d pt hpt).symm

private lemma h4rf_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d pt hpt => (h1 d pt hpt).trans (h2 d pt hpt)

private lemma h4rf_opModEqOn_mono {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hsub : W1 ⊆ W2) (h : opModEqOn W2 u v) : opModEqOn W1 u v :=
  fun d pt hpt => h d pt (hsub hpt)

private lemma h4rf_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private def h4rf_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h4rf_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4rf_h3ToOpPt ⁻¹' W := by
  ext qt; rfl

private lemma h4rf_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4rf_isOpen_h1SymbolCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := h4rf_isOpen_opCone hVo

private lemma h4rf_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma h4rf_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private lemma h4rf_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private lemma h4rf_opModIsAnalytic_zero {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic d W (fun _ _ _ => 0) :=
  ⟨fun _ _ _ _ => rfl,
   by rw [h4rf_opModToH3Set_eq]; exact hWo.preimage h4rf_h3ToOpPt.continuous,
   fun qt hqt c hc => (hWc _ hqt).2 c hc,
   fun qt hqt => (hWc _ hqt).1,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
   fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩

private lemma h4rf_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4rf_opModToH3Set_eq]; exact hWo.preimage h4rf_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c _ => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private lemma h4rf_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) : opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4rf_opModToH3Set_eq]; exact h1o.preimage h4rf_h3ToOpPt.continuous,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private lemma h4rf_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

private lemma h4rf_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4rf_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4rf_opModIsAnalytic_drop {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hm : opModIsAnalytic 0 W m) (h0 : ∀ pt ∈ W, m 0 pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W m := by
  refine ⟨fun d hd pt hpt => ?_, hm.2.1, hm.2.2.1, hm.2.2.2.1, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0; exact h0 pt hpt
    · exact hm.1 d (by omega) pt hpt
  · intro r
    have heq : h3ModPiece (opModToH3Form (-1) m) r = h3ModPiece (opModToH3Form 0 m) (r + 1) := by
      funext qt; simp only [h3ModPiece, opModToH3Form]; congr 1; omega
    have hdeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [heq, hdeg]
    exact hm.2.2.2.2.1 (r + 1)
  · intro K hKc hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hm.2.2.2.2.2 K hKc hKsub
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r qt hqt => ?_⟩
    have heq : opModToH3Form (-1) m r qt.1 qt.2 = opModToH3Form 0 m (r + 1) qt.1 qt.2 := by
      simp only [opModToH3Form]; congr 1; omega
    rw [heq]
    have h1 := hG (r + 1) qt hqt
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have : r + 1 ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    calc ‖opModToH3Form 0 m (r + 1) qt.1 qt.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by gcongr
      _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [pow_succ, pow_succ, mul_pow]; ring

private lemma h4rf_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4rf_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4rf_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4rf_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4rf_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4rf_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4rf_isOpen_f1ConicSector : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private lemma h4rf_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4rf_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4rf_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩; exact absurd heq hne; exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩ <;> simp [p1p1Coord, p1FactorCoord, *]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩ <;> simp [p1p1Coord, p1FactorCoord, *]

private lemma h4rf_p1p1Same_symm {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) : P1P1Same a2 b2 q2 a1 b1 q1 := by
  constructor
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hz, hq⟩
    · exact Or.inl ⟨heq.symm, hq.symm⟩
    · exact Or.inr ⟨hne.symm, by rw [hq]; exact inv_ne_zero hz, by rw [hq, inv_inv]⟩
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hz, hq⟩
    · exact Or.inl ⟨heq.symm, hq.symm⟩
    · exact Or.inr ⟨hne.symm, by rw [hq]; exact inv_ne_zero hz, by rw [hq, inv_inv]⟩

private lemma h4rf_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {q1 q2 q3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 q1 a2 b2 q2) (h2 : P1P1Same a2 b2 q2 a3 b3 q3) :
    P1P1Same a1 b1 q1 a3 b3 q3 := by
  constructor
  · rcases h1.1 with ⟨e1, hq1⟩ | ⟨n1, z1, hq1⟩ <;> rcases h2.1 with ⟨e2, hq2⟩ | ⟨n2, z2, hq2⟩
    · exact Or.inl ⟨e1.trans e2, hq1.trans hq2⟩
    · exact Or.inr ⟨by rwa [e1], by rwa [hq1], by rw [hq2, hq1]⟩
    · exact Or.inr ⟨by rwa [← e2], z1, hq2.symm.trans hq1⟩
    · exact Or.inl ⟨by cases a1 <;> cases a2 <;> cases a3 <;> simp_all, by rw [hq2, hq1, inv_inv]⟩
  · rcases h1.2 with ⟨e1, hq1⟩ | ⟨n1, z1, hq1⟩ <;> rcases h2.2 with ⟨e2, hq2⟩ | ⟨n2, z2, hq2⟩
    · exact Or.inl ⟨e1.trans e2, hq1.trans hq2⟩
    · exact Or.inr ⟨by rwa [e1], by rwa [hq1], by rw [hq2, hq1]⟩
    · exact Or.inr ⟨by rwa [← e2], z1, hq2.symm.trans hq1⟩
    · exact Or.inl ⟨by cases b1 <;> cases b2 <;> cases b3 <;> simp_all, by rw [hq2, hq1, inv_inv]⟩

private lemma h4rf_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private lemma h4rf_p1p1Coord_cont {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) q := by
  refine ContinuousAt.prodMk ?_ ?_
  · show ContinuousAt (fun x : ℂ × ℂ => p1FactorCoord σ.1 τ.1 x.1) q
    by_cases heq : σ.1 = τ.1
    · simpa [p1FactorCoord, heq] using continuousAt_fst
    · simp only [p1FactorCoord, heq, ↓reduceIte]
      exact (continuousAt_inv₀ (h1 heq)).comp (f := Prod.fst) continuousAt_fst
  · show ContinuousAt (fun x : ℂ × ℂ => p1FactorCoord σ.2 τ.2 x.2) q
    by_cases heq : σ.2 = τ.2
    · simpa [p1FactorCoord, heq] using continuousAt_snd
    · simp only [p1FactorCoord, heq, ↓reduceIte]
      exact (continuousAt_inv₀ (h2 heq)).comp (f := Prod.snd) continuousAt_snd

private lemma h4rf_p1p1_preimage_open {α β : P1P1Chart} {V W : Set H3ModQ}
    (hVo : IsOpen V) (hWo : IsOpen W) :
    IsOpen {u ∈ V | (α.1 ≠ β.1 → u 0 ≠ 0) ∧ (α.2 ≠ β.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord α β (u 0, u 1)).1, (p1p1Coord α β (u 0, u 1)).2] : H3ModQ) ∈ W} := by
  rw [isOpen_iff_mem_nhds]; intro u hu
  have hu2 : Continuous (fun w : H3ModQ => (w 0, w 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have h2u : Continuous (fun w : ℂ × ℂ => (![w.1, w.2] : H3ModQ)) :=
    continuous_pi fun a => by fin_cases a; exact continuous_fst; exact continuous_snd
  have hc : ContinuousAt (fun w : H3ModQ =>
      (![(p1p1Coord α β (w 0, w 1)).1, (p1p1Coord α β (w 0, w 1)).2] : H3ModQ)) u :=
    h2u.continuousAt.comp ((h4rf_p1p1Coord_cont hu.2.1 hu.2.2.1).comp hu2.continuousAt)
  have e2 : ∀ᶠ w in 𝓝 u, α.1 ≠ β.1 → w 0 ≠ 0 := by
    by_cases hne : α.1 = β.1
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · exact ((continuous_apply 0).continuousAt.eventually_ne (hu.2.1 hne)).mono fun _ h _ => h
  have e3 : ∀ᶠ w in 𝓝 u, α.2 ≠ β.2 → w 1 ≠ 0 := by
    by_cases hne : α.2 = β.2
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · exact ((continuous_apply 1).continuousAt.eventually_ne (hu.2.2.1 hne)).mono fun _ h _ => h
  filter_upwards [hVo.mem_nhds hu.1, e2, e3, hc.eventually (hWo.mem_nhds hu.2.2.2)] with w h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma h4rf_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4rf_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4rf_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4rf_atlasInChart_same {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) := ⟨h, rfl⟩

private lemma h4rf_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4rf_atlasSame_trans hAt (h4rf_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4rf_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4rf_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4rf_atlasInChart_of_same hAt2 (h4rf_atlasSame_symm hAt2 hsame2) hj

private lemma h4rf_holoLineBundle_ne_zero {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 : c j i (phi i j y) * c i j y = c i i y :=
    hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma h4rf_symp_cont {Lam : ℂ} {κ : Type} {O2 : IndependentOperatorTuple κ}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (j1 j2 : κ) :
    ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := by
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCo2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hp_c := h4rf_continuousOn_f1PhaseToContact.mono ((hO2.1.2.1 j1 j2).2.2.trans (hO2.2.2.2.2.1 j1).1)
  have hphi_c := (hAt2.2.2.2.1 j1 j2).continuousOn.comp hp_c (hO2.2.2.2.2.2.1 j1 j2).1
  have hc_c := (((hCo2.1.1 j1 j2).continuousOn.comp hp_c (hO2.2.2.2.2.2.1 j1 j2).1).inv₀ fun q hq =>
    h4rf_holoLineBundle_ne_zero hAt2 hCo2.1 ((hO2.2.2.2.2.2.1 j1 j2).1 hq)).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn
  exact h4rf_continuous_f1ContactToPhase.continuousOn.comp (hphi_c.prodMk hc_c) (fun _ _ => Set.mem_univ _)

private lemma h4rf_Q_chartHol_at {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQhol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x ab1 ab2 z))
    {ab1 ab2 : Bool} {i : ι} {z0 : ℂ × ℂ}
    (hIn : AtlasInChart O.OY (O.Q x ab1 ab2 z0) i) :
    (∀ᶠ z in 𝓝 z0, AtlasInChart O.OY (O.Q x ab1 ab2 z) i) ∧
    ContinuousAt (fun z : ℂ × ℂ => atlasCoord O.phiY (O.Q x ab1 ab2 z) i) z0 := by
  obtain ⟨k, hk_ev, hk_diff⟩ := hQhol ab1 ab2 z0 trivial
  have hk0 : AtlasInChart O.OY (O.Q x ab1 ab2 z0) k := hk_ev.self_of_nhds
  have hki : atlasCoord O.phiY (O.Q x ab1 ab2 z0) k ∈ O.OY k i :=
    (h4rf_atlasInChart_of_same hAt
      (show AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z0) (k, atlasCoord O.phiY (O.Q x ab1 ab2 z0) k) from
        ⟨hk0, rfl⟩) hIn).1
  have hev_ki : ∀ᶠ z in 𝓝 z0, atlasCoord O.phiY (O.Q x ab1 ab2 z) k ∈ O.OY k i :=
    hk_diff.continuousAt.eventually ((hAt.2.1 k i).1.mem_nhds hki)
  have hev_in : ∀ᶠ z in 𝓝 z0, AtlasInChart O.OY (O.Q x ab1 ab2 z) i := by
    filter_upwards [hk_ev, hev_ki] with z h1 h2
    exact (hAt.2.2.2.2.2.2.1 _ k i _ h1 h2).1
  have hev_eq : (fun z => atlasCoord O.phiY (O.Q x ab1 ab2 z) i) =ᶠ[𝓝 z0]
      (fun z => O.phiY k i (atlasCoord O.phiY (O.Q x ab1 ab2 z) k)) := by
    filter_upwards [hk_ev, hev_ki] with z h1 h2
    exact (hAt.2.2.2.2.2.2.1 _ k i _ h1 h2).2.symm
  have hcont : ContinuousAt (fun z => O.phiY k i (atlasCoord O.phiY (O.Q x ab1 ab2 z) k)) z0 :=
    ContinuousAt.comp (g := O.phiY k i) (f := fun z => atlasCoord O.phiY (O.Q x ab1 ab2 z) k)
      ((hAt.2.2.2.1 k i).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).continuousAt
      hk_diff.continuousAt
  exact ⟨hev_in, hcont.congr hev_eq.symm⟩

private lemma h4rf_isOpen_lift_base {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQhol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x ab1 ab2 z))
    (i : ι) {U : Set F1PhasePt} (hUo : IsOpen U) :
    IsOpen {u : H3ModQ |
      AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (u 0, u 1)) i ∧
      f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (u 0, u 1)) i) 1 ∈ U} := by
  rw [isOpen_iff_mem_nhds]; intro u hu
  have hu2 : Continuous (fun w : H3ModQ => (w 0, w 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  obtain ⟨hev_in, hcont_y⟩ := h4rf_Q_chartHol_at hAt hQhol hu.1
  have hcont_c : ContinuousAt (fun w : H3ModQ =>
      f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (w 0, w 1)) i) 1) u :=
    ContinuousAt.comp (g := fun y => f1ContactToPhase y 1)
      (f := fun w : H3ModQ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (w 0, w 1)) i)
      (h4rf_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt
      (ContinuousAt.comp
        (g := fun z : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 z) i)
        (f := fun w : H3ModQ => (w 0, w 1)) hcont_y hu2.continuousAt)
  filter_upwards [hu2.continuousAt.eventually hev_in, hcont_c.eventually (hUo.mem_nhds hu.2)] with w h1 h2
  exact ⟨h1, h2⟩

private lemma h4rf_isOpen_opModDomOv_base {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQhol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x ab1 ab2 z))
    (hMod : OpIsLocallyStandardModuleAtV2 O x)
    {a b : ι} (hOOp_o : IsOpen (O.OOp a b)) :
    IsOpen {u : H3ModQ | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O x a b} := by
  rw [isOpen_iff_mem_nhds]; intro u hu
  let σ := O.modPatch a; let τ := O.modPatch b
  have hu2 : Continuous (fun w : H3ModQ => (w 0, w 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have e_da : ∀ᶠ w : H3ModQ in 𝓝 u, ((w 0, w 1), (1 : ℂ)) ∈ O.modDom x a :=
    (hu2.prodMk continuous_const).continuousAt.eventually ((hMod.1 a).1.mem_nhds hu.1)
  have e1 : ∀ᶠ w : H3ModQ in 𝓝 u, σ.1 ≠ τ.1 → w 0 ≠ 0 := by
    by_cases h : σ.1 = τ.1
    · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
    · exact ((continuous_apply 0).continuousAt.eventually_ne (hu.2.1 h)).mono fun _ h0 _ => h0
  have e2 : ∀ᶠ w : H3ModQ in 𝓝 u, σ.2 ≠ τ.2 → w 1 ≠ 0 := by
    by_cases h : σ.2 = τ.2
    · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
    · exact ((continuous_apply 1).continuousAt.eventually_ne (hu.2.2.1 h)).mono fun _ h0 _ => h0
  obtain ⟨hev_a, hcont_a⟩ := h4rf_Q_chartHol_at hAt hQhol hu.2.2.2.1
  obtain ⟨hev_b, _⟩ := h4rf_Q_chartHol_at hAt hQhol hu.2.2.2.2.1
  have hcont_c : ContinuousAt (fun w : H3ModQ =>
      f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 (w 0, w 1)) a) 1) u :=
    ContinuousAt.comp (g := fun y => f1ContactToPhase y 1)
      (f := fun w : H3ModQ => atlasCoord O.phiY (O.Q x σ.1 σ.2 (w 0, w 1)) a)
      (h4rf_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt
      (ContinuousAt.comp
        (g := fun z : ℂ × ℂ => atlasCoord O.phiY (O.Q x σ.1 σ.2 z) a)
        (f := fun w : H3ModQ => (w 0, w 1)) hcont_a hu2.continuousAt)
  have hcont_p : ContinuousAt (fun w : H3ModQ => (p1p1Coord σ τ (w 0, w 1), (1 : ℂ))) u :=
    (ContinuousAt.comp (g := p1p1Coord σ τ) (f := fun w : H3ModQ => (w 0, w 1))
      (h4rf_p1p1Coord_cont hu.2.1 hu.2.2.1) hu2.continuousAt).prodMk continuousAt_const
  filter_upwards [e_da, e1, e2, hu2.continuousAt.eventually hev_a, hu2.continuousAt.eventually hev_b,
    hcont_c.eventually (hOOp_o.mem_nhds hu.2.2.2.2.2.1),
    hcont_p.eventually ((hMod.1 b).1.mem_nhds hu.2.2.2.2.2.2)] with w h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma h4rf_opModDomOv_conic {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hMod : OpIsLocallyStandardModuleAtV2 O x) {a b : ι} (hOOp_c : f1IsConic (O.OOp a b))
    {V : Set H3ModQ} (hV : ∀ u ∈ V, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O x a b) :
    h1SymbolCone V ⊆ opModDomOv O x a b := fun pt hpt => by
  have h1 := hV ![pt.1.1, pt.1.2] hpt.1
  refine ⟨by simpa [mul_one] using ((hMod.1 a).2 _ h1.1).2 pt.2 hpt.2,
    h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ?_,
    by simpa [mul_one] using ((hMod.1 b).2 _ h1.2.2.2.2.2.2).2 pt.2 hpt.2⟩
  have hsc := hOOp_c _ h1.2.2.2.2.2.1 pt.2 hpt.2
  rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc

private lemma h4rf_isOpen_opModDom3_base {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQhol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x ab1 ab2 z))
    (hMod : OpIsLocallyStandardModuleAtV2 O x)
    {a b c : ι} (hOab : IsOpen (O.OOp a b)) (hOac : IsOpen (O.OOp a c))
    (hObc : IsOpen (O.OOp b c)) (hO3 : IsOpen (O.O3Op a b c)) :
    IsOpen {u : H3ModQ | ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O x a b c} := by
  rw [isOpen_iff_mem_nhds]; intro u hu
  let σ := O.modPatch a; let τ := O.modPatch b; let υ := O.modPatch c
  have hu2 : Continuous (fun w : H3ModQ => (w 0, w 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have h2u : Continuous (fun w : ℂ × ℂ => (![w.1, w.2] : H3ModQ)) :=
    continuous_pi fun k => by fin_cases k; exact continuous_fst; exact continuous_snd
  have hOv_ab := (h4rf_isOpen_opModDomOv_base hAt hQhol hMod hOab).mem_nhds hu.1.1
  have hOv_ac := (h4rf_isOpen_opModDomOv_base hAt hQhol hMod hOac).mem_nhds hu.1.2
  have hOv_bc_o := h4rf_isOpen_opModDomOv_base hAt hQhol hMod hObc
  have hcont_p : ContinuousAt (fun w : H3ModQ =>
      (![(p1p1Coord σ τ (w 0, w 1)).1, (p1p1Coord σ τ (w 0, w 1)).2] : H3ModQ)) u :=
    ContinuousAt.comp (g := fun w : ℂ × ℂ => (![w.1, w.2] : H3ModQ))
      (f := fun w : H3ModQ => p1p1Coord σ τ (w 0, w 1))
      h2u.continuousAt
      (ContinuousAt.comp (g := p1p1Coord σ τ) (f := fun w : H3ModQ => (w 0, w 1))
        (h4rf_p1p1Coord_cont hu.1.1.2.1 hu.1.1.2.2.1) hu2.continuousAt)
  have e_bc : ∀ᶠ w : H3ModQ in 𝓝 u, (p1p1Coord σ τ (w 0, w 1), (1 : ℂ)) ∈ opModDomOv O x b c :=
    hcont_p.eventually (hOv_bc_o.mem_nhds hu.2.2.2.2.2.2.2)
  have hLift3 := (h4rf_isOpen_lift_base hAt hQhol a hO3).mem_nhds ⟨hu.1.1.2.2.2.1, hu.2.2.2.2.2.2.1⟩
  filter_upwards [hOv_ab, hOv_ac, e_bc, hLift3] with w h1 h2 h3 h4
  exact ⟨⟨h1, h2⟩, h2.2.1, h2.2.2.1, h3.2.1, h3.2.2.1, h2.2.2.2.2.1, h4.2, h3⟩

private lemma h4rf_opModDom3_conic {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hMod : OpIsLocallyStandardModuleAtV2 O x) {a b c : ι}
    (hOab : f1IsConic (O.OOp a b)) (hOac : f1IsConic (O.OOp a c))
    (hObc : f1IsConic (O.OOp b c)) (hO3 : f1IsConic (O.O3Op a b c))
    {V : Set H3ModQ} (hV : ∀ u ∈ V, ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O x a b c) :
    h1SymbolCone V ⊆ opModDom3 O x a b c := fun pt hpt => by
  have h1 := hV ![pt.1.1, pt.1.2] hpt.1
  have hab : pt ∈ opModDomOv O x a b := h4rf_opModDomOv_conic hMod hOab (fun u hu => (hV u hu).1.1) hpt
  have hac : pt ∈ opModDomOv O x a c := h4rf_opModDomOv_conic hMod hOac (fun u hu => (hV u hu).1.2) hpt
  have hbc : (p1p1Coord (O.modPatch a) (O.modPatch b) pt.1, pt.2) ∈ opModDomOv O x b c := by
    have hb1 := h1.2.2.2.2.2.2.2
    refine ⟨by simpa [mul_one] using ((hMod.1 b).2 _ hb1.1).2 pt.2 hpt.2,
      hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, ?_,
      by simpa [mul_one] using ((hMod.1 c).2 _ hb1.2.2.2.2.2.2).2 pt.2 hpt.2⟩
    have hsc := hObc _ hb1.2.2.2.2.2.1 pt.2 hpt.2
    rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc
  have ho3 : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch a).1 (O.modPatch a).2 pt.1) a) pt.2 ∈
      O.O3Op a b c := by
    have hsc := hO3 _ h1.2.2.2.2.2.2.1 pt.2 hpt.2
    rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc
  exact ⟨⟨hab, hac⟩, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, ho3, hbc⟩

private lemma h4rf_slit_pt_mem_gen (σ : P1P1Chart) (s : Bool) (u : ℂ × ℂ) {t : ℂ}
    (ht0 : t ≠ 0) (hs : t ∈ f1SlitPlane s) :
    f1SkyConeChartInv σ (u.1, u.2, t) ∈ f1SkyConeSlitDom (σ, s) := by
  rcases σ with ⟨a, b⟩
  cases a <;> cases b
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg Prod.fst h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg (fun x : F1QuadricPt => x.2.1) h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg (fun x : F1QuadricPt => x.2.2.1) h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg (fun x : F1QuadricPt => x.2.2.2) h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩

private lemma h4rf_root_mark_slit_pt_gen (σ : P1P1Chart) (s : Bool) (u : ℂ × ℂ) {t : ℂ} (ht0 : t ≠ 0) :
    h1RootOpMarkV1 (σ, s) (f1SkyConeChartInv σ (u.1, u.2, t)) = (u, t) := by
  rcases σ with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, f1SkyConeChartInv,
      mul_div_cancel_right₀ _ ht0]

private lemma h4rf_slit_cover (σ : P1P1Chart) (u : ℂ × ℂ) {t : ℂ} (ht0 : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt),
      z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (u, t) := by
  by_cases h1 : t.im = 0 ∧ t.re ≤ 0
  · have htr : t ∈ f1SlitPlane true := by
      intro h2; exact ht0 (Complex.ext (le_antisymm h1.2 h2.2) h1.1)
    exact ⟨(σ, true), f1SkyConeChartInv σ (u.1, u.2, t),
      h4rf_slit_pt_mem_gen σ true u ht0 htr, h4rf_root_mark_slit_pt_gen σ true u ht0⟩
  · exact ⟨(σ, false), f1SkyConeChartInv σ (u.1, u.2, t),
      h4rf_slit_pt_mem_gen σ false u ht0 h1, h4rf_root_mark_slit_pt_gen σ false u ht0⟩

private lemma h4rf_calibrated_cone_mem :
    f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) :=
  ⟨⟨fun h => by simpa [f1CalibratedConePt] using congrArg Prod.fst h,
    by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩

private lemma h4rf_flat_read_ne_zero {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hIso : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem flat)
    {I : F1ConeCoverIdx} {z : F1QuadricPt} (hz : z ∈ f1SkyConeSlitDom I) :
    h1ProjectiveFlatReadV1 flat I z ≠ 0 :=
  div_ne_zero (hIso.2.1 I z hz)
    (hIso.2.1 ((false, false), false) f1CalibratedConePt h4rf_calibrated_cone_mem)

private lemma h4rf_germ_unit_invariant {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ)
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (P : F1ZSym) (hPa : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P)
    (v : H1SymbolSection W) (hPv : opModIsAnalytic 0 W (O.modAct x i P v.val)) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U, W, L, hp, ⟨O.modAct x i P v.val, hPv⟩⟩ : H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U, W, L, hp, v⟩ := by
  apply Quot.sound
  refine ⟨U, W, L, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    ⟨O.modAct x i P v.val, hPv⟩, v, h4rf_opModEqOn_refl _ _, h4rf_opModEqOn_refl _ _, ?_⟩
  apply Quot.sound
  have hLift : h1SymbolSkyLift O x i p ∈ U := (L.2.2.2.2.2.2 p hp).2
  have hZero : opModIsAnalytic 0 W (fun _ _ _ => 0) :=
    h4rf_opModIsAnalytic_zero L.2.2.2.1 L.2.2.2.2.1
  refine H1SymbolFiberRel.balance P hPa v ⟨fun _ _ _ => 0, hZero⟩ ?_ ?_
  · intro d pt _; simp [opModAdd]
  · intro d pt _; simp [opModAdd, opModSmul, f1Principal, hP1.2 _ hLift]

private lemma h4rf_germ_restrict_eq {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L1 : OpModDomLiftsInto O x i U1 W1) (L2 : OpModDomLiftsInto O x i U2 W2)
    (hp1 : p ∈ W1) (hp2 : p ∈ W2) (hU : U2 ⊆ U1) (hW : W2 ⊆ W1)
    (v1 : H1SymbolSection W1) (v2 : H1SymbolSection W2) (heq : opModEqOn W2 v1.val v2.val) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U1, W1, L1, hp1, v1⟩ : H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U2, W2, L2, hp2, v2⟩ :=
  Quot.sound ⟨U2, W2, L2, hp2, hU, Subset.rfl, hW, Subset.rfl, v2, v2,
    heq, h4rf_opModEqOn_refl _ _, rfl⟩

private lemma h4rf_lifts_mono {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W1) (h2o : IsOpen W2)
    (h2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hsub : W2 ⊆ W1) :
    OpModDomLiftsInto O x i U W2 :=
  ⟨L.1, L.2.1, L.2.2.1, h2o, h2c, hsub.trans L.2.2.2.2.2.1, fun pt hpt => L.2.2.2.2.2.2 pt (hsub hpt)⟩

private lemma h4rf_singleLine_angular_eq {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {rt : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) rt)
    {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (C.V a))
    (g : H1RootGermV1 O x i p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp g =
      h1GermAngularReadV1 (C.line a) x hx p hp (hi ▸ g) := by
  subst hi; rfl

private lemma h4rf_singleLine_angular_eq_pt {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {rt : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) rt)
    {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i)
    {p p' : (ℂ × ℂ) × ℂ} (hp_eq : p = p')
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W)
    (hpW : p ∈ W) (hp'W : p' ∈ W)
    (hpC : p ∈ h1SymbolCone (C.V a)) (hp'C : p' ∈ h1SymbolCone (C.V a))
    (v1 v2 : H1SymbolSection W) (hv : v1.val = v2.val) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hpC
      (Quot.mk _ ⟨U, W, L, hpW, v1⟩) =
    h1GermAngularReadV1 (C.line a) x hx p' hp'C
      (hi ▸ Quot.mk _ ⟨U, W, L, hp'W, v2⟩) := by
  subst hp_eq hi
  have hveq : v1 = v2 := Subtype.ext hv
  subst hveq
  rfl

private lemma h4rf_ct2_angular_eq {κ β : Type} [Fintype β]
    {O2 : IndependentOperatorTuple κ} {rt : MPt → κ → H3ModQ → Prop}
    {x1 x2 : MPt}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => x1) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => x2) rt}
    (h0 : x1 = x2) (hCt : h0 ▸ Ct1 = Ct2)
    (t1 t2 : β) (hx1 : x1 ∈ Ct1.X t1) (hx2 : x2 ∈ Ct2.X t2)
    (j1 j2 : κ) (hT1 : Ct1.index t1 = j1) (hT2 : Ct2.index t2 = j2)
    (U1 U2 : Set F1PhasePt) (W1 W2 : Set ((ℂ × ℂ) × ℂ))
    (hov : OpModOvPair O2 x1 j1 j2 W2 W1)
    (L1 : OpModDomLiftsInto O2 x1 j1 U1 W1)
    (L2 : OpModDomLiftsInto O2 x2 j2 U2 W2)
    (hW1 : W1 ⊆ h1SymbolCone (Ct1.V t1)) (hW2 : W2 ⊆ h1SymbolCone (Ct2.V t2))
    (p1 p2 : (ℂ × ℂ) × ℂ)
    (hp12 : p1p1Coord (O2.modPatch j1) (O2.modPatch j2) p1.1 = p2.1)
    (hp1 : p1 ∈ W1) (hp2 : p2 ∈ W2)
    (hp1' : p1 ∈ h1SymbolCone (Ct1.V t1)) (hp2' : p2 ∈ h1SymbolCone (Ct2.V t2))
    (v : H1SymbolSection W2)
    (htau : opModIsAnalytic 0 W1 (O2.tauMod x1 j1 j2 v.val)) :
    h1GermAngularReadV1 (Ct1.line t1) x1 hx1 p1 hp1'
      (hT1 ▸ Quot.mk _ ⟨U1, W1, L1, hp1, ⟨O2.tauMod x1 j1 j2 v.val, htau⟩⟩) =
    O2.rootTrans j1 j2 x1 (O2.modPatch j1).1 (O2.modPatch j1).2 p1.1 *
    h1GermAngularReadV1 (Ct2.line t2) x2 hx2 p2 hp2'
      (hT2 ▸ Quot.mk _ ⟨U2, W2, L2, hp2, v⟩) := by
  subst h0; subst hCt; subst hT1; subst hT2
  exact Ct1.angular t1 t2 x1 hx1 hx2 U1 U2 W1 W2 hov L1 L2 hW1 hW2 p1 p2 hp12 hp1 hp2 hp1' hp2' v htau

private lemma h4rf_prop_cocycle_cancel {u1 u2 s1 s2 t1 t2 r1 r2 c1 c2 : ℂ}
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hc2 : c2 ≠ 0)
    (hSky1 : c1 * s1 = r1 * s2)
    (hSky2 : c2 * t1 = r2 * t2)
    (hUnit : u2 * c1 = c2 * u1) :
    ((u1⁻¹ * t1 / s1) * r1) = r2 * (u2⁻¹ * t2 / s2) := by
  field_simp [hu1, hu2, hs1, hs2]
  have h1 : t1 * r1 * s2 * u2 * c2 = r2 * t2 * s1 * u1 * c2 := by
    calc t1 * r1 * s2 * u2 * c2
        = (c2 * t1) * (r1 * s2) * u2 := by ring
      _ = (r2 * t2) * (c1 * s1) * u2 := by rw [hSky2, ← hSky1]
      _ = r2 * t2 * s1 * (u2 * c1) := by ring
      _ = r2 * t2 * s1 * (c2 * u1) := by rw [hUnit]
      _ = r2 * t2 * s1 * u1 * c2 := by ring
  have h2 := mul_right_cancel₀ hc2 h1
  linear_combination h2

private lemma h4rf_window_exists_subpairs {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
      IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
      Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
      Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
      OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs) ∧
      OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt) := by
  intro q hq
  obtain ⟨Us, hLs⟩ := Cs.lift R.s 0 R.source_base
  obtain ⟨Ut, hLt⟩ := Ct.lift R.t (h.base 0) R.target_base
  have hLs' : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone (Cs.V R.s)) := by
    simpa [R.source_index] using hLs
  have hLt' : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone (Ct.V R.t)) := by
    simpa [R.target_index] using hLt
  rcases R.P.spec with ⟨_, hSrcOpen, _, _, _, _, hAngInvAn, hAng_spec, hAngInv_spec, _⟩
  let Vt : Set H3ModQ := R.window
  let Vs : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' R.window
  have hVto : IsOpen Vt := Metric.isOpen_ball
  have hVso : IsOpen Vs := hAngInvAn.continuousOn.isOpen_inter_preimage hSrcOpen hVto
  have hVsSub : Vs ⊆ R.P.source ∩ Cs.V R.s := fun u hu => by
    have hInv := hAngInv_spec u hu.1
    refine ⟨hu.1, ?_⟩
    have h1 := R.in_source hu.2
    rwa [hInv.2] at h1
  have hqP : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius := R.in_parent hq
  have hAngq := hAng_spec q hqP
  refine ⟨Vs, Vt, Us, Ut, hVso, hVto, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
    hVsSub, Subset.rfl,
    fun u hu => ⟨(hAng_spec u (R.in_parent hu)).1,
      by simpa [(hAng_spec u (R.in_parent hu)).2.1] using hu⟩,
    fun u hu => hu.2,
    h4rf_lifts_mono hLs' (h4rf_isOpen_h1SymbolCone hVso)
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
      (fun pt hpt => ⟨(hVsSub hpt.1).2, hpt.2⟩),
    h4rf_lifts_mono hLt' (h4rf_isOpen_h1SymbolCone hVto)
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
      (fun pt hpt => ⟨R.in_target hpt.1, hpt.2⟩)⟩

/-! ### 2. Continuity and Scaling of `opCompPhaseMap` -/

private lemma h4rf_opComp_cont_and_smul {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY) (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hUOp2_sec : ∀ b, O2.UOp b ⊆ f1ConicSector)
    (hVsrc : ∀ a, IsOpen (h.Vsrc a) ∧ h.Vsrc a ⊆ O1.UY a)
    (hMapF : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hMapFInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hVtgt : ∀ b, IsOpen (h.Vtgt b) ∧ h.Vtgt b ⊆ O2.UY b)
    (hunit_d : ∀ a b, DifferentiableOn ℂ (h.unit a b)
      {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b})
    (i : ι) (j : κ) :
    let Dgood : Set F1PhasePt :=
      {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
    ContinuousOn (opCompPhaseMap O1 h i j) Dgood ∧
    (∀ q ∈ Dgood, ∀ s : ℂ, s ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, s • q.2) =
        ((opCompPhaseMap O1 h i j q).1, s • (opCompPhaseMap O1 h i j q).2)) := by
  intro Dgood
  refine ⟨fun q hq => ContinuousAt.continuousWithinAt ?_, fun q _ s hs => ?_⟩
  · have hsec : q ∈ f1ConicSector := hUOp2_sec j hq.1.1
    have hp_c := h4rf_continuousOn_f1PhaseToContact.continuousAt (h4rf_isOpen_f1ConicSector.mem_nhds hsec)
    have hy'0 : f1PhaseToContact q ∈ h.Vtgt j := hq.1.2.1
    obtain ⟨k1, hk1_ev, hk1_diff⟩ := hMapFInv.2 (j, f1PhaseToContact q) hy'0
    have hk1_0 := hk1_ev.self_of_nhds
    have hk1_i : atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) k1 ∈ O1.OY k1 i :=
      (h4rf_atlasInChart_of_same hAt1
        (show AtlasSame O1.OY O1.phiY (h.fInv (j, f1PhaseToContact q))
            (k1, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) k1) from ⟨hk1_0, rfl⟩)
        hq.1.2.2.1).1
    have hy_c_k1 : ContinuousAt (fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) k1) q :=
      ContinuousAt.comp (f := f1PhaseToContact) hk1_diff.continuousAt hp_c
    have hev_k1 := hp_c.eventually hk1_ev
    have hev_k1i := hy_c_k1.eventually ((hAt1.2.1 k1 i).1.mem_nhds hk1_i)
    have hy_c : ContinuousAt (fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i) q := by
      have hev_eq : (fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i) =ᶠ[𝓝 q]
          (fun z => O1.phiY k1 i (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) k1)) := by
        filter_upwards [hev_k1, hev_k1i] with z h1 h2; exact (hAt1.2.2.2.2.2.2.1 _ k1 i _ h1 h2).2.symm
      exact (ContinuousAt.comp (f := fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) k1)
        (((hAt1.2.2.2.1 k1 i).differentiableAt ((hAt1.2.1 k1 i).1.mem_nhds hk1_i)).continuousAt)
        hy_c_k1).congr hev_eq.symm
    let y0 := atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i
    have hIn_j : AtlasInChart O2.OY (h.f (i, y0)) j := by
      have hm_inv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv
          (j, f1PhaseToContact q) (i, y0) :=
        ⟨(j, f1PhaseToContact q), h4rf_atlasSame_refl hAt2 ((hVtgt j).2 hy'0), hy'0, ⟨hq.1.2.2.1, rfl⟩⟩
      have hm_fwd := (hbij (i, y0) (j, f1PhaseToContact q)).mpr hm_inv
      have hy0_id : O1.phiY i i y0 = y0 := (hAt1.2.2.1 i).2 y0 ((hVsrc i).2 hq.2)
      have hcoord := h4rf_atlasMapsTo_coord hAt1 hAt2 hMapF
        (show AtlasInChart O1.OY (i, y0) i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hq.2)
        (by dsimp only [atlasCoord]; rw [hy0_id]; exact hq.2)
        (show AtlasInChart O2.OY (j, f1PhaseToContact q) j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'0)
        hm_fwd
      have hcoord1 := hcoord.1
      dsimp only [atlasCoord] at hcoord1
      rwa [hy0_id] at hcoord1
    have hopen_dom : IsOpen {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} := by
      rw [isOpen_iff_mem_nhds]; intro y hy
      obtain ⟨k, hk_ev, hk_diff⟩ := hMapF.2 (i, y) hy.1
      have hk0 := hk_ev.self_of_nhds
      have hkj : atlasCoord O2.phiY (h.f (i, y)) k ∈ O2.OY k j :=
        (h4rf_atlasInChart_of_same hAt2
          (show AtlasSame O2.OY O2.phiY (h.f (i, y)) (k, atlasCoord O2.phiY (h.f (i, y)) k) from ⟨hk0, rfl⟩)
          hy.2).1
      filter_upwards [(hVsrc i).1.mem_nhds hy.1, hk_ev,
        hk_diff.continuousAt.eventually ((hAt2.2.1 k j).1.mem_nhds hkj)] with y' h1 h2 h3
      exact ⟨h1, (hAt2.2.2.2.2.2.2.1 _ k j _ h2 h3).1⟩
    have hunit_c : ContinuousAt (fun z => h.unit i j
        (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i)) q :=
      ContinuousAt.comp (f := fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i)
        (((hunit_d i j).differentiableAt (hopen_dom.mem_nhds ⟨hq.2, hIn_j⟩)).continuousAt) hy_c
    exact h4rf_continuous_f1ContactToPhase.continuousAt.comp
      (hy_c.prodMk (hunit_c.mul ((continuous_apply 0).comp continuous_snd).continuousAt))
  · simp only [opCompPhaseMap, h4rf_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, ← h4rf_f1ContactToPhase_smul]

/-! ### 3. Rooted Slit-Read Determination `c_sc = 1` (Zero `opModGen0`, Zero `h4HasOrder0SymbolLaw`) -/

private lemma h4rf_sky_preimage_unique {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {x2 : MPt}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY) (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    {a b c d : Bool} {u1 u2 v : ℂ × ℂ}
    (hm1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 a b u1) (O2.Q x2 c d v))
    (hm2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 a b u2) (O2.Q x2 c d v)) :
    u1 = u2 := by
  obtain ⟨r1, hr1s, hr1v, hr1m⟩ := (hbij _ _).mp hm1
  obtain ⟨r2, hr2s, hr2v, hr2m⟩ := (hbij _ _).mp hm2
  have hr12 := h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 hr1s) hr2s
  have hsame := h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 hr1m)
    (h4rf_atlasSame_trans hAt1 (hfInv.1 r1 r2 hr1v hr2v hr12) hr2m)
  have hp := h4rf_p1p1Coord_of_same (hSky1.2.1.1 a b u1 a b u2 hsame)
  simpa [p1p1Coord, p1FactorCoord] using hp.2.2

private lemma h4rf_ct1_ang_smul {κ β : Type} [Fintype β]
    {O2 : IndependentOperatorTuple κ} {x2 : MPt} {rt : MPt → κ → H3ModQ → Prop}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => x2) rt}
    (hStdT : h4RootSliceStandardAtV1 Ct1)
    {t : β} (ht : x2 ∈ Ct1.X t) {j : κ} (hj : Ct1.index t = j)
    {B : Set H3ModQ} (hBo : IsOpen B) (hBsub : B ⊆ Ct1.V t)
    {U : Set F1PhasePt} (L : OpModDomLiftsInto O2 x2 j U (h1SymbolCone B))
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone B) (hp' : p ∈ h1SymbolCone (Ct1.V t))
    (c : ℂ) (w : OpModSec) (hw : opModIsAnalytic 0 (h1SymbolCone B) w) :
    h1GermAngularReadV1 (Ct1.line t) x2 ht p hp'
      (hj ▸ Quot.mk (H1RootGermRelV1 (O := O2) (x := x2) (i := j) (p := p))
        ⟨U, h1SymbolCone B, L, hp, ⟨opModSmul c w, h4rf_opModIsAnalytic_smul c hw⟩⟩) =
    c * h1GermAngularReadV1 (Ct1.line t) x2 ht p hp'
      (hj ▸ Quot.mk (H1RootGermRelV1 (O := O2) (x := x2) (i := j) (p := p))
        ⟨U, h1SymbolCone B, L, hp, ⟨w, hw⟩⟩) := by
  subst hj
  have hSubCone : h1SymbolCone B ⊆ h1SymbolCone (Ct1.V t) := fun z hz => ⟨hBsub hz.1, hz.2⟩
  have hsmul := (hStdT t ht B hBo hBsub).2 c w hw
  have hr1 := (Ct1.line t).model_reads x2 ht p hp'
    ⟨U, h1SymbolCone B, L, hp, ⟨opModSmul c w, h4rf_opModIsAnalytic_smul c hw⟩⟩ hSubCone
  have hr2 := (Ct1.line t).model_reads x2 ht p hp'
    ⟨U, h1SymbolCone B, L, hp, ⟨w, hw⟩⟩ hSubCone
  simp only [h1GermAngularReadV1]
  rw [hr1, hr2]
  have hpt : opModPrincipal 0 (Ct1.standard t x2 (opModSmul c w)) p.1 p.2 =
      c * opModPrincipal 0 (Ct1.standard t x2 w) p.1 p.2 := by
    simpa [opModPrincipal, opModSmul] using hsmul 0 p hp
  rw [hpt]
  simpa [smul_eq_mul] using
    ((Ct1.line t).frame.line (x2, h1ProjectiveAngleV1 p)).map_smul c
      (opModPrincipal 0 (Ct1.standard t x2 w) p.1 p.2)

private lemma h4rf_build_test_section
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0))
    (hbase0 : c1.affHom.base 0 = c2.affHom.base 0)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2)
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin))
    {i : ι} {j : κ} {q0 q0' : ℂ × ℂ}
    (hIn_s0 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0) i)
    (_hIn_t0 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0') j)
    (hMap0_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0)
      (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0')) :
    ∃ (R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2)
      (q2 : H3ModQ) (B_s2 B_t2 B_s0_pre : Set H3ModQ) (Us2 Ut2 : Set F1PhasePt)
      (u_sec : OpModSec),
      h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod ∧
      q2 ∈ R2.window ∧
      P1P1Same (O2.modPatch j).1 (O2.modPatch j).2 q0'
        (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1) ∧
      IsOpen B_s2 ∧ IsOpen B_t2 ∧ IsOpen B_s0_pre ∧
      R2.P.angle q2 ∈ B_s2 ∧ q2 ∈ B_t2 ∧ (![q0.1, q0.2] : H3ModQ) ∈ B_s0_pre ∧
      B_s2 ⊆ R2.P.source ∩ Cs.V R2.s ∧ B_t2 ⊆ R2.window ∧
      Set.MapsTo R2.P.angle B_t2 B_s2 ∧ Set.MapsTo R2.P.angleInv B_s2 B_t2 ∧
      OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2) ∧
      OpModDomLiftsInto O2 (c2.affHom.base 0) R2.P.j Ut2 (h1SymbolCone B_t2) ∧
      h1SymbolCone B_s2 ⊆ opModDomOv O1 0 R2.P.i i ∧
      OpModOvPair O1 0 i R2.P.i (h1SymbolCone B_s2) (h1SymbolCone B_s0_pre) ∧
      opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec ∧
      opModIsAnalytic 0 (h1SymbolCone B_s0_pre) (O1.tauMod 0 i R2.P.i u_sec) ∧
      (∀ (Ls2 : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
         (hu : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
         (hp2 : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone B_s2)
         (hp2' : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone (Cs.V R2.s)),
        h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ((R2.P.angle q2 0, R2.P.angle q2 1), 1) hp2'
          (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2, Ls2, hp2, ⟨u_sec, hu⟩⟩) ≠ 0) := by
  let x2 := c1.affHom.base 0
  let σ0 := O1.modPatch i; let τ0 := O2.modPatch j
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hQhol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z) := by
    obtain ⟨W0, hW0, hWh⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hWh ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW0, trivial⟩
    exact ⟨k, (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev,
      hk_d.comp z ((differentiableAt_const (0 : MPt)).prodMk differentiableAt_id)⟩
  obtain ⟨W1_op, hW1_op_m, _, hW1_op⟩ := hO1.2.2.2.2.2.2.2.2.1
  have hSkyPhase1 := hW1_op 0 (mem_of_mem_nhds hW1_op_m)
  obtain ⟨W1_mod, hW1_mod_m, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_m)
  obtain ⟨W2_loc, hW2_loc_m, _, _, hW2_loc⟩ := hLoc2
  have hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 := (hW2_loc x2 (mem_of_mem_nhds hW2_loc_m)).1
  have hMod2 : OpIsLocallyStandardModuleAtV2 O2 x2 := hc1.2.1
  obtain ⟨W_aff, hW_aff_nbhd, _, hW_aff_maps, _⟩ := hEq.1.2
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hc1.1.2.2.2.2.2.2.2.2.1 p q, hc1.1.2.2.2.2.2.2.2.2.2.1 p q⟩
  obtain ⟨cover2, hCov2_sky, hCov2_slit⟩ := hc2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R2, hR2_mem, w2, hSame_t02, hw2_mem⟩ := hCov2_sky τ0.1 τ0.2 q0'
  set i2 := R2.P.i; set j2 := R2.P.j
  set σ2 := O1.modPatch i2; set τ2 := O2.modPatch j2
  set q2 : H3ModQ := ![w2.1, w2.2]
  have hq2_mem : q2 ∈ R2.window := hw2_mem
  set p2_2 : ℂ × ℂ := (R2.P.angle q2 0, R2.P.angle q2 1)
  have hSame_t02' : P1P1Same τ0.1 τ0.2 q0' τ2.1 τ2.2 (q2 0, q2 1) := by simpa [q2] using hSame_t02
  rcases R2.P.spec with ⟨_, _, _, hR2_Ws, hR2_Wt, hR2_angAn, hR2_angInvAn, hR2_ang, _, _⟩
  have hMap2_c2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
      (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q x2 τ2.1 τ2.2 (q2 0, q2 1)) := by
    simpa [x2, hbase0] using (hR2_ang q2 (R2.in_parent hq2_mem)).2.2
  have hMap2_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q x2 τ2.1 τ2.2 (q2 0, q2 1)) :=
    (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ2.1, σ2.2, p2_2, rfl⟩)).mpr hMap2_c2
  have hSame_s02 : P1P1Same σ0.1 σ0.2 q0 σ2.1 σ2.2 p2_2 := by
    have hst := hSky2.1 _ _ _ _ _ _ hSame_t02'
    obtain ⟨r1, hr1s, hr1v, hr1m⟩ := (hbij1 _ _).mp hMap0_c1
    obtain ⟨r2, hr2s, hr2v, hr2m⟩ := (hbij1 _ _).mp hMap2_c1
    have hr12 := h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 hr1s) (h4rf_atlasSame_trans hAt2 hst hr2s)
    have hss := h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 hr1m)
      (h4rf_atlasSame_trans hAt1 (hc1.1.2.2.2.2.2.2.2.1.1 r1 r2 hr1v hr2v hr12) hr2m)
    exact hSky1.2.1.1 _ _ _ _ _ _ hss
  have hC_s02 := h4rf_p1p1Coord_of_same hSame_s02
  have hIn_s2 : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p2_2) i2 :=
    ((hMod1.2.1 i2 p2_2 1).mp (hR2_Ws ⟨by simpa [p2_2, h4rf_fin2_eta] using (hR2_ang q2 (R2.in_parent hq2_mem)).1,
      one_ne_zero⟩).1.1).2
  obtain ⟨Vs2_0, Vt2_0, _, Ut2_0, hVs2_0o, hVt2_0o, hp2_Vs2_0, hq2_Vt2_0, hVs2_0sub, hVt2_0sub,
    _, _, _, hLt2_0⟩ := (hCov2_slit R2 hR2_mem).1 q2 hq2_mem
  have hp2_cs : (p2_2, (1 : ℂ)) ∈ h1SymbolCone (Cs.V R2.s) :=
    ⟨by simpa [p2_2, h4rf_fin2_eta] using (hVs2_0sub hp2_Vs2_0).2, one_ne_zero⟩
  let g_germ : H1RootGermV1 O1 0 (Cs.index R2.s) (p2_2, 1) :=
    ((Cs.line R2.s).model 0 R2.source_base (p2_2, 1) hp2_cs).symm 1
  obtain ⟨rep, hrep⟩ := Quot.exists_rep g_germ
  let Bs_rep : Set H3ModQ := {u : H3ModQ | ((u 0, u 1), (1 : ℂ)) ∈ rep.W}
  have hBs_rep_o : IsOpen Bs_rep := rep.lift.2.2.2.1.preimage
    (Continuous.prodMk ((continuous_apply 0).prodMk (continuous_apply 1)) continuous_const)
  have hp2_Bs_rep : R2.P.angle q2 ∈ Bs_rep := rep.at_point
  have hBs_rep_cone : h1SymbolCone Bs_rep ⊆ rep.W := fun p hp => by
    simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hp.1).2 p.2 hp.2
  have hOv_s20_o := h4rf_isOpen_opModDomOv_base hAt1 hQhol1 hMod1 (hO1.1.2.1 i2 i).1
  have hOv_s02_o := h4rf_isOpen_opModDomOv_base hAt1 hQhol1 hMod1 (hO1.1.2.1 i i2).1
  have hOv_s20_mem : (p2_2, (1 : ℂ)) ∈ opModDomOv O1 0 i2 i := by
    have hs20 := h4rf_p1p1Same_symm hSame_s02
    have hC := h4rf_p1p1Coord_of_same hs20
    have hba := (h4rf_atlasInChart_of_same hAt1 (h4rf_atlasSame_symm hAt1 (hSky1.1 _ _ _ _ _ _ hs20)) hIn_s0).1
    exact ⟨(hMod1.2.1 i2 p2_2 1).mpr ⟨one_ne_zero, hIn_s2⟩, hC.1, hC.2.1, hIn_s2, hba,
      (hSkyPhase1 _ _ p2_2 1 one_ne_zero).2.1 i2 i hIn_s2 hba,
      by rw [hC.2.2]; exact (hMod1.2.1 i q0 1).mpr ⟨one_ne_zero, hIn_s0⟩⟩
  have hOv_s02_mem : (q0, (1 : ℂ)) ∈ opModDomOv O1 0 i i2 := by
    have hba := (h4rf_atlasInChart_of_same hAt1 (h4rf_atlasSame_symm hAt1 (hSky1.1 _ _ _ _ _ _ hSame_s02)) hIn_s2).1
    exact ⟨(hMod1.2.1 i q0 1).mpr ⟨one_ne_zero, hIn_s0⟩, hC_s02.1, hC_s02.2.1, hIn_s0, hba,
      (hSkyPhase1 _ _ q0 1 one_ne_zero).2.1 i i2 hIn_s0 hba,
      by rw [hC_s02.2.2]; exact (hMod1.2.1 i2 p2_2 1).mpr ⟨one_ne_zero, hIn_s2⟩⟩
  let S2_base : Set H3ModQ := (Vs2_0 ∩ Bs_rep) ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i2 i}
  have hS2_base_o : IsOpen S2_base := (hVs2_0o.inter hBs_rep_o).inter hOv_s20_o
  let B_t2 : Set H3ModQ := Vt2_0 ∩ R2.P.angle ⁻¹' S2_base
  have hBt2_o : IsOpen B_t2 :=
    (hR2_angAn.continuousOn.mono (hVt2_0sub.trans R2.in_parent)).isOpen_inter_preimage hVt2_0o hS2_base_o
  have hq2_Bt2 : q2 ∈ B_t2 := ⟨hq2_Vt2_0, ⟨⟨hp2_Vs2_0, hp2_Bs_rep⟩, hOv_s20_mem⟩⟩
  let B_s2 : Set H3ModQ := S2_base ∩ R2.P.angleInv ⁻¹' B_t2
  have hBs2_o : IsOpen B_s2 :=
    (hR2_angInvAn.continuousOn.mono fun _ h => (hVs2_0sub h.1.1).1).isOpen_inter_preimage hS2_base_o hBt2_o
  have hp2_Bs2 : R2.P.angle q2 ∈ B_s2 :=
    ⟨⟨⟨hp2_Vs2_0, hp2_Bs_rep⟩, hOv_s20_mem⟩,
     by change R2.P.angleInv (R2.P.angle q2) ∈ B_t2; rw [(hR2_ang q2 (R2.in_parent hq2_mem)).2.1]; exact hq2_Bt2⟩
  let B_s0_pre : Set H3ModQ :=
    {u ∈ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O1 0 i i2} |
      (σ0.1 ≠ σ2.1 → u 0 ≠ 0) ∧ (σ0.2 ≠ σ2.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord σ0 σ2 (u 0, u 1)).1, (p1p1Coord σ0 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2}
  have hBs0_pre_o : IsOpen B_s0_pre := h4rf_p1p1_preimage_open hOv_s02_o hBs2_o
  have hq0_Bs0_pre : (![q0.1, q0.2] : H3ModQ) ∈ B_s0_pre :=
    ⟨hOv_s02_mem, hC_s02.1, hC_s02.2.1, by simpa [hC_s02.2.2, p2_2, h4rf_fin2_eta] using hp2_Bs2⟩
  have hcone_c : ∀ V : Set H3ModQ, ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
    fun _ _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  have hLs2 : OpModDomLiftsInto O1 0 i2 rep.U (h1SymbolCone B_s2) := by
    have hL : OpModDomLiftsInto O1 0 i2 rep.U rep.W := by simpa [R2.source_index] using rep.lift
    exact h4rf_lifts_mono hL (h4rf_isOpen_h1SymbolCone hBs2_o) (hcone_c B_s2)
      (fun p hp => hBs_rep_cone ⟨hp.1.1.1.2, hp.2⟩)
  have hLt2 : OpModDomLiftsInto O2 (c2.affHom.base 0) j2 Ut2_0 (h1SymbolCone B_t2) :=
    h4rf_lifts_mono hLt2_0 (h4rf_isOpen_h1SymbolCone hBt2_o) (hcone_c B_t2) (fun p hp => ⟨hp.1.1, hp.2⟩)
  have hOv_s20_sub : h1SymbolCone B_s2 ⊆ opModDomOv O1 0 i2 i :=
    h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i2 i).2.1 (fun _ h => h.1.2)
  have hOv_s02 : OpModOvPair O1 0 i i2 (h1SymbolCone B_s2) (h1SymbolCone B_s0_pre) :=
    ⟨h4rf_isOpen_h1SymbolCone hBs2_o, hcone_c B_s2, hOv_s20_sub,
     h4rf_isOpen_h1SymbolCone hBs0_pre_o, hcone_c B_s0_pre,
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i i2).2.1 (fun _ h => h.1),
     fun p hp => ⟨hp.1.2.2.2, hp.2⟩⟩
  have hu_an : opModIsAnalytic 0 (h1SymbolCone B_s2) rep.rep.val :=
    h4rf_opModIsAnalytic_mono (h4rf_isOpen_h1SymbolCone hBs2_o) (hcone_c B_s2)
      (fun p hp => hBs_rep_cone ⟨hp.1.1.1.2, hp.2⟩) rep.rep.property
  have hvi_an : opModIsAnalytic 0 (h1SymbolCone B_s0_pre) (O1.tauMod 0 i i2 rep.rep.val) :=
    (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i2 _ _ hOv_s02).2.2.2 0 rep.rep.val hu_an
  refine ⟨R2, q2, B_s2, B_t2, B_s0_pre, rep.U, Ut2_0, rep.rep.val,
    hCov2_slit R2 hR2_mem, hq2_mem, hSame_t02', hBs2_o, hBt2_o, hBs0_pre_o,
    hp2_Bs2, hq2_Bt2, hq0_Bs0_pre,
    fun u hu => hVs2_0sub hu.1.1.1, fun u hu => hVt2_0sub hu.1,
    fun u hu => ⟨hu.2, by change R2.P.angleInv (R2.P.angle u) ∈ B_t2
                          rw [(hR2_ang u (R2.in_parent (hVt2_0sub hu.1))).2.1]; exact hu⟩,
    fun u hu => hu.2, hLs2, hLt2, hOv_s20_sub, hOv_s02, hu_an, hvi_an, ?_⟩
  intro Ls2 hu hp2 hp2'
  have hGerm_eq : (R2.source_index ▸ Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := i2) (p := (p2_2, 1)))
      ⟨rep.U, h1SymbolCone B_s2, Ls2, hp2, ⟨rep.rep.val, hu⟩⟩ :
      H1RootGermV1 O1 0 (Cs.index R2.s) (p2_2, 1)) = g_germ := by
    rw [← hrep]
    have haux : ∀ (i0 : ι) (hi : Cs.index R2.s = i0)
        (L0 : OpModDomLiftsInto O1 0 i0 rep.U (h1SymbolCone B_s2)),
        (hi ▸ Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := i0) (p := (p2_2, 1)))
          ⟨rep.U, h1SymbolCone B_s2, L0, hp2, ⟨rep.rep.val, hu⟩⟩ :
          H1RootGermV1 O1 0 (Cs.index R2.s) (p2_2, 1)) = Quot.mk _ rep := by
      intro i0 hi L0; subst hi
      exact (h4rf_germ_restrict_eq O1 0 (Cs.index R2.s) rep.lift L0 rep.at_point hp2
        Subset.rfl (fun p hp => hBs_rep_cone ⟨hp.1.1.1.2, hp.2⟩) rep.rep ⟨rep.rep.val, hu⟩
        (h4rf_opModEqOn_refl _ _)).symm
    exact haux i2 R2.source_index Ls2
  rw [hGerm_eq]
  have hmod1 : (Cs.line R2.s).model 0 R2.source_base (p2_2, 1) hp2' g_germ = 1 :=
    Equiv.apply_symm_apply _ 1
  simp only [h1GermAngularReadV1]
  intro hz
  have h0 := congrArg ((Cs.line R2.s).frame.line (0, h1ProjectiveAngleV1 ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)))).symm hz
  simp only [LinearEquiv.symm_apply_apply, map_zero] at h0
  change (Cs.line R2.s).model 0 R2.source_base (p2_2, 1) hp2' g_germ = 0 at h0
  rw [hmod1] at h0
  exact one_ne_zero h0

private lemma h4rf_c_sc_eval
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hStdT : h4RootSliceStandardAtV1 Ct1)
    (hbase0 : c1.affHom.base 0 = c2.affHom.base 0)
    (hCt : hbase0 ▸ Ct1 = Ct2)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2)
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin))
    {i : ι} {j : κ} {V_s0 V_t1 : Set H3ModQ} {U_t_all : Set F1PhasePt}
    {P_ij : F1ZSym} {χ : H3ModQ → H3ModQ} {c_sc : ℂ}
    {R1 : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) Cs Ct1}
    {R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2}
    {q1 q2 : H3ModQ} {B_s2 B_t2 : Set H3ModQ} {Us2 Ut2 : Set F1PhasePt} {u_sec : OpModSec}
    {U_t0_ov U_t1_all : Set F1PhasePt}
    {B_s2' B_t2' B_s0 B_t0 B_s1' B_t1 : Set H3ModQ}
    (hR1_slit : h4GluedSliceWindowSlitMarkComparisonV1 R1 c1.FMod)
    (hR2_slit : h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod)
    (hq1_mem : q1 ∈ R1.window) (hq2_mem : q2 ∈ R2.window)
    (hSame_s12 : P1P1Same (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)
      (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
    (hSame_t12 : P1P1Same (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)
      (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1))
    (hIn_s1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)) R1.P.i)
    (hIn_s2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1)) R2.P.i)
    (hIn_t1 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) R1.P.j)
    (hIn_t2 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)) R2.P.j)
    (hMap1_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1))
      (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)))
    (hMap2_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
      (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)))
    (hMap2_c2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
      (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
      (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)))
    (hBs2_sub : B_s2 ⊆ R2.P.source ∩ Cs.V R2.s) (hBt2_sub : B_t2 ⊆ R2.window)
    (hLs2 : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
    (hu_an : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
    (hu_ne : ∀ (Ls : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
       (hu : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
       (hp2 : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone B_s2)
       (hp2' : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone (Cs.V R2.s)),
      h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ((R2.P.angle q2 0, R2.P.angle q2 1), 1) hp2'
        (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2, Ls, hp2, ⟨u_sec, hu⟩⟩) ≠ 0)
    (hP_an : f1ZIsAnalytic 0 U_t_all P_ij) (hP_unit : f1FirstUnitClass U_t_all P_ij)
    (hχ_maps : ∀ u ∈ V_t1, χ u ∈ V_s0 ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1))
        (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (u 0, u 1)))
    (hVs0_dsrc1 : h1SymbolCone V_s0 ⊆ opCompModDsrcV2 O1 O2 c1.affHom i j)
    (hF_prop_vi : opModEqOn (h1SymbolCone V_t1) (c2.FMod i j (O1.tauMod 0 i R2.P.i u_sec))
      (opModSmul c_sc (O2.modAct (c1.affHom.base 0) j P_ij (c1.FMod i j (O1.tauMod 0 i R2.P.i u_sec)))))
    (hUt0_o : IsOpen U_t0_ov) (hUt0_c : f1IsConic U_t0_ov)
    (hUt0_sub_all : U_t0_ov ⊆ U_t_all)
    (hUt0_sub_dov2 : U_t0_ov ⊆ opCompDov O1 O2 c2.affHom i R2.P.i j R2.P.j)
    (hUt1_o : IsOpen U_t1_all) (hUt1_c : f1IsConic U_t1_all)
    (hUt1_sub_dov1 : U_t1_all ⊆ opCompDov O1 O2 c1.affHom R1.P.i i R1.P.j j)
    (hUt1_sub_O3_2 : U_t1_all ⊆ O2.O3Op R1.P.j j R2.P.j)
    (hUt1_symp : Set.MapsTo (f1ContactSymplect (O2.phiY R1.P.j j) (O2.cY R1.P.j j)) U_t1_all U_t0_ov)
    (hUt1_sub_dtgt1 : U_t1_all ⊆ opCompDtgt O1 O2 c1.affHom R1.P.i R1.P.j)
    (hUt1_phase : Set.MapsTo (opCompPhaseMap O1 c1.affHom R1.P.i R1.P.j) U_t1_all (O1.O3Op R1.P.i i R2.P.i))
    (hBs2'_o : IsOpen B_s2') (hp2_Bs2' : R2.P.angle q2 ∈ B_s2') (hBs2'_sub_Bs2 : B_s2' ⊆ B_s2)
    (hBt2'_o : IsOpen B_t2') (hq2_Bt2' : q2 ∈ B_t2') (hBt2'_sub_Bt2 : B_t2' ⊆ B_t2)
    (hMap2' : Set.MapsTo R2.P.angle B_t2' B_s2') (hMapInv2' : Set.MapsTo R2.P.angleInv B_s2' B_t2')
    (hBs0_o : IsOpen B_s0) (hBs0_sub_Vs0 : B_s0 ⊆ V_s0)
    (hBt0_o : IsOpen B_t0) (hBt0_sub_Vt1 : B_t0 ⊆ V_t1)
    (hBt0_χ_s2 : ∀ u ∈ B_t0,
      (![(p1p1Coord (O1.modPatch i) (O1.modPatch R2.P.i) (χ u 0, χ u 1)).1,
         (p1p1Coord (O1.modPatch i) (O1.modPatch R2.P.i) (χ u 0, χ u 1)).2] : H3ModQ) ∈ B_s2')
    (hBs1'_o : IsOpen B_s1') (hp1_Bs1' : R1.P.angle q1 ∈ B_s1')
    (hBs1'_sub_R1 : B_s1' ⊆ R1.P.source ∩ Cs.V R1.s)
    (hBs1'_dom3 : h1SymbolCone B_s1' ⊆ opModDom3 O1 0 R1.P.i i R2.P.i)
    (hBt1_o : IsOpen B_t1) (hq1_Bt1 : q1 ∈ B_t1) (hBt1_sub_R1 : B_t1 ⊆ R1.window)
    (hBt1_dom3 : h1SymbolCone B_t1 ⊆ opModDom3 O2 (c1.affHom.base 0) R1.P.j j R2.P.j)
    (hMap1' : Set.MapsTo R1.P.angle B_t1 B_s1') (hMapInv1' : Set.MapsTo R1.P.angleInv B_s1' B_t1)
    (hBt1_ang_s0 : ∀ u ∈ B_t1,
      (![(p1p1Coord (O1.modPatch R1.P.i) (O1.modPatch i) (R1.P.angle u 0, R1.P.angle u 1)).1,
         (p1p1Coord (O1.modPatch R1.P.i) (O1.modPatch i) (R1.P.angle u 0, R1.P.angle u 1)).2] : H3ModQ) ∈ B_s0)
    (hLs2' : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2'))
    (hLt2' : OpModDomLiftsInto O2 (c2.affHom.base 0) R2.P.j Ut2 (h1SymbolCone B_t2'))
    (hLt0 : OpModDomLiftsInto O2 (c1.affHom.base 0) j U_t0_ov (h1SymbolCone B_t0))
    (hLs1 : OpModDomLiftsInto O1 0 R1.P.i (O1.O3Op R1.P.i i R2.P.i) (h1SymbolCone B_s1'))
    (hLt1 : OpModDomLiftsInto O2 (c1.affHom.base 0) R1.P.j U_t1_all (h1SymbolCone B_t1))
    (hOv_s02 : OpModOvPair O1 0 i R2.P.i (h1SymbolCone B_s2') (h1SymbolCone B_s0))
    (hOv_s10 : OpModOvPair O1 0 R1.P.i i (h1SymbolCone B_s0) (h1SymbolCone B_s1'))
    (hOv_s12 : OpModOvPair O1 0 R1.P.i R2.P.i (h1SymbolCone B_s2') (h1SymbolCone B_s1'))
    (hOv_t02 : OpModOvPair O2 (c1.affHom.base 0) j R2.P.j (h1SymbolCone B_t2') (h1SymbolCone B_t0))
    (hOv_t10 : OpModOvPair O2 (c1.affHom.base 0) R1.P.j j (h1SymbolCone B_t0) (h1SymbolCone B_t1))
    (hOv_t12 : OpModOvPair O2 (c1.affHom.base 0) R1.P.j R2.P.j (h1SymbolCone B_t2') (h1SymbolCone B_t1))
    (hPair2_2 : OpCompModPair O1 O2 c2.affHom R2.P.i R2.P.j (h1SymbolCone B_s2') (h1SymbolCone B_t2'))
    (hPair1_1 : OpCompModPair O1 O2 c1.affHom R1.P.i R1.P.j (h1SymbolCone B_s1') (h1SymbolCone B_t1))
    (hPair1_0 : OpCompModPair O1 O2 c1.affHom i j (h1SymbolCone B_s0) (h1SymbolCone B_t0))
    (hPair2_0 : OpCompModPair O1 O2 c2.affHom i j (h1SymbolCone B_s0) (h1SymbolCone B_t0)) :
    c_sc = 1 := by
  let x2 := c1.affHom.base 0
  let i1 := R1.P.i; let j1 := R1.P.j
  let i2 := R2.P.i; let j2 := R2.P.j
  let σ0 := O1.modPatch i
  let σ1 := O1.modPatch i1; let τ1 := O2.modPatch j1
  let σ2 := O1.modPatch i2; let τ2 := O2.modPatch j2
  let p1_2 : ℂ × ℂ := (R1.P.angle q1 0, R1.P.angle q1 1)
  let p2_2 : ℂ × ℂ := (R2.P.angle q2 0, R2.P.angle q2 1)
  let v_i : OpModSec := O1.tauMod 0 i i2 u_sec
  let y1 := atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p1_2) i1
  let y2 := atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 p2_2) i2
  let y1' := atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  obtain ⟨W1_mod, hW1_mod_m, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_m)
  have hMod2 : OpIsLocallyStandardModuleAtV2 O2 x2 := hc1.2.1
  have hMod1_o := hMod1; have hMod2_o := hMod2
  rcases hMod1_o with ⟨_, hMod1_dom, _, _, _, hMod1_an, _, _, _, _, _, _, _, _, hMod1_tau,
    _, _, _, hMod1_coc3, _, hMod1_sky, hMod1_skyCoc⟩
  rcases hMod2_o with ⟨_, hMod2_dom, _, _, hMod2_c, hMod2_an, _, _, _, _, _, _, _, _, hMod2_tau,
    _, hMod2_tauInt, _, hMod2_coc3, _, hMod2_sky, hMod2_skyCoc⟩
  obtain ⟨W_aff, hW_aff_nbhd, _, hW_aff_maps, hW_aff_unit⟩ := hEq.1.2
  have hc1_o := hc1; have hc2_o := hc2
  rcases hc1_o with ⟨hArr1, _, hQ1_Vsrc1, _, hkOp1, hTOp1, _, hFMod1, hDesc1, ⟨_, hhF1⟩, _⟩
  rcases hc2_o with ⟨hArr2, _, hQ1_Vsrc2, _, _, hTOp2, _, hFMod2, hDesc2, _, _⟩
  have hhF1_0 := hhF1.self_of_nhds
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hR1_ang := R1.P.spec.2.2.2.2.2.2.2.1
  have hC_s12 := h4rf_p1p1Coord_of_same hSame_s12
  have hC_t12 := h4rf_p1p1Coord_of_same hSame_t12
  have hcone_c : ∀ V : Set H3ModQ, ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
    fun _ _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  have hu'_an : opModIsAnalytic 0 (h1SymbolCone B_s2') u_sec :=
    h4rf_opModIsAnalytic_mono (h4rf_isOpen_h1SymbolCone hBs2'_o) (hcone_c B_s2')
      (show h1SymbolCone B_s2' ⊆ h1SymbolCone B_s2 from fun p hp => ⟨hBs2'_sub_Bs2 hp.1, hp.2⟩) hu_an
  have hv_an : opModIsAnalytic 0 (h1SymbolCone B_s0) v_i :=
    (hMod1_tau i i2 _ _ hOv_s02).2.2.2 0 u_sec hu'_an
  have hTau10_v_an : opModIsAnalytic 0 (h1SymbolCone B_s1') (O1.tauMod 0 i1 i v_i) :=
    (hMod1_tau i1 i _ _ hOv_s10).2.2.2 0 v_i hv_an
  have hTau12_u_an : opModIsAnalytic 0 (h1SymbolCone B_s1') (O1.tauMod 0 i1 i2 u_sec) :=
    (hMod1_tau i1 i2 _ _ hOv_s12).2.2.2 0 u_sec hu'_an
  have hF2_u_an : opModIsAnalytic 0 (h1SymbolCone B_t2') (c2.FMod i2 j2 u_sec) :=
    ((hFMod2 i2 j2).1 _ _ hPair2_2).2.2.2 0 u_sec hu'_an
  have hF1_v_an : opModIsAnalytic 0 (h1SymbolCone B_t0) (c1.FMod i j v_i) :=
    ((hFMod1 i j).1 _ _ hPair1_0).2.2.2 0 v_i hv_an
  have hF2_v_an : opModIsAnalytic 0 (h1SymbolCone B_t0) (c2.FMod i j v_i) :=
    ((hFMod2 i j).1 _ _ hPair2_0).2.2.2 0 v_i hv_an
  have hF1_tau10_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (c1.FMod i1 j1 (O1.tauMod 0 i1 i v_i)) :=
    ((hFMod1 i1 j1).1 _ _ hPair1_1).2.2.2 0 _ hTau10_v_an
  have hF1_tau12_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (c1.FMod i1 j1 (O1.tauMod 0 i1 i2 u_sec)) :=
    ((hFMod1 i1 j1).1 _ _ hPair1_1).2.2.2 0 _ hTau12_u_an
  have hTau2_10_F2v_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1 j (c2.FMod i j v_i)) :=
    (hMod2_tau j1 j _ _ hOv_t10).2.2.2 0 _ hF2_v_an
  have hTau2_10_F1v_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1 j (c1.FMod i j v_i)) :=
    (hMod2_tau j1 j _ _ hOv_t10).2.2.2 0 _ hF1_v_an
  have hTau2_02_F2u_an : opModIsAnalytic 0 (h1SymbolCone B_t0) (O2.tauMod x2 j j2 (c2.FMod i2 j2 u_sec)) :=
    (hMod2_tau j j2 _ _ hOv_t02).2.2.2 0 _ hF2_u_an
  have hTau2_12_F2u_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1 j2 (c2.FMod i2 j2 u_sec)) :=
    (hMod2_tau j1 j2 _ _ hOv_t12).2.2.2 0 _ hF2_u_an
  have hP_t0_an : f1ZIsAnalytic 0 U_t0_ov P_ij :=
    h4rf_f1ZIsAnalytic_mono hUt0_o hUt0_c hUt0_sub_all hP_an
  have hP_t0_u : f1FirstUnitClass U_t0_ov P_ij := h4rf_f1FirstUnitClass_mono hUt0_sub_all hP_unit
  have hT2_t0_an : f1ZIsAnalytic 0 U_t0_ov (c2.TOp i i2 j j2) :=
    h4rf_f1ZIsAnalytic_mono hUt0_o hUt0_c hUt0_sub_dov2 (hTOp2 i i2 j j2).1
  have hT2_t0_u : f1FirstUnitClass U_t0_ov (c2.TOp i i2 j j2) :=
    h4rf_f1FirstUnitClass_mono hUt0_sub_dov2 (hTOp2 i i2 j j2).2.1
  have hT1_t1_an : f1ZIsAnalytic 0 U_t1_all (c1.TOp i1 i j1 j) :=
    h4rf_f1ZIsAnalytic_mono hUt1_o hUt1_c hUt1_sub_dov1 (hTOp1 i1 i j1 j).1
  have hT1_t1_u : f1FirstUnitClass U_t1_all (c1.TOp i1 i j1 j) :=
    h4rf_f1FirstUnitClass_mono hUt1_sub_dov1 (hTOp1 i1 i j1 j).2.1
  have hCOp2_t1_an : f1ZIsAnalytic 0 U_t1_all (O2.COp j1 j j2) :=
    h4rf_f1ZIsAnalytic_mono hUt1_o hUt1_c hUt1_sub_O3_2 (hO2.1.2.2.2.2.2.2.2.1 j1 j j2).1
  have hCOp2_t1_u : f1FirstUnitClass U_t1_all (O2.COp j1 j j2) :=
    h4rf_f1FirstUnitClass_mono hUt1_sub_O3_2 (hO2.1.2.2.2.2.2.2.2.1 j1 j j2).2.1
  have hloc_phi2_10 := hO2.2.1 j1 j U_t0_ov U_t1_all hUt0_o hUt0_c hLt0.2.2.1
    hUt1_o hUt1_c (fun _ h => (hUt1_sub_dov1 h).1) hUt1_symp
  have hphiP_an : f1ZIsAnalytic 0 U_t1_all (O2.phiOp j1 j P_ij) := (hloc_phi2_10.2.2.2.2.1 0 P_ij hP_t0_an).1
  have hphiP_u : f1FirstUnitClass U_t1_all (O2.phiOp j1 j P_ij) :=
    h4rf_f1FirstUnitClass_localOp hloc_phi2_10 hUt1_symp hP_t0_an hP_t0_u
  have hphiT2_an : f1ZIsAnalytic 0 U_t1_all (O2.phiOp j1 j (c2.TOp i i2 j j2)) :=
    (hloc_phi2_10.2.2.2.2.1 0 _ hT2_t0_an).1
  have hphiT2_u : f1FirstUnitClass U_t1_all (O2.phiOp j1 j (c2.TOp i i2 j j2)) :=
    h4rf_f1FirstUnitClass_localOp hloc_phi2_10 hUt1_symp hT2_t0_an hT2_t0_u
  have hloc_k1 := hkOp1 i1 j1 (O1.O3Op i1 i i2) U_t1_all (hO1.1.2.2.1 i1 i i2).1 (hO1.1.2.2.1 i1 i i2).2.1
    ((hO1.1.2.2.1 i1 i i2).2.2.1.trans (hO1.1.2.1 i1 i).2.2) hUt1_o hUt1_c hUt1_sub_dtgt1 hUt1_phase
  have hk1C_an : f1ZIsAnalytic 0 U_t1_all (c1.kOp i1 j1 (O1.COp i1 i i2)) :=
    (hloc_k1.2.2.2.2.1 0 _ (hO1.1.2.2.2.2.2.2.2.1 i1 i i2).1).1
  have hk1C_u : f1FirstUnitClass U_t1_all (c1.kOp i1 j1 (O1.COp i1 i i2)) :=
    h4rf_f1FirstUnitClass_localOp hloc_k1 hUt1_phase (hO1.1.2.2.2.2.2.2.2.1 i1 i i2).1 (hO1.1.2.2.2.2.2.2.2.1 i1 i i2).2.1
  have hL_step1 : opModEqOn (h1SymbolCone B_t1) (O2.tauMod x2 j1 j (c2.FMod i j v_i))
      (opModSmul c_sc (O2.modAct x2 j1 (O2.phiOp j1 j P_ij) (O2.tauMod x2 j1 j (c1.FMod i j v_i)))) := by
    have hPF1_an : opModIsAnalytic 0 (h1SymbolCone B_t0) (O2.modAct x2 j P_ij (c1.FMod i j v_i)) := by
      simpa using hMod2_an j U_t0_ov (h1SymbolCone B_t0) 0 0 P_ij _ hLt0 hP_t0_an hF1_v_an
    have h1 := (hMod2_tau j1 j _ _ hOv_t10).1 0 _ _ hF2_v_an (h4rf_opModIsAnalytic_smul c_sc hPF1_an)
      (h4rf_opModEqOn_mono (show h1SymbolCone B_t0 ⊆ h1SymbolCone V_t1 from fun p hp => ⟨hBt0_sub_Vt1 hp.1, hp.2⟩) hF_prop_vi)
    have h2 := (hMod2_tau j1 j _ _ hOv_t10).2.2.1 0 c_sc _ hPF1_an
    have h3 := hMod2_tauInt j1 j U_t0_ov U_t1_all _ _ hOv_t10 hLt0 hLt1
      (fun _ h => (hUt1_sub_dov1 h).1) hUt1_symp 0 0 P_ij _ hP_t0_an hF1_v_an
    exact h4rf_opModEqOn_trans h1 (h4rf_opModEqOn_trans h2 fun r pt hpt => by
      simp only [opModSmul]; rw [h3 r pt hpt])
  have hDesc1_eq : opModEqOn (h1SymbolCone B_t1) (c1.FMod i1 j1 (O1.tauMod 0 i1 i v_i))
      (O2.modAct x2 j1 (c1.TOp i1 i j1 j) (O2.tauMod x2 j1 j (c1.FMod i j v_i))) := by
    refine hDesc1 i1 i j1 j (h1SymbolCone B_s0) (h1SymbolCone B_t1)
      ⟨h4rf_isOpen_h1SymbolCone hBs0_o, hcone_c B_s0⟩
      (fun p hp => ⟨hVs0_dsrc1 ⟨hBs0_sub_Vs0 hp.1, hp.2⟩, hOv_s10.2.2.1 hp⟩)
      ⟨h4rf_isOpen_h1SymbolCone hBt1_o, hcone_c B_t1⟩
      (fun p hp => ⟨⟨(hPair1_1.2.2.2.2.2.1 hp).1, (hOv_t10.2.2.2.2.2.1 hp).2.1,
        (hOv_t10.2.2.2.2.2.1 hp).2.2.1, (hOv_t10.2.2.2.2.2.1 hp).2.2.2.2.1,
        (hPair1_0.2.2.2.2.2.1 (hOv_t10.2.2.2.2.2.2 p hp)).1,
        hUt1_sub_dov1 (hLt1.2.2.2.2.2.2 p hp).2⟩,
        hPair1_1.2.2.2.2.2.1 hp, hPair1_0.2.2.2.2.2.1 (hOv_t10.2.2.2.2.2.2 p hp)⟩)
      (fun pt' hpt' qs hm => by
        have hqs := h4rf_sky_preimage_unique hAt1 hAt2 hSky1 hArr1.2.2.2.2.2.2.2.1 hbij1 hm
          (hR1_ang _ (R1.in_parent (hBt1_sub_R1 hpt'.1))).2.2
        rw [hqs]; exact ⟨hBt1_ang_s0 _ hpt'.1, hpt'.2⟩)
      0 v_i hv_an
  have hO1_coc_eq : opModEqOn (h1SymbolCone B_s1') (O1.tauMod 0 i1 i v_i)
      (O1.modAct 0 i1 (O1.COp i1 i i2) (O1.tauMod 0 i1 i2 u_sec)) :=
    hMod1_coc3 i1 i i2 (h1SymbolCone B_s2') (h1SymbolCone B_s1')
      ⟨h4rf_isOpen_h1SymbolCone hBs2'_o, hcone_c B_s2'⟩ (fun p hp => ⟨hOv_s02.2.2.1 hp, hOv_s12.2.2.1 hp⟩)
      ⟨h4rf_isOpen_h1SymbolCone hBs1'_o, hcone_c B_s1'⟩ hBs1'_dom3 hOv_s12.2.2.2.2.2.2 0 u_sec hu'_an
  have hF1_coc_eq : opModEqOn (h1SymbolCone B_t1) (c1.FMod i1 j1 (O1.tauMod 0 i1 i v_i))
      (O2.modAct x2 j1 (c1.kOp i1 j1 (O1.COp i1 i i2)) (c1.FMod i1 j1 (O1.tauMod 0 i1 i2 u_sec))) := by
    have hCOp1_tau_an : opModIsAnalytic 0 (h1SymbolCone B_s1') (O1.modAct 0 i1 (O1.COp i1 i i2) (O1.tauMod 0 i1 i2 u_sec)) := by
      simpa using hMod1_an i1 (O1.O3Op i1 i i2) (h1SymbolCone B_s1') 0 0 _ _ hLs1 (hO1.1.2.2.2.2.2.2.2.1 i1 i i2).1 hTau12_u_an
    exact h4rf_opModEqOn_trans
      (((hFMod1 i1 j1).1 _ _ hPair1_1).1 0 _ _ hTau10_v_an hCOp1_tau_an hO1_coc_eq)
      ((hFMod1 i1 j1).2.2 (O1.O3Op i1 i i2) U_t1_all _ _ hPair1_1 hLs1 hLt1
        hUt1_sub_dtgt1 hUt1_phase 0 0 _ _ (hO1.1.2.2.2.2.2.2.2.1 i1 i i2).1 hTau12_u_an)
  have hDesc2_eq : opModEqOn (h1SymbolCone B_t0) (c2.FMod i j v_i)
      (O2.modAct x2 j (c2.TOp i i2 j j2) (O2.tauMod x2 j j2 (c2.FMod i2 j2 u_sec))) := by
    have hD2 : opModEqOn (h1SymbolCone B_t0) (c2.FMod i j (O1.tauMod 0 i i2 u_sec))
        (O2.modAct (c2.affHom.base 0) j (c2.TOp i i2 j j2)
          (O2.tauMod (c2.affHom.base 0) j j2 (c2.FMod i2 j2 u_sec))) :=
      hDesc2 i i2 j j2 (h1SymbolCone B_s2') (h1SymbolCone B_t0)
        ⟨h4rf_isOpen_h1SymbolCone hBs2'_o, hcone_c B_s2'⟩
        (fun p hp => ⟨hPair2_2.2.2.1 hp, hOv_s02.2.2.1 hp⟩)
        ⟨h4rf_isOpen_h1SymbolCone hBt0_o, hcone_c B_t0⟩
        (fun p hp => ⟨⟨(hPair2_0.2.2.2.2.2.1 hp).1, (hOv_t02.2.2.2.2.2.1 hp).2.1,
          (hOv_t02.2.2.2.2.2.1 hp).2.2.1, by simpa [x2, hbase0] using (hOv_t02.2.2.2.2.2.1 hp).2.2.2.2.1,
          (hPair2_2.2.2.2.2.2.1 (hOv_t02.2.2.2.2.2.2 p hp)).1,
          by simpa [x2, hbase0] using hUt0_sub_dov2 (hLt0.2.2.2.2.2.2 p hp).2⟩,
          hPair2_0.2.2.2.2.2.1 hp, hPair2_2.2.2.2.2.2.1 (hOv_t02.2.2.2.2.2.2 p hp)⟩)
        (fun pt' hpt' qs hm => by
          have hm1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
              (O1.Q 0 σ0.1 σ0.2 qs) (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) :=
            (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ0.1, σ0.2, qs, rfl⟩)).mpr
              (by dsimp only [opToCalibratedAffine]; simpa [x2, hbase0] using hm)
          have hqs := h4rf_sky_preimage_unique hAt1 hAt2 hSky1 hArr1.2.2.2.2.2.2.2.1 hbij1 hm1
            (hχ_maps _ (hBt0_sub_Vt1 hpt'.1)).2
          rw [hqs]; exact ⟨hBt0_χ_s2 _ hpt'.1, hpt'.2⟩)
        0 u_sec hu'_an
    rw [← hbase0] at hD2
    exact hD2
  have hR_step : opModEqOn (h1SymbolCone B_t1) (O2.tauMod x2 j1 j (c2.FMod i j v_i))
      (O2.modAct x2 j1 (O2.phiOp j1 j (c2.TOp i i2 j j2))
        (O2.modAct x2 j1 (O2.COp j1 j j2) (O2.tauMod x2 j1 j2 (c2.FMod i2 j2 u_sec)))) := by
    have hT2_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t0)
        (O2.modAct x2 j (c2.TOp i i2 j j2) (O2.tauMod x2 j j2 (c2.FMod i2 j2 u_sec))) := by
      simpa using hMod2_an j U_t0_ov (h1SymbolCone B_t0) 0 0 _ _ hLt0 hT2_t0_an hTau2_02_F2u_an
    have h1 := (hMod2_tau j1 j _ _ hOv_t10).1 0 _ _ hF2_v_an hT2_tau_an hDesc2_eq
    have h2 := hMod2_tauInt j1 j U_t0_ov U_t1_all _ _ hOv_t10 hLt0 hLt1
      (fun _ h => (hUt1_sub_dov1 h).1) hUt1_symp 0 0 _ _ hT2_t0_an hTau2_02_F2u_an
    have h3 := hMod2_coc3 j1 j j2 (h1SymbolCone B_t2') (h1SymbolCone B_t1)
      ⟨h4rf_isOpen_h1SymbolCone hBt2'_o, hcone_c B_t2'⟩ (fun p hp => ⟨hOv_t02.2.2.1 hp, hOv_t12.2.2.1 hp⟩)
      ⟨h4rf_isOpen_h1SymbolCone hBt1_o, hcone_c B_t1⟩ hBt1_dom3 hOv_t12.2.2.2.2.2.2 0 _ hF2_u_an
    have hTau_02_10_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1 j (O2.tauMod x2 j j2 (c2.FMod i2 j2 u_sec))) :=
      (hMod2_tau j1 j _ _ hOv_t10).2.2.2 0 _ hTau2_02_F2u_an
    have hCOp2_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.modAct x2 j1 (O2.COp j1 j j2) (O2.tauMod x2 j1 j2 (c2.FMod i2 j2 u_sec))) := by
      simpa using hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ hLt1 hCOp2_t1_an hTau2_12_F2u_an
    have h4 := hMod2_c j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ _ _ hLt1 hphiT2_an hphiT2_an
      hTau_02_10_an hCOp2_tau_an (h4rf_f1ZEqOn_refl _ _) h3
    exact h4rf_opModEqOn_trans h1 (h4rf_opModEqOn_trans h2 h4)
  have hq1_in_Bt1 : ((q1 0, q1 1), (1 : ℂ)) ∈ h1SymbolCone B_t1 := ⟨by simpa [h4rf_fin2_eta] using hq1_Bt1, one_ne_zero⟩
  have hq1_in_Ct1 : ((q1 0, q1 1), (1 : ℂ)) ∈ h1SymbolCone (Ct1.V R1.t) :=
    ⟨R1.in_target (hBt1_sub_R1 hq1_in_Bt1.1), one_ne_zero⟩
  have hp1_in_Bs1' : (p1_2, (1 : ℂ)) ∈ h1SymbolCone B_s1' := ⟨by simpa [p1_2, h4rf_fin2_eta] using hp1_Bs1', one_ne_zero⟩
  have hp1_in_Cs1 : (p1_2, (1 : ℂ)) ∈ h1SymbolCone (Cs.V R1.s) := ⟨(hBs1'_sub_R1 hp1_in_Bs1'.1).2, one_ne_zero⟩
  have hp2_in_Bs2' : (p2_2, (1 : ℂ)) ∈ h1SymbolCone B_s2' := ⟨by simpa [p2_2, h4rf_fin2_eta] using hp2_Bs2', one_ne_zero⟩
  have hp2_in_Cs2 : (p2_2, (1 : ℂ)) ∈ h1SymbolCone (Cs.V R2.s) := ⟨(hBs2_sub (hBs2'_sub_Bs2 hp2_in_Bs2'.1)).2, one_ne_zero⟩
  have hq2_in_Bt2' : ((q2 0, q2 1), (1 : ℂ)) ∈ h1SymbolCone B_t2' := ⟨by simpa [h4rf_fin2_eta] using hq2_Bt2', one_ne_zero⟩
  have hq2_in_Ct2 : ((q2 0, q2 1), (1 : ℂ)) ∈ h1SymbolCone (Ct2.V R2.t) := ⟨R2.in_target (hBt2_sub (hBt2'_sub_Bt2 hq2_in_Bt2'.1)), one_ne_zero⟩
  have hphiP_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (O2.phiOp j1 j P_ij) (O2.tauMod x2 j1 j (c1.FMod i j v_i))) := by
    simpa using hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ hLt1 hphiP_an hTau2_10_F1v_an
  have hT1_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (c1.TOp i1 i j1 j) (O2.tauMod x2 j1 j (c1.FMod i j v_i))) := by
    simpa using hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ hLt1 hT1_t1_an hTau2_10_F1v_an
  have hk1C_F1_an : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (c1.kOp i1 j1 (O1.COp i1 i i2)) (c1.FMod i1 j1 (O1.tauMod 0 i1 i2 u_sec))) := by
    simpa using hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ hLt1 hk1C_an hF1_tau12_an
  have hCOp2_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (O2.COp j1 j j2) (O2.tauMod x2 j1 j2 (c2.FMod i2 j2 u_sec))) := by
    simpa using hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ hLt1 hCOp2_t1_an hTau2_12_F2u_an
  have hphiT2_COp2_an : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (O2.phiOp j1 j (c2.TOp i i2 j j2))
        (O2.modAct x2 j1 (O2.COp j1 j j2) (O2.tauMod x2 j1 j2 (c2.FMod i2 j2 u_sec)))) := by
    simpa using hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 _ _ hLt1 hphiT2_an hCOp2_tau_an
  have hAng_L :
      h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), 1) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨O2.tauMod x2 j1 j (c2.FMod i j v_i), hTau2_10_F2v_an⟩⟩) =
      c_sc * h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), 1) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 u_sec), hF1_tau12_an⟩⟩) := by
    have hg1 := h4rf_germ_restrict_eq O2 x2 j1 hLt1 hLt1 hq1_in_Bt1 hq1_in_Bt1 Subset.rfl Subset.rfl
      ⟨_, hTau2_10_F2v_an⟩ ⟨_, h4rf_opModIsAnalytic_smul c_sc hphiP_tau_an⟩ hL_step1
    have hg2 := h4rf_germ_unit_invariant O2 x2 j1 U_t1_all (h1SymbolCone B_t1) _ hLt1 hq1_in_Bt1
      (O2.phiOp j1 j P_ij) hphiP_an hphiP_u ⟨_, hTau2_10_F1v_an⟩ hphiP_tau_an
    have hg3 := (h4rf_germ_unit_invariant O2 x2 j1 U_t1_all (h1SymbolCone B_t1) _ hLt1 hq1_in_Bt1
      (c1.TOp i1 i j1 j) hT1_t1_an hT1_t1_u ⟨_, hTau2_10_F1v_an⟩ hT1_tau_an).symm
    have hg4 := (h4rf_germ_restrict_eq O2 x2 j1 hLt1 hLt1 hq1_in_Bt1 hq1_in_Bt1 Subset.rfl Subset.rfl
      ⟨_, hF1_tau10_an⟩ ⟨_, hT1_tau_an⟩ hDesc1_eq).symm
    have hg5 := h4rf_germ_restrict_eq O2 x2 j1 hLt1 hLt1 hq1_in_Bt1 hq1_in_Bt1 Subset.rfl Subset.rfl
      ⟨_, hF1_tau10_an⟩ ⟨_, hk1C_F1_an⟩ hF1_coc_eq
    have hg6 := h4rf_germ_unit_invariant O2 x2 j1 U_t1_all (h1SymbolCone B_t1) _ hLt1 hq1_in_Bt1
      (c1.kOp i1 j1 (O1.COp i1 i i2)) hk1C_an hk1C_u ⟨_, hF1_tau12_an⟩ hk1C_F1_an
    rw [hg1]
    rw [h4rf_ct1_ang_smul hStdT R1.target_base R1.target_index hBt1_o (fun _ h => R1.in_target (hBt1_sub_R1 h))
      hLt1 hq1_in_Bt1 hq1_in_Ct1 c_sc _ hphiP_tau_an]
    rw [hg2.trans (hg3.trans (hg4.trans (hg5.trans hg6)))]
  have hAng_R :
      h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), 1) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨O2.tauMod x2 j1 j (c2.FMod i j v_i), hTau2_10_F2v_an⟩⟩) =
      h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), 1) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨O2.tauMod x2 j1 j2 (c2.FMod i2 j2 u_sec), hTau2_12_F2u_an⟩⟩) := by
    have hg1 := h4rf_germ_restrict_eq O2 x2 j1 hLt1 hLt1 hq1_in_Bt1 hq1_in_Bt1 Subset.rfl Subset.rfl
      ⟨_, hTau2_10_F2v_an⟩ ⟨_, hphiT2_COp2_an⟩ hR_step
    have hg2 := h4rf_germ_unit_invariant O2 x2 j1 U_t1_all (h1SymbolCone B_t1) _ hLt1 hq1_in_Bt1
      (O2.phiOp j1 j (c2.TOp i i2 j j2)) hphiT2_an hphiT2_u ⟨_, hCOp2_tau_an⟩ hphiT2_COp2_an
    have hg3 := h4rf_germ_unit_invariant O2 x2 j1 U_t1_all (h1SymbolCone B_t1) _ hLt1 hq1_in_Bt1
      (O2.COp j1 j j2) hCOp2_t1_an hCOp2_t1_u ⟨_, hTau2_12_F2u_an⟩ hCOp2_tau_an
    rw [hg1.trans (hg2.trans hg3)]
  let Is1 : F1ConeCoverIdx := (σ1, false); let It1 : F1ConeCoverIdx := (τ1, false)
  let zs1 := f1SkyConeChartInv σ1 (p1_2.1, p1_2.2, 1); let zt1 := f1SkyConeChartInv τ1 (q1 0, q1 1, 1)
  let Is2 : F1ConeCoverIdx := (σ2, false); let It2 : F1ConeCoverIdx := (τ2, false)
  let zs2 := f1SkyConeChartInv σ2 (p2_2.1, p2_2.2, 1); let zt2 := f1SkyConeChartInv τ2 (q2 0, q2 1, 1)
  have h1s : (1 : ℂ) ∈ f1SlitPlane false := by simp [f1SlitPlane]
  have hzs1 := h4rf_slit_pt_mem_gen σ1 false p1_2 one_ne_zero h1s
  have hzt1 := h4rf_slit_pt_mem_gen τ1 false (q1 0, q1 1) one_ne_zero h1s
  have hzs2 := h4rf_slit_pt_mem_gen σ2 false p2_2 one_ne_zero h1s
  have hzt2 := h4rf_slit_pt_mem_gen τ2 false (q2 0, q2 1) one_ne_zero h1s
  have hps1 : h1RootOpMarkV1 Is1 zs1 = (p1_2, 1) := h4rf_root_mark_slit_pt_gen σ1 false p1_2 one_ne_zero
  have hpt1 : h1RootOpMarkV1 It1 zt1 = ((q1 0, q1 1), 1) := h4rf_root_mark_slit_pt_gen τ1 false (q1 0, q1 1) one_ne_zero
  have hps2 : h1RootOpMarkV1 Is2 zs2 = (p2_2, 1) := h4rf_root_mark_slit_pt_gen σ2 false p2_2 one_ne_zero
  have hpt2 : h1RootOpMarkV1 It2 zt2 = ((q2 0, q2 1), 1) := h4rf_root_mark_slit_pt_gen τ2 false (q2 0, q2 1) one_ne_zero
  obtain ⟨hf1_r, hR1_sl, _⟩ := hR1_slit.2 q1 hq1_mem B_s1' B_t1 hBs1'_o
    hBs1'_sub_R1 hBt1_o hBt1_sub_R1 hMap1' hMapInv1'
    (O1.O3Op i1 i i2) U_t1_all hLs1 hLt1 Is1 It1 zs1 zt1 hzs1 hzt1
    (by simp [hps1, p1_2]) (by simp [hpt1]) (by simpa [hps1] using hp1_in_Bs1') (by simpa [hpt1] using hq1_in_Bt1)
    ⟨O1.tauMod 0 i1 i2 u_sec, hTau12_u_an⟩
  obtain ⟨hf2_r, hR2_sl, _⟩ := hR2_slit.2 q2 hq2_mem B_s2' B_t2' hBs2'_o
    (hBs2'_sub_Bs2.trans hBs2_sub) hBt2'_o (hBt2'_sub_Bt2.trans hBt2_sub) hMap2' hMapInv2'
    Us2 Ut2 hLs2' hLt2' Is2 It2 zs2 zt2 hzs2 hzt2
    (by simp [hps2, p2_2]) (by simp [hpt2]) (by simpa [hps2] using hp2_in_Bs2') (by simpa [hpt2] using hq2_in_Bt2')
    ⟨u_sec, hu'_an⟩
  have hR1_ang_eq :
      h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), 1) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 u_sec), hF1_tau12_an⟩⟩) =
      ((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
        h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (p1_2, 1) hp1_in_Cs1
          (R1.source_index ▸ Quot.mk _ ⟨O1.O3Op i1 i i2, h1SymbolCone B_s1', hLs1, hp1_in_Bs1',
            ⟨O1.tauMod 0 i1 i2 u_sec, hTau12_u_an⟩⟩) := by
    simp only [h1GermSlitReadV1] at hR1_sl
    have hT1 := h4rf_singleLine_angular_eq_pt Ct1 R1.target_base R1.target_index hpt1 hLt1
      (by simpa [hpt1] using hq1_in_Bt1) hq1_in_Bt1
      (by simpa [hpt1] using hq1_in_Ct1) hq1_in_Ct1
      ⟨c1.FMod R1.P.i R1.P.j (O1.tauMod 0 i1 i2 u_sec), hf1_r⟩
      ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 u_sec), hF1_tau12_an⟩ rfl
    have hS1 := h4rf_singleLine_angular_eq_pt Cs R1.source_base R1.source_index hps1 hLs1
      (by simpa [hps1] using hp1_in_Bs1') hp1_in_Bs1'
      (by simpa [hps1] using hp1_in_Cs1) hp1_in_Cs1
      ⟨O1.tauMod 0 i1 i2 u_sec, hTau12_u_an⟩ ⟨O1.tauMod 0 i1 i2 u_sec, hTau12_u_an⟩ rfl
    rw [hT1, hS1] at hR1_sl
    have hνs1 := h4rf_flat_read_ne_zero (Cs.flat_iso 0 ⟨R1.s, R1.source_base⟩) hzs1
    have hνt1 := h4rf_flat_read_ne_zero (Ct1.flat_iso x2 ⟨R1.t, R1.target_base⟩) hzt1
    exact mul_right_cancel₀ (mul_ne_zero hνt1 hνs1) (by linear_combination hR1_sl)
  have hR2_ang_eq :
      h1GermAngularReadV1 (Ct2.line R2.t) (c2.affHom.base 0) R2.target_base ((q2 0, q2 1), 1) hq2_in_Ct2
        (R2.target_index ▸ Quot.mk _ ⟨Ut2, h1SymbolCone B_t2', hLt2', hq2_in_Bt2',
          ⟨c2.FMod i2 j2 u_sec, hF2_u_an⟩⟩) =
      ((O2.coneFrame (c2.affHom.base 0) / O1.coneFrame 0) * R2.contactFactor q2) *
        h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base (p2_2, 1) hp2_in_Cs2
          (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2', hLs2', hp2_in_Bs2', ⟨u_sec, hu'_an⟩⟩) := by
    simp only [h1GermSlitReadV1] at hR2_sl
    have hT2 := h4rf_singleLine_angular_eq_pt Ct2 R2.target_base R2.target_index hpt2 hLt2'
      (by simpa [hpt2] using hq2_in_Bt2') hq2_in_Bt2'
      (by simpa [hpt2] using hq2_in_Ct2) hq2_in_Ct2
      ⟨c2.FMod R2.P.i R2.P.j u_sec, hf2_r⟩ ⟨c2.FMod i2 j2 u_sec, hF2_u_an⟩ rfl
    have hS2 := h4rf_singleLine_angular_eq_pt Cs R2.source_base R2.source_index hps2 hLs2'
      (by simpa [hps2] using hp2_in_Bs2') hp2_in_Bs2'
      (by simpa [hps2] using hp2_in_Cs2) hp2_in_Cs2
      ⟨u_sec, hu'_an⟩ ⟨u_sec, hu'_an⟩ rfl
    rw [hT2, hS2] at hR2_sl
    have hνs2 := h4rf_flat_read_ne_zero (Cs.flat_iso 0 ⟨R2.s, R2.source_base⟩) hzs2
    have hνt2 := h4rf_flat_read_ne_zero (Ct2.flat_iso (c2.affHom.base 0) ⟨R2.t, R2.target_base⟩) hzt2
    exact mul_right_cancel₀ (mul_ne_zero hνt2 hνs2) (by linear_combination hR2_sl)
  have hCs_ang :
      h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (p1_2, 1) hp1_in_Cs1
        (R1.source_index ▸ Quot.mk _ ⟨O1.O3Op i1 i i2, h1SymbolCone B_s1', hLs1, hp1_in_Bs1',
          ⟨O1.tauMod 0 i1 i2 u_sec, hTau12_u_an⟩⟩) =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 *
        h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base (p2_2, 1) hp2_in_Cs2
          (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2', hLs2', hp2_in_Bs2', ⟨u_sec, hu'_an⟩⟩) := by
    have haux : ∀ (a1 a2 : ι) (hS1 : Cs.index R1.s = a1) (hS2 : Cs.index R2.s = a2)
        (hov : OpModOvPair O1 0 a1 a2 (h1SymbolCone B_s2') (h1SymbolCone B_s1'))
        (La : OpModDomLiftsInto O1 0 a1 (O1.O3Op i1 i i2) (h1SymbolCone B_s1'))
        (Lb : OpModDomLiftsInto O1 0 a2 Us2 (h1SymbolCone B_s2'))
        (ht : opModIsAnalytic 0 (h1SymbolCone B_s1') (O1.tauMod 0 a1 a2 u_sec))
        (hpc : p1p1Coord (O1.modPatch a1) (O1.modPatch a2) p1_2 = p2_2),
        h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (p1_2, 1) hp1_in_Cs1
          (hS1 ▸ Quot.mk _ ⟨O1.O3Op i1 i i2, h1SymbolCone B_s1', La, hp1_in_Bs1', ⟨O1.tauMod 0 a1 a2 u_sec, ht⟩⟩) =
        O1.rootTrans a1 a2 0 (O1.modPatch a1).1 (O1.modPatch a1).2 p1_2 *
          h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base (p2_2, 1) hp2_in_Cs2
            (hS2 ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2', Lb, hp2_in_Bs2', ⟨u_sec, hu'_an⟩⟩) := by
      intro a1 a2 hS1 hS2 hov La Lb ht hpc; subst hS1 hS2
      exact Cs.angular R1.s R2.s 0 R1.source_base R2.source_base (O1.O3Op i1 i i2) Us2
        (h1SymbolCone B_s1') (h1SymbolCone B_s2') hov La Lb
        (fun z hz => ⟨(hBs1'_sub_R1 hz.1).2, hz.2⟩) (fun z hz => ⟨(hBs2_sub (hBs2'_sub_Bs2 hz.1)).2, hz.2⟩)
        (p1_2, 1) (p2_2, 1) hpc hp1_in_Bs1' hp2_in_Bs2' hp1_in_Cs1 hp2_in_Cs2 ⟨u_sec, hu'_an⟩ ht
    exact haux i1 i2 R1.source_index R2.source_index hOv_s12 hLs1 hLs2' hTau12_u_an hC_s12.2.2
  have hCt_ang := h4rf_ct2_angular_eq hbase0 hCt R1.t R2.t R1.target_base R2.target_base j1 j2
    R1.target_index R2.target_index U_t1_all Ut2 (h1SymbolCone B_t1) (h1SymbolCone B_t2')
    hOv_t12 hLt1 hLt2' (fun z hz => ⟨R1.in_target (hBt1_sub_R1 hz.1), hz.2⟩)
    (fun z hz => ⟨R2.in_target (hBt2_sub (hBt2'_sub_Bt2 hz.1)), hz.2⟩)
    ((q1 0, q1 1), 1) ((q2 0, q2 1), 1) hC_t12.2.2 hq1_in_Bt1 hq2_in_Bt2' hq1_in_Ct1 hq2_in_Ct2
    ⟨c2.FMod i2 j2 u_sec, hF2_u_an⟩ hTau2_12_F2u_an
  have hSkyCoc1 : O1.cY i1 i2 y1 * O1.skyFrame 0 i1 p1_2 =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 * O1.skyFrame 0 i2 p2_2 := by
    have h1 := hMod1_skyCoc i1 i2 (p1_2, 1) (hOv_s12.2.2.2.2.2.1 hp1_in_Bs1')
    dsimp only at h1
    rw [show p1p1Coord (O1.modPatch i1) (O1.modPatch i2) p1_2 = p2_2 from hC_s12.2.2] at h1
    exact h1
  have hSkyCoc2 : O2.cY j1 j2 y1' * O2.skyFrame x2 j1 (q1 0, q1 1) =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * O2.skyFrame x2 j2 (q2 0, q2 1) := by
    have h1 := hMod2_skyCoc j1 j2 ((q1 0, q1 1), 1) (hOv_t12.2.2.2.2.2.1 hq1_in_Bt1)
    dsimp only at h1
    rw [show p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (q1 0, q1 1) = (q2 0, q2 1) from hC_t12.2.2] at h1
    exact h1
  have hSame_y12 : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) :=
    h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 (h4rf_atlasInChart_same hIn_s1))
      (h4rf_atlasSame_trans hAt1 (hSky1.1 _ _ _ _ _ _ hSame_s12) (h4rf_atlasInChart_same hIn_s2))
  have hfwd1_1 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hIn_t1 hMap1_c1
  have hfwd1_2 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) hIn_t2 hMap2_c1
  have hfwd2_2 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr2.2.2.2.2.2.2.1 hIn_s2 (hQ1_Vsrc2 _ _ _ _ hIn_s2) hIn_t2 hMap2_c2
  have hUnit_eq2 : c2.affHom.unit i2 j2 y2 = c1.affHom.unit i2 j2 y2 := by
    have hu := (hW_aff_unit i2 i2 j2 y2 y2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) (hQ1_Vsrc2 _ _ _ _ hIn_s2)
      (by obtain ⟨r, hr, hrW⟩ := hW_aff_nbhd.2 _ ⟨σ2.1, σ2.2, p2_2, rfl⟩
          exact ⟨r, h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 (h4rf_atlasInChart_same hIn_s2)) hr, hrW⟩)
      (h4rf_atlasSame_refl hAt1 ((hArr1.2.2.2.2.1.1 i2).2 (hQ1_Vsrc1 _ _ _ _ hIn_s2))) hfwd1_2.1 hfwd2_2.1).1
    dsimp only [opToCalibratedAffine] at hu
    rw [hCon1.1.2.1 i2 y2 ((hArr1.2.2.2.2.1.1 i2).2 (hQ1_Vsrc1 _ _ _ _ hIn_s2)), mul_one] at hu; exact hu
  have hUnitCoc12 : c2.affHom.unit i2 j2 y2 * O1.cY i1 i2 y1 = O2.cY j1 j2 y1' * c1.affHom.unit i1 j1 y1 := by
    rw [hUnit_eq2]
    have h := (hArr1.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 (hQ1_Vsrc1 _ _ _ _ hIn_s1)
      (hQ1_Vsrc1 _ _ _ _ hIn_s2) hSame_y12 hfwd1_1.1 hfwd1_2.1).1
    dsimp only [opToCalibratedAffine] at h
    rwa [hfwd1_1.2] at h
  have hu1_ne : c1.affHom.unit i1 j1 y1 ≠ 0 := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hfwd1_1.1).1
  have hu2_ne : c2.affHom.unit i2 j2 y2 ≠ 0 := (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 i2 y2 j2 (hQ1_Vsrc2 _ _ _ _ hIn_s2) hfwd2_2.1).1
  have hSk1_ne : O1.skyFrame 0 i1 p1_2 ≠ 0 := (hMod1_sky i1 (p1_2, 1) ((hMod1_dom i1 p1_2 1).mpr ⟨one_ne_zero, hIn_s1⟩)).2
  have hSk2_ne : O1.skyFrame 0 i2 p2_2 ≠ 0 := (hMod1_sky i2 (p2_2, 1) ((hMod1_dom i2 p2_2 1).mpr ⟨one_ne_zero, hIn_s2⟩)).2
  have hSkt1_ne : O2.skyFrame x2 j1 (q1 0, q1 1) ≠ 0 := (hMod2_sky j1 ((q1 0, q1 1), 1) ((hMod2_dom j1 _ 1).mpr ⟨one_ne_zero, hIn_t1⟩)).2
  have hSkt2_ne : O2.skyFrame x2 j2 (q2 0, q2 1) ≠ 0 := (hMod2_sky j2 ((q2 0, q2 1), 1) ((hMod2_dom j2 _ 1).mpr ⟨one_ne_zero, hIn_t2⟩)).2
  have hc2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hy1'_oy : y1' ∈ O2.OY j1 j2 := by
      have h := (hO2.2.2.2.2.2.1 j1 j2).1 (hOv_t12.2.2.2.2.2.1 hq1_in_Bt1).2.2.2.2.2.1
      rwa [h4rf_f1PhaseToContact_contactToPhase _ one_ne_zero] at h
    exact h4rf_holoLineBundle_ne_zero hAt2 hCon2.1 hy1'_oy
  have hRoot2_ne : O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hSkyCoc2; exact mul_ne_zero hc2_ne hSkt1_ne hSkyCoc2
  have hCF : R1.contactFactor q1 * O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q2 := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, ← hbase0]
    exact h4rf_prop_cocycle_cancel hu1_ne hu2_ne hSk1_ne hSk2_ne hc2_ne hSkyCoc1 hSkyCoc2 hUnitCoc12
  have hGerm_u :
      (Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := i2) (p := (p2_2, 1)))
        ⟨Us2, h1SymbolCone B_s2', hLs2', hp2_in_Bs2', ⟨u_sec, hu'_an⟩⟩ : H1RootGermV1 O1 0 i2 (p2_2, 1)) =
      Quot.mk _ ⟨Us2, h1SymbolCone B_s2, hLs2, ⟨by simpa [p2_2, h4rf_fin2_eta] using hBs2'_sub_Bs2 hp2_Bs2', one_ne_zero⟩,
        ⟨u_sec, hu_an⟩⟩ :=
    (h4rf_germ_restrict_eq O1 0 i2 hLs2 hLs2' _ hp2_in_Bs2' Subset.rfl (fun p hp => ⟨hBs2'_sub_Bs2 hp.1, hp.2⟩)
      ⟨u_sec, hu_an⟩ ⟨u_sec, hu'_an⟩ (h4rf_opModEqOn_refl _ _)).symm
  let S_val : ℂ := h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base (p2_2, 1) hp2_in_Cs2
    (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2', hLs2', hp2_in_Bs2', ⟨u_sec, hu'_an⟩⟩)
  have hS_ne : S_val ≠ 0 := by
    dsimp only [S_val]; rw [hGerm_u]
    exact hu_ne hLs2 hu_an ⟨by simpa [p2_2, h4rf_fin2_eta] using hBs2'_sub_Bs2 hp2_Bs2', one_ne_zero⟩ hp2_in_Cs2
  have hR2_cf_ne : R2.contactFactor q2 ≠ 0 := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, ← hbase0]
    exact div_ne_zero (mul_ne_zero (inv_ne_zero hu2_ne) hSkt2_ne) hSk2_ne
  have hFac_ne : (O2.coneFrame x2 / O1.coneFrame 0) *
      (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q2) * S_val ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hhF1_0.2.1 hhF1_0.1) (mul_ne_zero hRoot2_ne hR2_cf_ne)) hS_ne
  have hEq_fin :
      c_sc * ((O2.coneFrame x2 / O1.coneFrame 0) *
        (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q2) * S_val) =
      1 * ((O2.coneFrame x2 / O1.coneFrame 0) *
        (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q2) * S_val) := by
    have hL_eval := hAng_L.symm.trans hAng_R
    rw [hR1_ang_eq, hCs_ang, hCt_ang, hR2_ang_eq, ← hbase0] at hL_eval
    calc c_sc * ((O2.coneFrame x2 / O1.coneFrame 0) *
            (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q2) * S_val)
        = c_sc * ((O2.coneFrame x2 / O1.coneFrame 0) *
            (R1.contactFactor q1 * O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2) * S_val) := by rw [hCF]
      _ = c_sc * (((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
            (O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 * S_val)) := by ring
      _ = O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
            (((O2.coneFrame x2 / O1.coneFrame 0) * R2.contactFactor q2) * S_val) := hL_eval
      _ = 1 * ((O2.coneFrame x2 / O1.coneFrame 0) *
            (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q2) * S_val) := by ring
  exact mul_right_cancel₀ hFac_ne hEq_fin

private lemma h4rf_c_sc_ut1
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {c1 : OpPhysicalComparison ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (c1.affHom.base 0))
    (hSkyPhase2 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i : κ, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i) t ∈ O2.UOp i) ∧
      (∀ i j : κ, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i →
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i) t ∈ O2.OOp i j) ∧
      (∀ i j k : κ, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i →
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) j →
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i) t ∈ O2.O3Op i j k) ∧
      (∀ i j k l : κ, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i →
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) j →
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) k →
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1 ab2 z) i) t ∈ O2.O4Op i j k l))
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi c1.affHom c1.spin)
    (hQ1_Vsrc1 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : ι),
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) a → atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) a ∈ c1.affHom.Vsrc a)
    (hQ2_Vtgt1 : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (b : κ),
      AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1' ab2' z') b →
      atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1' ab2' z') b ∈ c1.affHom.Vtgt b ∧
      ∀ t' : ℂ, t' ≠ 0 → f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1' ab2' z') b) t' ∈ O2.UOp b)
    {i1 i i2 : ι} {j1 j j2 : κ}
    (hDov1_o : IsOpen (opCompDov O1 O2 c1.affHom i1 i j1 j))
    (hDov1_c : f1IsConic (opCompDov O1 O2 c1.affHom i1 i j1 j))
    {p1_2 q1_2 q0' q2_2 : ℂ × ℂ}
    (hSame_t10 : P1P1Same (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2 (O2.modPatch j).1 (O2.modPatch j).2 q0')
    (hSame_t12 : P1P1Same (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2 (O2.modPatch j2).1 (O2.modPatch j2).2 q2_2)
    (hIn_s1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 p1_2) i1)
    (hIn_t0 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0') j)
    (hIn_t1 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2) j1)
    (hIn_t2 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch j2).1 (O2.modPatch j2).2 q2_2) j2)
    (hMap1_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 p1_2)
      (O2.Q (c1.affHom.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2))
    {U_t0_ov : Set F1PhasePt}
    (hUt0_o : IsOpen U_t0_ov) (hUt0_c : f1IsConic U_t0_ov)
    (hUt0_mem : f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0') j) 1 ∈ U_t0_ov)
    (hU_s1_3_mem : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 p1_2) i1) 1 ∈ O1.O3Op i1 i i2)
    (hDt1_c1_mem : f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2) j1) 1 ∈
      opCompDov O1 O2 c1.affHom i1 i j1 j) :
    ∃ U : Set F1PhasePt, IsOpen U ∧ f1IsConic U ∧
      U ⊆ opCompDov O1 O2 c1.affHom i1 i j1 j ∧ U ⊆ O2.O3Op j1 j j2 ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j)) U U_t0_ov ∧
      U ⊆ opCompDtgt O1 O2 c1.affHom i1 j1 ∧
      Set.MapsTo (opCompPhaseMap O1 c1.affHom i1 j1) U (O1.O3Op i1 i i2) ∧
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2) j1) 1 ∈ U := by
  let x2 := c1.affHom.base 0
  let y1 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 p1_2) i1
  let y1' := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2) j1
  let y0' := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q0') j
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hIn_t_cross : ∀ {a b : Bool} {u : ℂ × ℂ} {a' b' : Bool} {u' : ℂ × ℂ} {k : κ},
      P1P1Same a b u a' b' u' → AtlasInChart O2.OY (O2.Q x2 a' b' u') k →
      AtlasInChart O2.OY (O2.Q x2 a b u) k := fun hs hk =>
    (h4rf_atlasInChart_of_same hAt2 (h4rf_atlasSame_symm hAt2 (hSky2.1 _ _ _ _ _ _ hs)) hk).1
  have hDgood1_cont := h4rf_opComp_cont_and_smul hAt1 hAt2 (fun b => (hO2.2.2.2.2.1 b).1)
    hArr1.2.2.2.2.1.1 hArr1.2.2.2.2.2.2.1 hArr1.2.2.2.2.2.2.2.1 hbij1
    hArr1.2.2.2.2.2.1.1 (fun a b => (hArr1.2.2.2.2.2.2.2.2.2.2.1 a b).1) i1 j1
  let U_t1_good : Set F1PhasePt :=
    {q ∈ opCompDtgt O1 O2 c1.affHom i1 j1 |
      atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) i1 ∈ c1.affHom.Vsrc i1}
  let U_t1_raw : Set F1PhasePt :=
    opCompDov O1 O2 c1.affHom i1 i j1 j ∩ O2.O3Op j1 j j2 ∩
      (f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j)) ⁻¹' U_t0_ov
  have hUt1_raw_o : IsOpen U_t1_raw :=
    ((h4rf_symp_cont hO2 j1 j).mono fun _ h => h.1.1).isOpen_inter_preimage
      (hDov1_o.inter (hO2.1.2.2.1 j1 j j2).1) hUt0_o
  have hUt1_raw_c : f1IsConic U_t1_raw := fun q hq c hc =>
    ⟨⟨hDov1_c q hq.1.1 c hc, (hO2.1.2.2.1 j1 j j2).2.1 q hq.1.2 c hc⟩,
      by change f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j) (q.1, c • q.2) ∈ U_t0_ov
         rw [h4rf_f1ContactSymplect_smul _ _ q hc]; exact hUt0_c _ hq.2 c hc⟩
  have hUt1_raw_mem : f1ContactToPhase y1' 1 ∈ U_t1_raw := by
    have hO3_mem := (hSkyPhase2 (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2 1 one_ne_zero).2.2.1 j1 j j2 hIn_t1
      (hIn_t_cross hSame_t10 hIn_t0) (hIn_t_cross hSame_t12 hIn_t2)
    have hc10_ne : O2.cY j1 j y1' ≠ 0 := by
      have hmem : y1' ∈ O2.OY j1 j := by
        have h1 := (hO2.2.2.2.2.2.1 j1 j).1 hDt1_c1_mem.1
        rwa [h4rf_f1PhaseToContact_contactToPhase y1' one_ne_zero] at h1
      exact h4rf_holoLineBundle_ne_zero hAt2 hCon2.1 hmem
    have hphi_10 : O2.phiY j1 j y1' = y0' :=
      (h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 (h4rf_atlasInChart_same hIn_t1))
        (h4rf_atlasSame_trans hAt2 (hSky2.1 _ _ _ _ _ _ hSame_t10) (h4rf_atlasInChart_same hIn_t0))).2
    refine ⟨⟨hDt1_c1_mem, hO3_mem⟩, ?_⟩
    change f1ContactToPhase (O2.phiY j1 j (f1PhaseToContact (f1ContactToPhase y1' 1)))
        ((O2.cY j1 j (f1PhaseToContact (f1ContactToPhase y1' 1)))⁻¹ * 1) ∈ U_t0_ov
    rw [h4rf_f1PhaseToContact_contactToPhase y1' one_ne_zero, hphi_10]
    have hsc := hUt0_c _ hUt0_mem ((O2.cY j1 j y1')⁻¹) (inv_ne_zero hc10_ne)
    rwa [h4rf_f1ContactToPhase_smul] at hsc
  refine ⟨U_t1_raw ∩ U_t1_good ∩ (opCompPhaseMap O1 c1.affHom i1 j1) ⁻¹' (O1.O3Op i1 i i2), ?_, ?_,
    fun _ h => h.1.1.1.1, fun _ h => h.1.1.1.2, fun _ h => h.1.1.2,
    fun _ h => h.1.2.1, fun _ h => h.2, ?_⟩
  · have hgood_o : IsOpen (U_t1_raw ∩ U_t1_good) := by
      rw [isOpen_iff_mem_nhds]; intro q ⟨hqr, hqg⟩
      have hsec := (hO2.2.2.2.2.1 j1).1 hqg.1.1
      have hp_c := h4rf_continuousOn_f1PhaseToContact.continuousAt (h4rf_isOpen_f1ConicSector.mem_nhds hsec)
      obtain ⟨k1, hk1_ev, hk1_d⟩ := hArr1.2.2.2.2.2.2.2.1.2 (j1, f1PhaseToContact q) hqg.1.2.1
      have hk1_i1 : atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact q)) k1 ∈ O1.OY k1 i1 :=
        (h4rf_atlasInChart_of_same hAt1
          (show AtlasSame O1.OY O1.phiY _ (k1, atlasCoord O1.phiY _ k1) from ⟨hk1_ev.self_of_nhds, rfl⟩)
          hqg.1.2.2.1).1
      have hy_k1 := ContinuousAt.comp (f := f1PhaseToContact) hk1_d.continuousAt hp_c
      have hev_k1 := hp_c.eventually hk1_ev
      have hev_k1i := hy_k1.eventually ((hAt1.2.1 k1 i1).1.mem_nhds hk1_i1)
      have hy_c : ContinuousAt (fun z => atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact z)) i1) q := by
        have heq : (fun z => atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact z)) i1) =ᶠ[𝓝 q]
            (fun z => O1.phiY k1 i1 (atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact z)) k1)) := by
          filter_upwards [hev_k1, hev_k1i] with z h1 h2; exact (hAt1.2.2.2.2.2.2.1 _ k1 i1 _ h1 h2).2.symm
        exact (ContinuousAt.comp (f := fun z => atlasCoord O1.phiY (c1.affHom.fInv (j1, f1PhaseToContact z)) k1)
          ((hAt1.2.2.2.1 k1 i1).differentiableAt ((hAt1.2.1 k1 i1).1.mem_nhds hk1_i1)).continuousAt hy_k1).congr heq.symm
      filter_upwards [hUt1_raw_o.mem_nhds hqr, hy_c.eventually ((hArr1.2.2.2.2.1.1 i1).1.mem_nhds hqg.2)] with z hz1 hz2
      exact ⟨hz1, ⟨⟨(hO2.1.2.1 j1 j).2.2 hz1.1.1.1, hz1.1.1.2.1, hz1.1.1.2.2.2.1,
        (hO1.1.2.1 i1 i).2.2 hz1.1.1.2.2.2.2.2.1⟩, hz2⟩⟩
    exact (hDgood1_cont.1.mono Set.inter_subset_right).isOpen_inter_preimage hgood_o (hO1.1.2.2.1 i1 i i2).1
  · intro q hq c hc
    refine ⟨⟨hUt1_raw_c q hq.1.1 c hc,
      ⟨⟨(hO2.1.1 j1).2 q hq.1.2.1.1 c hc, by simpa [h4rf_f1PhaseToContact_smul _ hc] using hq.1.2.1.2.1,
        by simpa [h4rf_f1PhaseToContact_smul _ hc] using hq.1.2.1.2.2.1,
        by rw [hDgood1_cont.2 q hq.1.2 c hc]; exact (hO1.1.1 i1).2 _ hq.1.2.1.2.2.2 c hc⟩,
       by simpa [h4rf_f1PhaseToContact_smul _ hc] using hq.1.2.2⟩⟩, ?_⟩
    change opCompPhaseMap O1 c1.affHom i1 j1 (q.1, c • q.2) ∈ O1.O3Op i1 i i2
    rw [hDgood1_cont.2 q hq.1.2 c hc]; exact (hO1.1.2.2.1 i1 i i2).2.1 _ hq.2 c hc
  · have hpc1 := h4rf_f1PhaseToContact_contactToPhase y1' one_ne_zero
    have hVtgt1_1 := (hQ2_Vtgt1 (O2.modPatch j1).1 (O2.modPatch j1).2 q1_2 j1 hIn_t1).1
    have hinv1 := h4rf_atlasMapsTo_coord hAt2 hAt1 hArr1.2.2.2.2.2.2.2.1 hIn_t1 hVtgt1_1 hIn_s1 ((hbij1 _ _).mp hMap1_c1)
    have hfwd1 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hIn_t1 hMap1_c1
    have hu1_ne := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hfwd1.1).1
    refine ⟨⟨hUt1_raw_mem, ⟨⟨(hO2.1.2.1 j1 j).2.2 hDt1_c1_mem.1, hDt1_c1_mem.2.1, hDt1_c1_mem.2.2.2.1,
        (hO1.1.2.1 i1 i).2.2 hDt1_c1_mem.2.2.2.2.2.1⟩, by rw [hpc1, hinv1.2]; exact hQ1_Vsrc1 _ _ _ _ hIn_s1⟩⟩, ?_⟩
    change opCompPhaseMap O1 c1.affHom i1 j1 (f1ContactToPhase y1' 1) ∈ O1.O3Op i1 i i2
    dsimp only [opCompPhaseMap]; rw [hpc1, hinv1.2]
    have hsc := (hO1.1.2.2.1 i1 i i2).2.1 _ hU_s1_3_mem (c1.affHom.unit i1 j1 y1) hu1_ne
    rwa [h4rf_f1ContactToPhase_smul] at hsc

private structure H4rfBoxesData
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt}
    (i : ι) (j : κ) (V_s0 V_t1 : Set H3ModQ) (χ : H3ModQ → H3ModQ)
    (R1 : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) Cs Ct1)
    (R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2)
    (q1 q2 : H3ModQ) (Vs1_0 Vt1_0 B_s2 B_t2 : Set H3ModQ)
    (U_t0_ov U_t1_all : Set F1PhasePt) where
  B_s2' : Set H3ModQ
  B_t2' : Set H3ModQ
  B_s0 : Set H3ModQ
  B_t0 : Set H3ModQ
  B_s1' : Set H3ModQ
  B_t1 : Set H3ModQ
  hBs2'_o : IsOpen B_s2'
  hp2_Bs2' : R2.P.angle q2 ∈ B_s2'
  hBs2'_sub_Bs2 : B_s2' ⊆ B_s2
  hBs2'_ov1 : ∀ u ∈ B_s2', ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 R2.P.i R1.P.i
  hBt2'_o : IsOpen B_t2'
  hq2_Bt2' : q2 ∈ B_t2'
  hBt2'_sub_Bt2 : B_t2' ⊆ B_t2
  hBt2'_ov0 : ∀ u ∈ B_t2', ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 (c1.affHom.base 0) R2.P.j j
  hBt2'_ov1 : ∀ u ∈ B_t2', ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 (c1.affHom.base 0) R2.P.j R1.P.j
  hMap2' : Set.MapsTo R2.P.angle B_t2' B_s2'
  hMapInv2' : Set.MapsTo R2.P.angleInv B_s2' B_t2'
  hBs0_o : IsOpen B_s0
  hBs0_sub_Vs0 : B_s0 ⊆ V_s0
  hBs0_ov1 : ∀ u ∈ B_s0, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i R1.P.i
  hBs0_p1p1 : ∀ u ∈ B_s0, (![(p1p1Coord (O1.modPatch i) (O1.modPatch R2.P.i) (u 0, u 1)).1,
    (p1p1Coord (O1.modPatch i) (O1.modPatch R2.P.i) (u 0, u 1)).2] : H3ModQ) ∈ B_s2'
  hBt0_o : IsOpen B_t0
  hBt0_sub_Vt1 : B_t0 ⊆ V_t1
  hBt0_ov2 : ∀ u ∈ B_t0, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 (c1.affHom.base 0) j R2.P.j
  hBt0_ov1 : ∀ u ∈ B_t0, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 (c1.affHom.base 0) j R1.P.j
  hBt0_lift : ∀ u ∈ B_t0, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (u 0, u 1)) j ∧
    f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (u 0, u 1)) j) 1 ∈ U_t0_ov
  hBt0_p1p1 : ∀ u ∈ B_t0, (![(p1p1Coord (O2.modPatch j) (O2.modPatch R2.P.j) (u 0, u 1)).1,
    (p1p1Coord (O2.modPatch j) (O2.modPatch R2.P.j) (u 0, u 1)).2] : H3ModQ) ∈ B_t2'
  hBt0_χ : ∀ u ∈ B_t0, χ u ∈ B_s0
  hBs1'_o : IsOpen B_s1'
  hp1_Bs1' : R1.P.angle q1 ∈ B_s1'
  hBs1'_sub_Vs1 : B_s1' ⊆ Vs1_0
  hBs1'_dom3 : ∀ u ∈ B_s1', ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O1 0 R1.P.i i R2.P.i
  hBs1'_lift : ∀ u ∈ B_s1', AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (u 0, u 1)) R1.P.i ∧
    f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (u 0, u 1)) R1.P.i) 1 ∈ O1.O3Op R1.P.i i R2.P.i
  hBs1'_p0 : ∀ u ∈ B_s1', (![(p1p1Coord (O1.modPatch R1.P.i) (O1.modPatch i) (u 0, u 1)).1,
    (p1p1Coord (O1.modPatch R1.P.i) (O1.modPatch i) (u 0, u 1)).2] : H3ModQ) ∈ B_s0
  hBs1'_p2 : ∀ u ∈ B_s1', (![(p1p1Coord (O1.modPatch R1.P.i) (O1.modPatch R2.P.i) (u 0, u 1)).1,
    (p1p1Coord (O1.modPatch R1.P.i) (O1.modPatch R2.P.i) (u 0, u 1)).2] : H3ModQ) ∈ B_s2'
  hBt1_o : IsOpen B_t1
  hq1_Bt1 : q1 ∈ B_t1
  hBt1_sub_Vt1 : B_t1 ⊆ Vt1_0
  hBt1_dom3 : ∀ u ∈ B_t1, ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O2 (c1.affHom.base 0) R1.P.j j R2.P.j
  hBt1_lift : ∀ u ∈ B_t1, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (u 0, u 1)) R1.P.j ∧
    f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (u 0, u 1)) R1.P.j) 1 ∈ U_t1_all
  hBt1_p0 : ∀ u ∈ B_t1, (![(p1p1Coord (O2.modPatch R1.P.j) (O2.modPatch j) (u 0, u 1)).1,
    (p1p1Coord (O2.modPatch R1.P.j) (O2.modPatch j) (u 0, u 1)).2] : H3ModQ) ∈ B_t0
  hBt1_p2 : ∀ u ∈ B_t1, (![(p1p1Coord (O2.modPatch R1.P.j) (O2.modPatch R2.P.j) (u 0, u 1)).1,
    (p1p1Coord (O2.modPatch R1.P.j) (O2.modPatch R2.P.j) (u 0, u 1)).2] : H3ModQ) ∈ B_t2'
  hMap1' : Set.MapsTo R1.P.angle B_t1 B_s1'
  hMapInv1' : Set.MapsTo R1.P.angleInv B_s1' B_t1

private lemma h4rf_c_sc_boxes
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hQhol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (hQhol2 : ∀ ab1 ab2, IsAtlasHolOn O2.OY O2.phiY Set.univ (fun z : ℂ × ℂ => O2.Q (c1.affHom.base 0) ab1 ab2 z))
    (hMod1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0))
    {i : ι} {j : κ} {q0 q0' : ℂ × ℂ}
    {V_s0 V_t1 : Set H3ModQ} {χ : H3ModQ → H3ModQ}
    {R1 : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) Cs Ct1}
    {R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2}
    {q1 q2 : H3ModQ} {Vs1_0 Vt1_0 B_s2 B_t2 : Set H3ModQ}
    {U_t0_ov U_t1_all : Set F1PhasePt}
    (hq1_mem : q1 ∈ R1.window) (hq2_mem : q2 ∈ R2.window)
    (hSame_s10 : P1P1Same (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)
      (O1.modPatch i).1 (O1.modPatch i).2 q0)
    (hSame_s02 : P1P1Same (O1.modPatch i).1 (O1.modPatch i).2 q0
      (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
    (hSame_s12 : P1P1Same (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)
      (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
    (hSame_t10 : P1P1Same (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)
      (O2.modPatch j).1 (O2.modPatch j).2 q0')
    (hSame_t02' : P1P1Same (O2.modPatch j).1 (O2.modPatch j).2 q0'
      (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1))
    (hSame_t12 : P1P1Same (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)
      (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1))
    (hIn_s0 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0) i)
    (hIn_t0 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0') j)
    (hIn_s1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)) R1.P.i)
    (hIn_t1 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) R1.P.j)
    (hIn_s2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1)) R2.P.i)
    (hIn_t2 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)) R2.P.j)
    (hIn_s_cross : ∀ {a b : Bool} {u : ℂ × ℂ} {a' b' : Bool} {u' : ℂ × ℂ} {k : ι},
      P1P1Same a b u a' b' u' → AtlasInChart O1.OY (O1.Q 0 a' b' u') k → AtlasInChart O1.OY (O1.Q 0 a b u) k)
    (hIn_t_cross : ∀ {a b : Bool} {u : ℂ × ℂ} {a' b' : Bool} {u' : ℂ × ℂ} {k : κ},
      P1P1Same a b u a' b' u' → AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) a' b' u') k →
      AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) a b u) k)
    (hmk_ov_s : ∀ {a b : ι} {u v : ℂ × ℂ}, P1P1Same (O1.modPatch a).1 (O1.modPatch a).2 u
      (O1.modPatch b).1 (O1.modPatch b).2 v → AtlasInChart O1.OY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 u) a →
      AtlasInChart O1.OY (O1.Q 0 (O1.modPatch b).1 (O1.modPatch b).2 v) b → (u, (1 : ℂ)) ∈ opModDomOv O1 0 a b)
    (hmk_ov_t : ∀ {a b : κ} {u v : ℂ × ℂ}, P1P1Same (O2.modPatch a).1 (O2.modPatch a).2 u
      (O2.modPatch b).1 (O2.modPatch b).2 v →
      AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch a).1 (O2.modPatch a).2 u) a →
      AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch b).1 (O2.modPatch b).2 v) b →
      (u, (1 : ℂ)) ∈ opModDomOv O2 (c1.affHom.base 0) a b)
    (hU_s1_3_mem : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2
      (R1.P.angle q1 0, R1.P.angle q1 1)) R1.P.i) 1 ∈ O1.O3Op R1.P.i i R2.P.i)
    (hUt0_o : IsOpen U_t0_ov)
    (hUt0_mem : f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0') j) 1 ∈ U_t0_ov)
    (hUt1_all_o : IsOpen U_t1_all)
    (hUt1_sub_O3_2 : U_t1_all ⊆ O2.O3Op R1.P.j j R2.P.j)
    (hUt1_all_mem : f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) R1.P.j) 1 ∈ U_t1_all)
    (hVs0_o : IsOpen V_s0) (hq0_Vs0 : (![q0.1, q0.2] : H3ModQ) ∈ V_s0)
    (hVt1_o : IsOpen V_t1) (hq0'_Vt1 : (![q0'.1, q0'.2] : H3ModQ) ∈ V_t1)
    (hχ_cont : ContinuousOn χ V_t1) (hχ0 : χ ![q0'.1, q0'.2] = ![q0.1, q0.2])
    (hVs1_0o : IsOpen Vs1_0) (hVt1_0o : IsOpen Vt1_0)
    (hp1_Vs1_0 : R1.P.angle q1 ∈ Vs1_0) (hq1_Vt1_0 : q1 ∈ Vt1_0)
    (hVs1_0sub : Vs1_0 ⊆ R1.P.source ∩ Cs.V R1.s) (hVt1_0sub : Vt1_0 ⊆ R1.window)
    (hBs2_o : IsOpen B_s2) (hBt2_o : IsOpen B_t2)
    (hp2_Bs2 : R2.P.angle q2 ∈ B_s2) (hq2_Bt2 : q2 ∈ B_t2)
    (hBs2_sub : B_s2 ⊆ R2.P.source ∩ Cs.V R2.s) (hBt2_sub : B_t2 ⊆ R2.window) :
    Nonempty (H4rfBoxesData i j V_s0 V_t1 χ R1 R2 q1 q2 Vs1_0 Vt1_0 B_s2 B_t2 U_t0_ov U_t1_all) := by
  let x2 := c1.affHom.base 0
  let i1 := R1.P.i; let j1 := R1.P.j; let i2 := R2.P.i; let j2 := R2.P.j
  let σ0 := O1.modPatch i; let τ0 := O2.modPatch j
  let σ1 := O1.modPatch i1; let τ1 := O2.modPatch j1
  let σ2 := O1.modPatch i2; let τ2 := O2.modPatch j2
  let p1_2 : ℂ × ℂ := (R1.P.angle q1 0, R1.P.angle q1 1)
  let p2_2 : ℂ × ℂ := (R2.P.angle q2 0, R2.P.angle q2 1)
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hR1_angAn := R1.P.spec.2.2.2.2.2.1
  have hR1_angInvAn := R1.P.spec.2.2.2.2.2.2.1
  have hR1_ang := R1.P.spec.2.2.2.2.2.2.2.1
  have hR2_angAn := R2.P.spec.2.2.2.2.2.1
  have hR2_angInvAn := R2.P.spec.2.2.2.2.2.2.1
  have hR2_ang := R2.P.spec.2.2.2.2.2.2.2.1
  have hC_t10 := h4rf_p1p1Coord_of_same hSame_t10
  have hC_t02 := h4rf_p1p1Coord_of_same hSame_t02'
  have hC_t12 := h4rf_p1p1Coord_of_same hSame_t12
  have hC_s10 := h4rf_p1p1Coord_of_same hSame_s10
  have hC_s02 := h4rf_p1p1Coord_of_same hSame_s02
  have hC_s12 := h4rf_p1p1Coord_of_same hSame_s12
  have hOv_s_o := fun a b => h4rf_isOpen_opModDomOv_base hAt1 hQhol1 hMod1 (hO1.1.2.1 a b).1
  have hOv_t_o := fun a b => h4rf_isOpen_opModDomOv_base hAt2 hQhol2 hMod2 (hO2.1.2.1 a b).1
  have hDom3_s_o := h4rf_isOpen_opModDom3_base hAt1 hQhol1 hMod1 (hO1.1.2.1 i1 i).1 (hO1.1.2.1 i1 i2).1
    (hO1.1.2.1 i i2).1 (hO1.1.2.2.1 i1 i i2).1
  have hDom3_t_o := h4rf_isOpen_opModDom3_base hAt2 hQhol2 hMod2 (hO2.1.2.1 j1 j).1 (hO2.1.2.1 j1 j2).1
    (hO2.1.2.1 j j2).1 (hO2.1.2.2.1 j1 j j2).1
  obtain ⟨B_s2', B_t2', hBs2'_o, hp2_Bs2', hBs2'_sub_Bs2, hBs2'_ov1,
      hBt2'_o, hq2_Bt2', hBt2'_sub_Bt2, hBt2'_ov0, hBt2'_ov1, hMap2', hMapInv2'⟩ :
      ∃ Bs Bt : Set H3ModQ,
        IsOpen Bs ∧ R2.P.angle q2 ∈ Bs ∧ Bs ⊆ B_s2 ∧
        (∀ u ∈ Bs, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i2 i1) ∧
        IsOpen Bt ∧ q2 ∈ Bt ∧ Bt ⊆ B_t2 ∧
        (∀ u ∈ Bt, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j2 j) ∧
        (∀ u ∈ Bt, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j2 j1) ∧
        Set.MapsTo R2.P.angle Bt Bs ∧ Set.MapsTo R2.P.angleInv Bs Bt := by
    let S2' : Set H3ModQ := B_s2 ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i2 i1}
    have hS2'_o : IsOpen S2' := hBs2_o.inter (hOv_s_o i2 i1)
    let Bt : Set H3ModQ := (B_t2 ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j2 j} ∩
      {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j2 j1}) ∩ R2.P.angle ⁻¹' S2'
    have hBt_o : IsOpen Bt :=
      (hR2_angAn.continuousOn.mono fun _ h => R2.in_parent (hBt2_sub h.1.1)).isOpen_inter_preimage
        ((hBt2_o.inter (hOv_t_o j2 j)).inter (hOv_t_o j2 j1)) hS2'_o
    have hq2_Bt : q2 ∈ Bt :=
      ⟨⟨⟨hq2_Bt2, hmk_ov_t (h4rf_p1p1Same_symm hSame_t02') hIn_t2 hIn_t0⟩,
        hmk_ov_t (h4rf_p1p1Same_symm hSame_t12) hIn_t2 hIn_t1⟩,
       ⟨hp2_Bs2, hmk_ov_s (h4rf_p1p1Same_symm hSame_s12) hIn_s2 hIn_s1⟩⟩
    let Bs : Set H3ModQ := S2' ∩ R2.P.angleInv ⁻¹' Bt
    have hBs_o : IsOpen Bs :=
      (hR2_angInvAn.continuousOn.mono fun _ h => (hBs2_sub h.1).1).isOpen_inter_preimage hS2'_o hBt_o
    refine ⟨Bs, Bt, hBs_o,
      ⟨⟨hp2_Bs2, hmk_ov_s (h4rf_p1p1Same_symm hSame_s12) hIn_s2 hIn_s1⟩,
       by change R2.P.angleInv (R2.P.angle q2) ∈ Bt; rw [(hR2_ang q2 (R2.in_parent hq2_mem)).2.1]; exact hq2_Bt⟩,
      fun _ h => h.1.1, fun _ h => h.1.2, hBt_o, hq2_Bt,
      fun _ h => h.1.1.1, fun _ h => h.1.1.2, fun _ h => h.1.2,
      fun u hu => ⟨hu.2, by change R2.P.angleInv (R2.P.angle u) ∈ Bt
                            rw [(hR2_ang u (R2.in_parent (hBt2_sub hu.1.1.1))).2.1]; exact hu⟩,
      fun _ h => h.2⟩
  obtain ⟨B_s0, hBs0_o, hq0_Bs0, hBs0_sub_Vs0, hBs0_ov1, hBs0_p1p1⟩ :
      ∃ B : Set H3ModQ, IsOpen B ∧ (![q0.1, q0.2] : H3ModQ) ∈ B ∧ B ⊆ V_s0 ∧
        (∀ u ∈ B, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i i1) ∧
        (∀ u ∈ B, (![(p1p1Coord σ0 σ2 (u 0, u 1)).1, (p1p1Coord σ0 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2') :=
    ⟨{u ∈ V_s0 ∩ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O1 0 i i1} |
       (σ0.1 ≠ σ2.1 → u 0 ≠ 0) ∧ (σ0.2 ≠ σ2.2 → u 1 ≠ 0) ∧
       (![(p1p1Coord σ0 σ2 (u 0, u 1)).1, (p1p1Coord σ0 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2'},
     h4rf_p1p1_preimage_open (hVs0_o.inter (hOv_s_o i i1)) hBs2'_o,
     ⟨⟨hq0_Vs0, hmk_ov_s (h4rf_p1p1Same_symm hSame_s10) hIn_s0 hIn_s1⟩,
      hC_s02.1, hC_s02.2.1, by
        change ![(p1p1Coord σ0 σ2 (q0.1, q0.2)).1, (p1p1Coord σ0 σ2 (q0.1, q0.2)).2] ∈ B_s2'
        rw [show p1p1Coord σ0 σ2 (q0.1, q0.2) = p2_2 from hC_s02.2.2]
        simpa [p2_2, h4rf_fin2_eta] using hp2_Bs2'⟩,
     fun _ h => h.1.1, fun _ h => h.1.2, fun _ h => h.2.2.2⟩
  obtain ⟨B_t0, hBt0_o, hq0'_Bt0, hBt0_sub_Vt1, hBt0_ov2, hBt0_ov1, hBt0_lift, hBt0_p1p1, hBt0_χ⟩ :
      ∃ B : Set H3ModQ, IsOpen B ∧ (![q0'.1, q0'.2] : H3ModQ) ∈ B ∧ B ⊆ V_t1 ∧
        (∀ u ∈ B, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j j2) ∧
        (∀ u ∈ B, ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j j1) ∧
        (∀ u ∈ B, AtlasInChart O2.OY (O2.Q x2 τ0.1 τ0.2 (u 0, u 1)) j ∧
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ0.1 τ0.2 (u 0, u 1)) j) 1 ∈ U_t0_ov) ∧
        (∀ u ∈ B, (![(p1p1Coord τ0 τ2 (u 0, u 1)).1, (p1p1Coord τ0 τ2 (u 0, u 1)).2] : H3ModQ) ∈ B_t2') ∧
        (∀ u ∈ B, χ u ∈ B_s0) := by
    let B_t0_pre : Set H3ModQ :=
      V_t1 ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j j2} ∩
        {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j j1} ∩
        {u | AtlasInChart O2.OY (O2.Q x2 τ0.1 τ0.2 (u 0, u 1)) j ∧
             f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ0.1 τ0.2 (u 0, u 1)) j) 1 ∈ U_t0_ov}
    have hBt0_pre_o : IsOpen B_t0_pre :=
      ((hVt1_o.inter (hOv_t_o j j2)).inter (hOv_t_o j j1)).inter (h4rf_isOpen_lift_base hAt2 hQhol2 j hUt0_o)
    let B_t0_mid : Set H3ModQ :=
      {u ∈ B_t0_pre | (τ0.1 ≠ τ2.1 → u 0 ≠ 0) ∧ (τ0.2 ≠ τ2.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord τ0 τ2 (u 0, u 1)).1, (p1p1Coord τ0 τ2 (u 0, u 1)).2] : H3ModQ) ∈ B_t2'}
    refine ⟨B_t0_mid ∩ χ ⁻¹' B_s0,
      (hχ_cont.mono fun _ h => h.1.1.1.1).isOpen_inter_preimage (h4rf_p1p1_preimage_open hBt0_pre_o hBt2'_o) hBs0_o,
      ⟨⟨⟨⟨⟨hq0'_Vt1, hmk_ov_t hSame_t02' hIn_t0 hIn_t2⟩,
           hmk_ov_t (h4rf_p1p1Same_symm hSame_t10) hIn_t0 hIn_t1⟩,
         ⟨hIn_t0, hUt0_mem⟩⟩,
        hC_t02.1, hC_t02.2.1, by
          change ![(p1p1Coord τ0 τ2 (q0'.1, q0'.2)).1, (p1p1Coord τ0 τ2 (q0'.1, q0'.2)).2] ∈ B_t2'
          rw [show p1p1Coord τ0 τ2 (q0'.1, q0'.2) = (q2 0, q2 1) from hC_t02.2.2]
          simpa [h4rf_fin2_eta] using hq2_Bt2'⟩,
       by change χ ![q0'.1, q0'.2] ∈ B_s0; rw [hχ0]; exact hq0_Bs0⟩,
      fun _ h => h.1.1.1.1.1, fun _ h => h.1.1.1.1.2, fun _ h => h.1.1.1.2,
      fun _ h => h.1.1.2, fun _ h => h.1.2.2.2, fun _ h => h.2⟩
  obtain ⟨B_s1, hBs1_o, hp1_Bs1, hBs1_sub_Vs1, hBs1_dom3, hBs1_lift, hBs1_p0, hBs1_p2⟩ :
      ∃ B : Set H3ModQ, IsOpen B ∧ R1.P.angle q1 ∈ B ∧ B ⊆ Vs1_0 ∧
        (∀ u ∈ B, ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O1 0 i1 i i2) ∧
        (∀ u ∈ B, AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 (u 0, u 1)) i1 ∧
          f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 (u 0, u 1)) i1) 1 ∈ O1.O3Op i1 i i2) ∧
        (∀ u ∈ B, (![(p1p1Coord σ1 σ0 (u 0, u 1)).1, (p1p1Coord σ1 σ0 (u 0, u 1)).2] : H3ModQ) ∈ B_s0) ∧
        (∀ u ∈ B, (![(p1p1Coord σ1 σ2 (u 0, u 1)).1, (p1p1Coord σ1 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2') := by
    let B_s1_0 : Set H3ModQ :=
      Vs1_0 ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O1 0 i1 i i2} ∩
        {u | AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 (u 0, u 1)) i1 ∧
             f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 (u 0, u 1)) i1) 1 ∈ O1.O3Op i1 i i2}
    have hBs1_0_o : IsOpen B_s1_0 :=
      (hVs1_0o.inter hDom3_s_o).inter (h4rf_isOpen_lift_base hAt1 hQhol1 i1 (hO1.1.2.2.1 i1 i i2).1)
    let B_s1_1 : Set H3ModQ :=
      {u ∈ B_s1_0 | (σ1.1 ≠ σ0.1 → u 0 ≠ 0) ∧ (σ1.2 ≠ σ0.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord σ1 σ0 (u 0, u 1)).1, (p1p1Coord σ1 σ0 (u 0, u 1)).2] : H3ModQ) ∈ B_s0}
    refine ⟨{u ∈ B_s1_1 | (σ1.1 ≠ σ2.1 → u 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord σ1 σ2 (u 0, u 1)).1, (p1p1Coord σ1 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2'},
      h4rf_p1p1_preimage_open (h4rf_p1p1_preimage_open hBs1_0_o hBs0_o) hBs2'_o, ?_,
      fun _ h => h.1.1.1.1, fun _ h => h.1.1.1.2, fun _ h => h.1.1.2,
      fun _ h => h.1.2.2.2, fun _ h => h.2.2.2⟩
    have h3 : (p1_2, (1 : ℂ)) ∈ opModDom3 O1 0 i1 i i2 :=
      ⟨⟨hmk_ov_s hSame_s10 hIn_s1 hIn_s0, hmk_ov_s hSame_s12 hIn_s1 hIn_s2⟩,
        hC_s12.1, hC_s12.2.1, by rw [hC_s10.2.2]; exact hC_s02.1, by rw [hC_s10.2.2]; exact hC_s02.2.1,
        hIn_s_cross hSame_s12 hIn_s2, hU_s1_3_mem, by rw [hC_s10.2.2]; exact hmk_ov_s hSame_s02 hIn_s0 hIn_s2⟩
    exact ⟨⟨⟨⟨hp1_Vs1_0, h3⟩, ⟨hIn_s1, hU_s1_3_mem⟩⟩,
      hC_s10.1, hC_s10.2.1, by rw [show p1p1Coord σ1 σ0 (R1.P.angle q1 0, R1.P.angle q1 1) = q0 from hC_s10.2.2]; exact hq0_Bs0⟩,
      hC_s12.1, hC_s12.2.1, by rw [show p1p1Coord σ1 σ2 (R1.P.angle q1 0, R1.P.angle q1 1) = p2_2 from hC_s12.2.2]; simpa [p2_2, h4rf_fin2_eta] using hp2_Bs2'⟩
  obtain ⟨B_t1, hBt1_o, hq1_Bt1, hBt1_sub_Vt1, hBt1_dom3, hBt1_lift, hBt1_p0, hBt1_p2, hBt1_ang_Bs1⟩ :
      ∃ B : Set H3ModQ, IsOpen B ∧ q1 ∈ B ∧ B ⊆ Vt1_0 ∧
        (∀ u ∈ B, ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O2 x2 j1 j j2) ∧
        (∀ u ∈ B, AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 ∧
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1) 1 ∈ U_t1_all) ∧
        (∀ u ∈ B, (![(p1p1Coord τ1 τ0 (u 0, u 1)).1, (p1p1Coord τ1 τ0 (u 0, u 1)).2] : H3ModQ) ∈ B_t0) ∧
        (∀ u ∈ B, (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ) ∈ B_t2') ∧
        (∀ u ∈ B, R1.P.angle u ∈ B_s1) := by
    let B_t1_0 : Set H3ModQ :=
      Vt1_0 ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDom3 O2 x2 j1 j j2} ∩
        {u | AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 ∧
             f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1) 1 ∈ U_t1_all}
    have hBt1_0_o : IsOpen B_t1_0 :=
      (hVt1_0o.inter hDom3_t_o).inter (h4rf_isOpen_lift_base hAt2 hQhol2 j1 hUt1_all_o)
    let B_t1_1 : Set H3ModQ :=
      {u ∈ B_t1_0 | (τ1.1 ≠ τ0.1 → u 0 ≠ 0) ∧ (τ1.2 ≠ τ0.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord τ1 τ0 (u 0, u 1)).1, (p1p1Coord τ1 τ0 (u 0, u 1)).2] : H3ModQ) ∈ B_t0}
    let B_t1_2 : Set H3ModQ :=
      {u ∈ B_t1_1 | (τ1.1 ≠ τ2.1 → u 0 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ) ∈ B_t2'}
    refine ⟨B_t1_2 ∩ R1.P.angle ⁻¹' B_s1,
      (hR1_angAn.continuousOn.mono fun _ h => R1.in_parent (hVt1_0sub h.1.1.1.1)).isOpen_inter_preimage
        (h4rf_p1p1_preimage_open (h4rf_p1p1_preimage_open hBt1_0_o hBt0_o) hBt2'_o) hBs1_o, ?_,
      fun _ h => h.1.1.1.1.1, fun _ h => h.1.1.1.1.2, fun _ h => h.1.1.1.2,
      fun _ h => h.1.1.2.2.2, fun _ h => h.1.2.2.2, fun _ h => h.2⟩
    have h3 : ((q1 0, q1 1), (1 : ℂ)) ∈ opModDom3 O2 x2 j1 j j2 :=
      ⟨⟨hmk_ov_t hSame_t10 hIn_t1 hIn_t0, hmk_ov_t hSame_t12 hIn_t1 hIn_t2⟩,
        hC_t12.1, hC_t12.2.1, by rw [hC_t10.2.2]; exact hC_t02.1, by rw [hC_t10.2.2]; exact hC_t02.2.1,
        hIn_t_cross hSame_t12 hIn_t2, hUt1_sub_O3_2 hUt1_all_mem,
        by rw [hC_t10.2.2]; exact hmk_ov_t hSame_t02' hIn_t0 hIn_t2⟩
    exact ⟨⟨⟨⟨⟨hq1_Vt1_0, h3⟩, ⟨hIn_t1, hUt1_all_mem⟩⟩,
      hC_t10.1, hC_t10.2.1, by rw [show p1p1Coord τ1 τ0 (q1 0, q1 1) = q0' from hC_t10.2.2]; exact hq0'_Bt0⟩,
      hC_t12.1, hC_t12.2.1, by rw [show p1p1Coord τ1 τ2 (q1 0, q1 1) = (q2 0, q2 1) from hC_t12.2.2]; simpa [h4rf_fin2_eta] using hq2_Bt2'⟩, hp1_Bs1⟩
  let B_s1' : Set H3ModQ := B_s1 ∩ R1.P.angleInv ⁻¹' B_t1
  have hBs1'_o : IsOpen B_s1' :=
    (hR1_angInvAn.continuousOn.mono fun _ h => (hVs1_0sub (hBs1_sub_Vs1 h)).1).isOpen_inter_preimage hBs1_o hBt1_o
  exact ⟨⟨B_s2', B_t2', B_s0, B_t0, B_s1', B_t1,
    hBs2'_o, hp2_Bs2', hBs2'_sub_Bs2, hBs2'_ov1,
    hBt2'_o, hq2_Bt2', hBt2'_sub_Bt2, hBt2'_ov0, hBt2'_ov1, hMap2', hMapInv2',
    hBs0_o, hBs0_sub_Vs0, hBs0_ov1, hBs0_p1p1,
    hBt0_o, hBt0_sub_Vt1, hBt0_ov2, hBt0_ov1, hBt0_lift, hBt0_p1p1, hBt0_χ,
    hBs1'_o,
    ⟨hp1_Bs1, by change R1.P.angleInv (R1.P.angle q1) ∈ B_t1; rw [(hR1_ang q1 (R1.in_parent hq1_mem)).2.1]; exact hq1_Bt1⟩,
    fun _ h => hBs1_sub_Vs1 h.1, fun _ h => hBs1_dom3 _ h.1, fun _ h => hBs1_lift _ h.1,
    fun _ h => hBs1_p0 _ h.1, fun _ h => hBs1_p2 _ h.1,
    hBt1_o, hq1_Bt1, hBt1_sub_Vt1, hBt1_dom3, hBt1_lift, hBt1_p0, hBt1_p2,
    fun u hu => ⟨hBt1_ang_Bs1 u hu, by change R1.P.angleInv (R1.P.angle u) ∈ B_t1
                                       rw [(hR1_ang u (R1.in_parent (hVt1_0sub (hBt1_sub_Vt1 hu)))).2.1]; exact hu⟩,
    fun _ h => h.2⟩⟩

private lemma h4rf_c_sc_dov_mem
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hSkyPhase1 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i : ι, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) t ∈ O1.UOp i) ∧
      (∀ i j : ι, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) t ∈ O1.OOp i j) ∧
      (∀ i j k : ι, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) j →
        AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) t ∈ O1.O3Op i j k) ∧
      (∀ i j k l : ι, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) j →
        AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) k → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) t ∈ O1.O4Op i j k l))
    (hSkyPhase2 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i : κ, AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1 ab2 z) i) t ∈ O2.UOp i) ∧
      (∀ i j : κ, AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) i →
        AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1 ab2 z) i) t ∈ O2.OOp i j) ∧
      (∀ i j k : κ, AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) i →
        AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) j →
        AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1 ab2 z) i) t ∈ O2.O3Op i j k) ∧
      (∀ i j k l : κ, AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) i →
        AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) j →
        AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) k →
        AtlasInChart O2.OY (O2.Q (h.base 0) ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1 ab2 z) i) t ∈ O2.O4Op i j k l))
    (hQ1_Vsrc : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : ι),
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) a → atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) a ∈ h.Vsrc a)
    (hQ2_Vtgt : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (b : κ),
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') b →
      atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') b ∈ h.Vtgt b ∧
      ∀ t' : ℂ, t' ≠ 0 → f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') b) t' ∈ O2.UOp b)
    {iA iB : ι} {jA jB : κ} {pA pB qA qB : ℂ × ℂ}
    (hSame_s : P1P1Same (O1.modPatch iA).1 (O1.modPatch iA).2 pA (O1.modPatch iB).1 (O1.modPatch iB).2 pB)
    (hSame_t : P1P1Same (O2.modPatch jA).1 (O2.modPatch jA).2 qA (O2.modPatch jB).1 (O2.modPatch jB).2 qB)
    (hIn_sA : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch iA).1 (O1.modPatch iA).2 pA) iA)
    (hIn_sB : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch iB).1 (O1.modPatch iB).2 pB) iB)
    (hIn_tA : AtlasInChart O2.OY (O2.Q (h.base 0) (O2.modPatch jA).1 (O2.modPatch jA).2 qA) jA)
    (hIn_tB : AtlasInChart O2.OY (O2.Q (h.base 0) (O2.modPatch jB).1 (O2.modPatch jB).2 qB) jB)
    (hMapA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch iA).1 (O1.modPatch iA).2 pA) (O2.Q (h.base 0) (O2.modPatch jA).1 (O2.modPatch jA).2 qA))
    (hMapB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch iB).1 (O1.modPatch iB).2 pB) (O2.Q (h.base 0) (O2.modPatch jB).1 (O2.modPatch jB).2 qB)) :
    f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch jA).1 (O2.modPatch jA).2 qA) jA) 1 ∈
      opCompDov O1 O2 h iA iB jA jB := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p :=
    fun p q => ⟨hArr.2.2.2.2.2.2.2.2.1 p q, hArr.2.2.2.2.2.2.2.2.2.1 p q⟩
  let yA := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch iA).1 (O1.modPatch iA).2 pA) iA
  let yB := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch iB).1 (O1.modPatch iB).2 pB) iB
  let yA' := atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch jA).1 (O2.modPatch jA).2 qA) jA
  let yB' := atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch jB).1 (O2.modPatch jB).2 qB) jB
  have hIn_sB_at_A : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch iA).1 (O1.modPatch iA).2 pA) iB :=
    (h4rf_atlasInChart_of_same hAt1 (h4rf_atlasSame_symm hAt1 (hSky1.1 _ _ _ _ _ _ hSame_s)) hIn_sB).1
  have hIn_tB_at_A : AtlasInChart O2.OY (O2.Q (h.base 0) (O2.modPatch jA).1 (O2.modPatch jA).2 qA) jB :=
    (h4rf_atlasInChart_of_same hAt2 (h4rf_atlasSame_symm hAt2 (hSky2.1 _ _ _ _ _ _ hSame_t)) hIn_tB).1
  have hpcA := h4rf_f1PhaseToContact_contactToPhase yA' one_ne_zero
  have hO2_AB := (hSkyPhase2 (O2.modPatch jA).1 (O2.modPatch jA).2 qA 1 one_ne_zero).2.1 jA jB hIn_tA hIn_tB_at_A
  have hphi_AB : O2.phiY jA jB yA' = yB' :=
    (h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 (h4rf_atlasInChart_same hIn_tA))
      (h4rf_atlasSame_trans hAt2 (hSky2.1 _ _ _ _ _ _ hSame_t) (h4rf_atlasInChart_same hIn_tB))).2
  have hVtgtA := (hQ2_Vtgt _ _ qA jA hIn_tA).1
  have hVtgtB := (hQ2_Vtgt _ _ qB jB hIn_tB).1
  have hinvA := h4rf_atlasMapsTo_coord hAt2 hAt1 hArr.2.2.2.2.2.2.2.1 hIn_tA hVtgtA hIn_sA ((hbij _ _).mp hMapA)
  have hinvB := h4rf_atlasMapsTo_coord hAt2 hAt1 hArr.2.2.2.2.2.2.2.1 hIn_tB hVtgtB hIn_sB ((hbij _ _).mp hMapB)
  have hfwdA := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr.2.2.2.2.2.2.1 hIn_sA (hQ1_Vsrc _ _ _ _ hIn_sA) hIn_tA hMapA
  have hfwdB := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr.2.2.2.2.2.2.1 hIn_sB (hQ1_Vsrc _ _ _ _ hIn_sB) hIn_tB hMapB
  have huA_ne := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 iA yA jA (hQ1_Vsrc _ _ _ _ hIn_sA) hfwdA.1).1
  have huB_ne := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 iB yB jB (hQ1_Vsrc _ _ _ _ hIn_sB) hfwdB.1).1
  have hcAB_ne : O2.cY jA jB yA' ≠ 0 := by
    have hmem : yA' ∈ O2.OY jA jB := by
      have h1 := (hO2.2.2.2.2.2.1 jA jB).1 hO2_AB
      rwa [hpcA] at h1
    exact h4rf_holoLineBundle_ne_zero hAt2 hCon2.1 hmem
  refine ⟨hO2_AB, by rw [hpcA]; exact hVtgtA, by rw [hpcA, hphi_AB]; exact hVtgtB,
    by rw [hpcA]; exact hinvA.1, by rw [hpcA, hphi_AB]; exact hinvB.1, ?_, ?_⟩
  · dsimp only [opCompPhaseMap]; rw [hpcA, hinvA.2]
    exact (hSkyPhase1 (O1.modPatch iA).1 (O1.modPatch iA).2 pA _ (mul_ne_zero huA_ne one_ne_zero)).2.1
      iA iB hIn_sA hIn_sB_at_A
  · dsimp only [opCompPhaseMap, f1ContactSymplect]
    have h1_eq : (f1ContactToPhase yA' 1).2 0 = 1 := rfl
    have hpcB' := h4rf_f1PhaseToContact_contactToPhase (O2.phiY jA jB yA') (mul_ne_zero (inv_ne_zero hcAB_ne) one_ne_zero)
    rw [hpcA, h1_eq, hpcB', hphi_AB, hinvB.2]
    exact (hSkyPhase1 (O1.modPatch iB).1 (O1.modPatch iB).2 pB _
      (mul_ne_zero huB_ne (mul_ne_zero (inv_ne_zero hcAB_ne) one_ne_zero))).1 iB hIn_sB

private lemma h4rf_c_sc_lifts
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hMod1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0))
    (hStdT : h4RootSliceStandardAtV1 Ct1)
    (hbase0 : c1.affHom.base 0 = c2.affHom.base 0)
    (hCt : hbase0 ▸ Ct1 = Ct2)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2)
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin))
    {i : ι} {j : κ}
    {V_s0 V_t1 B_s0_pre : Set H3ModQ} {U_t_all : Set F1PhasePt}
    {P_ij : F1ZSym} {χ : H3ModQ → H3ModQ} {c_sc : ℂ}
    {R1 : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) Cs Ct1}
    {R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2}
    {q1 q2 : H3ModQ} {Vs1_0 Vt1_0 B_s2 B_t2 : Set H3ModQ} {Us2 Ut2 : Set F1PhasePt} {u_sec : OpModSec}
    {U_t0_ov U_t1_all : Set F1PhasePt}
    (hR1_slit : h4GluedSliceWindowSlitMarkComparisonV1 R1 c1.FMod)
    (hR2_slit : h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod)
    (hq1_mem : q1 ∈ R1.window) (hq2_mem : q2 ∈ R2.window)
    (hSame_s12 : P1P1Same (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)
      (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
    (hSame_t12 : P1P1Same (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)
      (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1))
    (hIn_s1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1)) R1.P.i)
    (hIn_s2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1)) R2.P.i)
    (hIn_t1 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) R1.P.j)
    (hIn_t2 : AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)) R2.P.j)
    (hMap1_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle q1 0, R1.P.angle q1 1))
      (O2.Q (c1.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)))
    (hMap2_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
      (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)))
    (hMap2_c2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
      (O1.Q 0 (O1.modPatch R2.P.i).1 (O1.modPatch R2.P.i).2 (R2.P.angle q2 0, R2.P.angle q2 1))
      (O2.Q (c1.affHom.base 0) (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1)))
    (hVs1_0sub : Vs1_0 ⊆ R1.P.source ∩ Cs.V R1.s) (hVt1_0sub : Vt1_0 ⊆ R1.window)
    (hBs2_sub : B_s2 ⊆ R2.P.source ∩ Cs.V R2.s) (hBt2_sub : B_t2 ⊆ R2.window)
    (hLs2 : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
    (hLt2 : OpModDomLiftsInto O2 (c2.affHom.base 0) R2.P.j Ut2 (h1SymbolCone B_t2))
    (hBs2_ov0 : h1SymbolCone B_s2 ⊆ opModDomOv O1 0 R2.P.i i)
    (hOv_s02_pre : OpModOvPair O1 0 i R2.P.i (h1SymbolCone B_s2) (h1SymbolCone B_s0_pre))
    (hVs0_pre : V_s0 ⊆ B_s0_pre)
    (hu_an : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
    (hu_ne : ∀ (Ls : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
       (hu : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
       (hp2 : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone B_s2)
       (hp2' : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone (Cs.V R2.s)),
      h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ((R2.P.angle q2 0, R2.P.angle q2 1), 1) hp2'
        (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2, Ls, hp2, ⟨u_sec, hu⟩⟩) ≠ 0)
    (hLift_t_all : OpModDomLiftsInto O2 (c1.affHom.base 0) j U_t_all (h1SymbolCone V_t1))
    (hP_an : f1ZIsAnalytic 0 U_t_all P_ij) (hP_unit : f1FirstUnitClass U_t_all P_ij)
    (hχ_maps : ∀ u ∈ V_t1, χ u ∈ V_s0 ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1))
        (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (u 0, u 1)))
    (hVs0_dsrc1 : h1SymbolCone V_s0 ⊆ opCompModDsrcV2 O1 O2 c1.affHom i j)
    (hVs0_dsrc2 : h1SymbolCone V_s0 ⊆ opCompModDsrcV2 O1 O2 c2.affHom i j)
    (hVt1_dtgt1 : h1SymbolCone V_t1 ⊆ opCompModDtgtV2 O1 O2 c1.affHom i j)
    (hVt1_dtgt2 : h1SymbolCone V_t1 ⊆ opCompModDtgtV2 O1 O2 c2.affHom i j)
    (hF_prop_vi : opModEqOn (h1SymbolCone V_t1) (c2.FMod i j (O1.tauMod 0 i R2.P.i u_sec))
      (opModSmul c_sc (O2.modAct (c1.affHom.base 0) j P_ij (c1.FMod i j (O1.tauMod 0 i R2.P.i u_sec)))))
    (hUt0_o : IsOpen U_t0_ov) (hUt0_c : f1IsConic U_t0_ov)
    (hUt0_sub_all : U_t0_ov ⊆ U_t_all)
    (hUt0_sub_dov2 : U_t0_ov ⊆ opCompDov O1 O2 c2.affHom i R2.P.i j R2.P.j)
    (hUt1_all_o : IsOpen U_t1_all) (hUt1_all_c : f1IsConic U_t1_all)
    (hUt1_sub_dov1 : U_t1_all ⊆ opCompDov O1 O2 c1.affHom R1.P.i i R1.P.j j)
    (hUt1_sub_O3_2 : U_t1_all ⊆ O2.O3Op R1.P.j j R2.P.j)
    (hUt1_symp : Set.MapsTo (f1ContactSymplect (O2.phiY R1.P.j j) (O2.cY R1.P.j j)) U_t1_all U_t0_ov)
    (hUt1_sub_dtgt1 : U_t1_all ⊆ opCompDtgt O1 O2 c1.affHom R1.P.i R1.P.j)
    (hUt1_phase : Set.MapsTo (opCompPhaseMap O1 c1.affHom R1.P.i R1.P.j) U_t1_all (O1.O3Op R1.P.i i R2.P.i))
    (d : H4rfBoxesData i j V_s0 V_t1 χ R1 R2 q1 q2 Vs1_0 Vt1_0 B_s2 B_t2 U_t0_ov U_t1_all) :
    c_sc = 1 := by
  let x2 := c1.affHom.base 0
  let i1 := R1.P.i; let j1 := R1.P.j; let i2 := R2.P.i; let j2 := R2.P.j
  let σ0 := O1.modPatch i
  have hMod1_dom := hMod1.2.1
  have hMod2_dom := hMod2.2.1
  obtain ⟨W_aff, hW_aff_nbhd, _, hW_aff_maps, _⟩ := hEq.1.2
  have hR1_Ws := R1.P.spec.2.2.2.1
  have hR1_Wt := R1.P.spec.2.2.2.2.1
  have hR1_ang := R1.P.spec.2.2.2.2.2.2.2.1
  have hR2_Ws := R2.P.spec.2.2.2.1
  have hR2_Wt := R2.P.spec.2.2.2.2.1
  have hR2_ang := R2.P.spec.2.2.2.2.2.2.2.1
  have hcone_c : ∀ V : Set H3ModQ, ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
    fun _ _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  have hLs2' : OpModDomLiftsInto O1 0 i2 Us2 (h1SymbolCone d.B_s2') :=
    h4rf_lifts_mono hLs2 (h4rf_isOpen_h1SymbolCone d.hBs2'_o) (hcone_c d.B_s2') (fun p hp => ⟨d.hBs2'_sub_Bs2 hp.1, hp.2⟩)
  have hLt2' : OpModDomLiftsInto O2 (c2.affHom.base 0) j2 Ut2 (h1SymbolCone d.B_t2') :=
    h4rf_lifts_mono hLt2 (h4rf_isOpen_h1SymbolCone d.hBt2'_o) (hcone_c d.B_t2') (fun p hp => ⟨d.hBt2'_sub_Bt2 hp.1, hp.2⟩)
  have hLt0 : OpModDomLiftsInto O2 x2 j U_t0_ov (h1SymbolCone d.B_t0) :=
    ⟨hUt0_o, hUt0_c, hUt0_sub_all.trans hLift_t_all.2.2.1,
     h4rf_isOpen_h1SymbolCone d.hBt0_o, hcone_c d.B_t0,
     fun p hp => (hVt1_dtgt1 ⟨d.hBt0_sub_Vt1 hp.1, hp.2⟩).1.1,
     fun p hp => ⟨(d.hBt0_lift _ hp.1).1, by
       have hsc := hUt0_c _ (d.hBt0_lift _ hp.1).2 p.2 hp.2; rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc⟩⟩
  have hLs1 : OpModDomLiftsInto O1 0 i1 (O1.O3Op i1 i i2) (h1SymbolCone d.B_s1') :=
    ⟨(hO1.1.2.2.1 i1 i i2).1, (hO1.1.2.2.1 i1 i i2).2.1,
     (hO1.1.2.2.1 i1 i i2).2.2.1.trans (hO1.1.2.1 i1 i).2.2,
     h4rf_isOpen_h1SymbolCone d.hBs1'_o, hcone_c d.B_s1',
     fun p hp => (hMod1_dom i1 p.1 p.2).mpr ⟨hp.2, (d.hBs1'_lift _ hp.1).1⟩,
     fun p hp => ⟨(d.hBs1'_lift _ hp.1).1, by
       have hsc := (hO1.1.2.2.1 i1 i i2).2.1 _ (d.hBs1'_lift _ hp.1).2 p.2 hp.2
       rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc⟩⟩
  have hLt1 : OpModDomLiftsInto O2 x2 j1 U_t1_all (h1SymbolCone d.B_t1) :=
    ⟨hUt1_all_o, hUt1_all_c, fun _ h => (hO2.1.2.1 j1 j).2.2 (hUt1_sub_dov1 h).1,
     h4rf_isOpen_h1SymbolCone d.hBt1_o, hcone_c d.B_t1,
     fun p hp => (hMod2_dom j1 p.1 p.2).mpr ⟨hp.2, (d.hBt1_lift _ hp.1).1⟩,
     fun p hp => ⟨(d.hBt1_lift _ hp.1).1, by
       have hsc := hUt1_all_c _ (d.hBt1_lift _ hp.1).2 p.2 hp.2; rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc⟩⟩
  have hOv_s02 : OpModOvPair O1 0 i i2 (h1SymbolCone d.B_s2') (h1SymbolCone d.B_s0) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs2'_o, hcone_c d.B_s2', fun p hp => hBs2_ov0 ⟨d.hBs2'_sub_Bs2 hp.1, hp.2⟩,
     h4rf_isOpen_h1SymbolCone d.hBs0_o, hcone_c d.B_s0,
     fun p hp => hOv_s02_pre.2.2.2.2.2.1 ⟨hVs0_pre (d.hBs0_sub_Vs0 hp.1), hp.2⟩,
     fun p hp => ⟨d.hBs0_p1p1 _ hp.1, hp.2⟩⟩
  have hOv_s10 : OpModOvPair O1 0 i1 i (h1SymbolCone d.B_s0) (h1SymbolCone d.B_s1') :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs0_o, hcone_c d.B_s0,
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i i1).2.1 d.hBs0_ov1,
     h4rf_isOpen_h1SymbolCone d.hBs1'_o, hcone_c d.B_s1',
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i1 i).2.1 (fun _ h => (d.hBs1'_dom3 _ h).1.1),
     fun p hp => ⟨d.hBs1'_p0 _ hp.1, hp.2⟩⟩
  have hOv_s12 : OpModOvPair O1 0 i1 i2 (h1SymbolCone d.B_s2') (h1SymbolCone d.B_s1') :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs2'_o, hcone_c d.B_s2',
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i2 i1).2.1 d.hBs2'_ov1,
     h4rf_isOpen_h1SymbolCone d.hBs1'_o, hcone_c d.B_s1',
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i1 i2).2.1 (fun _ h => (d.hBs1'_dom3 _ h).1.2),
     fun p hp => ⟨d.hBs1'_p2 _ hp.1, hp.2⟩⟩
  have hOv_t02 : OpModOvPair O2 x2 j j2 (h1SymbolCone d.B_t2') (h1SymbolCone d.B_t0) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBt2'_o, hcone_c d.B_t2',
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j2 j).2.1 d.hBt2'_ov0,
     h4rf_isOpen_h1SymbolCone d.hBt0_o, hcone_c d.B_t0,
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j j2).2.1 d.hBt0_ov2,
     fun p hp => ⟨d.hBt0_p1p1 _ hp.1, hp.2⟩⟩
  have hOv_t10 : OpModOvPair O2 x2 j1 j (h1SymbolCone d.B_t0) (h1SymbolCone d.B_t1) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBt0_o, hcone_c d.B_t0,
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j j1).2.1 d.hBt0_ov1,
     h4rf_isOpen_h1SymbolCone d.hBt1_o, hcone_c d.B_t1,
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j1 j).2.1 (fun _ h => (d.hBt1_dom3 _ h).1.1),
     fun p hp => ⟨d.hBt1_p0 _ hp.1, hp.2⟩⟩
  have hOv_t12 : OpModOvPair O2 x2 j1 j2 (h1SymbolCone d.B_t2') (h1SymbolCone d.B_t1) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBt2'_o, hcone_c d.B_t2',
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j2 j1).2.1 d.hBt2'_ov1,
     h4rf_isOpen_h1SymbolCone d.hBt1_o, hcone_c d.B_t1,
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j1 j2).2.1 (fun _ h => (d.hBt1_dom3 _ h).1.2),
     fun p hp => ⟨d.hBt1_p2 _ hp.1, hp.2⟩⟩
  have hPair2_2 : OpCompModPair O1 O2 c2.affHom i2 j2 (h1SymbolCone d.B_s2') (h1SymbolCone d.B_t2') :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs2'_o, hcone_c d.B_s2', fun p hp => hR2_Ws ⟨(hBs2_sub (d.hBs2'_sub_Bs2 hp.1)).1, hp.2⟩,
     h4rf_isOpen_h1SymbolCone d.hBt2'_o, hcone_c d.B_t2', fun p hp => hR2_Wt ⟨R2.in_parent (hBt2_sub (d.hBt2'_sub_Bt2 hp.1)), hp.2⟩,
     fun pt' hpt' => ⟨(R2.P.angle ![pt'.1.1, pt'.1.2] 0, R2.P.angle ![pt'.1.1, pt'.1.2] 1),
       ⟨by simpa [h4rf_fin2_eta] using d.hMap2' hpt'.1, hpt'.2⟩,
       (hR2_ang _ (R2.in_parent (hBt2_sub (d.hBt2'_sub_Bt2 hpt'.1)))).2.2⟩⟩
  have hPair1_1 : OpCompModPair O1 O2 c1.affHom i1 j1 (h1SymbolCone d.B_s1') (h1SymbolCone d.B_t1) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs1'_o, hcone_c d.B_s1', fun p hp => hR1_Ws ⟨(hVs1_0sub (d.hBs1'_sub_Vs1 hp.1)).1, hp.2⟩,
     h4rf_isOpen_h1SymbolCone d.hBt1_o, hcone_c d.B_t1, fun p hp => hR1_Wt ⟨R1.in_parent (hVt1_0sub (d.hBt1_sub_Vt1 hp.1)), hp.2⟩,
     fun pt' hpt' => ⟨(R1.P.angle ![pt'.1.1, pt'.1.2] 0, R1.P.angle ![pt'.1.1, pt'.1.2] 1),
       ⟨by simpa [h4rf_fin2_eta] using d.hMap1' hpt'.1, hpt'.2⟩,
       (hR1_ang _ (R1.in_parent (hVt1_0sub (d.hBt1_sub_Vt1 hpt'.1)))).2.2⟩⟩
  have hPair1_0 : OpCompModPair O1 O2 c1.affHom i j (h1SymbolCone d.B_s0) (h1SymbolCone d.B_t0) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs0_o, hcone_c d.B_s0, fun p hp => hVs0_dsrc1 ⟨d.hBs0_sub_Vs0 hp.1, hp.2⟩,
     h4rf_isOpen_h1SymbolCone d.hBt0_o, hcone_c d.B_t0, fun p hp => hVt1_dtgt1 ⟨d.hBt0_sub_Vt1 hp.1, hp.2⟩,
     fun pt' hpt' => ⟨(χ ![pt'.1.1, pt'.1.2] 0, χ ![pt'.1.1, pt'.1.2] 1),
       ⟨by simpa [h4rf_fin2_eta] using d.hBt0_χ _ hpt'.1, hpt'.2⟩, (hχ_maps _ (d.hBt0_sub_Vt1 hpt'.1)).2⟩⟩
  have hPair2_0 : OpCompModPair O1 O2 c2.affHom i j (h1SymbolCone d.B_s0) (h1SymbolCone d.B_t0) :=
    ⟨h4rf_isOpen_h1SymbolCone d.hBs0_o, hcone_c d.B_s0, fun p hp => hVs0_dsrc2 ⟨d.hBs0_sub_Vs0 hp.1, hp.2⟩,
     h4rf_isOpen_h1SymbolCone d.hBt0_o, hcone_c d.B_t0, fun p hp => hVt1_dtgt2 ⟨d.hBt0_sub_Vt1 hp.1, hp.2⟩,
     fun pt' hpt' => ⟨(χ ![pt'.1.1, pt'.1.2] 0, χ ![pt'.1.1, pt'.1.2] 1),
       ⟨by simpa [h4rf_fin2_eta] using d.hBt0_χ _ hpt'.1, hpt'.2⟩,
       by have h1 := (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ0.1, σ0.2, _, rfl⟩)).mp
            (hχ_maps _ (d.hBt0_sub_Vt1 hpt'.1)).2
          dsimp only [opToCalibratedAffine] at h1
          simpa [x2, hbase0] using h1⟩⟩
  exact h4rf_c_sc_eval hO1 hO2 hStdT hbase0 hCt hc1 hc2 hEq
    hR1_slit hR2_slit hq1_mem hq2_mem hSame_s12 hSame_t12
    hIn_s1 hIn_s2 hIn_t1 hIn_t2 hMap1_c1 hMap2_c1 hMap2_c2
    hBs2_sub hBt2_sub hLs2 hu_an hu_ne hP_an hP_unit hχ_maps hVs0_dsrc1 hF_prop_vi
    hUt0_o hUt0_c hUt0_sub_all hUt0_sub_dov2
    hUt1_all_o hUt1_all_c hUt1_sub_dov1 hUt1_sub_O3_2 hUt1_symp hUt1_sub_dtgt1 hUt1_phase
    d.hBs2'_o d.hp2_Bs2' d.hBs2'_sub_Bs2
    d.hBt2'_o d.hq2_Bt2' d.hBt2'_sub_Bt2 d.hMap2' d.hMapInv2'
    d.hBs0_o d.hBs0_sub_Vs0
    d.hBt0_o d.hBt0_sub_Vt1 (fun u hu => d.hBs0_p1p1 _ (d.hBt0_χ u hu))
    d.hBs1'_o d.hp1_Bs1' (d.hBs1'_sub_Vs1.trans hVs1_0sub)
    (h4rf_opModDom3_conic hMod1 (hO1.1.2.1 i1 i).2.1 (hO1.1.2.1 i1 i2).2.1
      (hO1.1.2.1 i i2).2.1 (hO1.1.2.2.1 i1 i i2).2.1 d.hBs1'_dom3)
    d.hBt1_o d.hq1_Bt1 (d.hBt1_sub_Vt1.trans hVt1_0sub)
    (h4rf_opModDom3_conic hMod2 (hO2.1.2.1 j1 j).2.1 (hO2.1.2.1 j1 j2).2.1
      (hO2.1.2.1 j j2).2.1 (hO2.1.2.2.1 j1 j j2).2.1 d.hBt1_dom3)
    d.hMap1' d.hMapInv1' (fun u hu => d.hBs1'_p0 _ (d.hMap1' hu))
    hLs2' hLt2' hLt0 hLs1 hLt1
    hOv_s02 hOv_s10 hOv_s12 hOv_t02 hOv_t10 hOv_t12
    hPair2_2 hPair1_1 hPair1_0 hPair2_0

private lemma h4rf_c_sc_eq_one
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0))
    (hStdT : h4RootSliceStandardAtV1 Ct1)
    (hbase0 : c1.affHom.base 0 = c2.affHom.base 0)
    (hCt : hbase0 ▸ Ct1 = Ct2)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2)
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin))
    {i : ι} {j : κ} {q0 q0' : ℂ × ℂ}
    {V_s0 V_t1 : Set H3ModQ} {U_t_all : Set F1PhasePt}
    {P_ij : F1ZSym} {χ : H3ModQ → H3ModQ} {c_sc : ℂ}
    {R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2}
    {q2 : H3ModQ} {B_s2 B_t2 B_s0_pre : Set H3ModQ} {Us2 Ut2 : Set F1PhasePt} {u_sec : OpModSec}
    (hR2_slit : h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod)
    (hq2_mem : q2 ∈ R2.window)
    (hSame_t02' : P1P1Same (O2.modPatch j).1 (O2.modPatch j).2 q0'
      (O2.modPatch R2.P.j).1 (O2.modPatch R2.P.j).2 (q2 0, q2 1))
    (hBs2_o : IsOpen B_s2) (hBt2_o : IsOpen B_t2)
    (hp2_Bs2 : R2.P.angle q2 ∈ B_s2) (hq2_Bt2 : q2 ∈ B_t2)
    (hBs2_sub : B_s2 ⊆ R2.P.source ∩ Cs.V R2.s) (hBt2_sub : B_t2 ⊆ R2.window)
    (_hMap2 : Set.MapsTo R2.P.angle B_t2 B_s2) (_hMapInv2 : Set.MapsTo R2.P.angleInv B_s2 B_t2)
    (hLs2 : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
    (hLt2 : OpModDomLiftsInto O2 (c2.affHom.base 0) R2.P.j Ut2 (h1SymbolCone B_t2))
    (hBs2_ov0 : h1SymbolCone B_s2 ⊆ opModDomOv O1 0 R2.P.i i)
    (hOv_s02_pre : OpModOvPair O1 0 i R2.P.i (h1SymbolCone B_s2) (h1SymbolCone B_s0_pre))
    (hu_an : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
    (hu_ne : ∀ (Ls : OpModDomLiftsInto O1 0 R2.P.i Us2 (h1SymbolCone B_s2))
       (hu : opModIsAnalytic 0 (h1SymbolCone B_s2) u_sec)
       (hp2 : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone B_s2)
       (hp2' : ((R2.P.angle q2 0, R2.P.angle q2 1), (1 : ℂ)) ∈ h1SymbolCone (Cs.V R2.s)),
      h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ((R2.P.angle q2 0, R2.P.angle q2 1), 1) hp2'
        (R2.source_index ▸ Quot.mk _ ⟨Us2, h1SymbolCone B_s2, Ls, hp2, ⟨u_sec, hu⟩⟩) ≠ 0)
    (hVs0_o : IsOpen V_s0) (hq0_Vs0 : (![q0.1, q0.2] : H3ModQ) ∈ V_s0) (hVs0_pre : V_s0 ⊆ B_s0_pre)
    (hVt1_o : IsOpen V_t1) (hq0'_Vt1 : (![q0'.1, q0'.2] : H3ModQ) ∈ V_t1)
    (hUt_o : IsOpen U_t_all) (hUt_c : f1IsConic U_t_all)
    (hLift_t_all : OpModDomLiftsInto O2 (c1.affHom.base 0) j U_t_all (h1SymbolCone V_t1))
    (hP_an : f1ZIsAnalytic 0 U_t_all P_ij) (hP_unit : f1FirstUnitClass U_t_all P_ij)
    (hχ_cont : ContinuousOn χ V_t1) (hχ0 : χ ![q0'.1, q0'.2] = ![q0.1, q0.2])
    (hχ_maps : ∀ u ∈ V_t1, χ u ∈ V_s0 ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1))
        (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (u 0, u 1)))
    (hVs0_dsrc1 : h1SymbolCone V_s0 ⊆ opCompModDsrcV2 O1 O2 c1.affHom i j)
    (hVs0_dsrc2 : h1SymbolCone V_s0 ⊆ opCompModDsrcV2 O1 O2 c2.affHom i j)
    (hVt1_dtgt1 : h1SymbolCone V_t1 ⊆ opCompModDtgtV2 O1 O2 c1.affHom i j)
    (hVt1_dtgt2 : h1SymbolCone V_t1 ⊆ opCompModDtgtV2 O1 O2 c2.affHom i j)
    (hF_prop_vi : opModEqOn (h1SymbolCone V_t1) (c2.FMod i j (O1.tauMod 0 i R2.P.i u_sec))
      (opModSmul c_sc (O2.modAct (c1.affHom.base 0) j P_ij (c1.FMod i j (O1.tauMod 0 i R2.P.i u_sec))))) :
    c_sc = 1 := by
  let x2 := c1.affHom.base 0
  let σ0 := O1.modPatch i; let τ0 := O2.modPatch j
  let i2 := R2.P.i; let j2 := R2.P.j
  let σ2 := O1.modPatch i2; let τ2 := O2.modPatch j2
  let p2_2 : ℂ × ℂ := (R2.P.angle q2 0, R2.P.angle q2 1)
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hQhol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z) := by
    obtain ⟨W0, hW0, hWh⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hWh ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW0, trivial⟩
    exact ⟨k, (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev,
      hk_d.comp z ((differentiableAt_const (0 : MPt)).prodMk differentiableAt_id)⟩
  obtain ⟨W1_op, hW1_op_m, _, hW1_op⟩ := hO1.2.2.2.2.2.2.2.2.1
  have hSkyPhase1 := hW1_op 0 (mem_of_mem_nhds hW1_op_m)
  obtain ⟨W1_mod, hW1_mod_m, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_m)
  obtain ⟨W2_loc, hW2_loc_m, _, hW2_hol, hW2_loc⟩ := hLoc2
  have hQhol2 : ∀ ab1 ab2, IsAtlasHolOn O2.OY O2.phiY Set.univ (fun z : ℂ × ℂ => O2.Q x2 ab1 ab2 z) := by
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hW2_hol ab1 ab2 (x2, z) ⟨mem_of_mem_nhds hW2_loc_m, trivial⟩
    exact ⟨k, (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev,
      hk_d.comp z ((differentiableAt_const x2).prodMk differentiableAt_id)⟩
  have hW2_at := hW2_loc x2 (mem_of_mem_nhds hW2_loc_m)
  have hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 := hW2_at.1
  have hSkyPhase2 := hW2_at.2.1
  have hMod2 : OpIsLocallyStandardModuleAtV2 O2 x2 := hc1.2.1
  have hMod1_dom := hMod1.2.1
  have hMod2_dom := hMod2.2.1
  obtain ⟨W_aff, hW_aff_nbhd, _, hW_aff_maps, _⟩ := hEq.1.2
  have hArr1 := hc1.1
  have hQ1_Vsrc1 := hc1.2.2.1
  have hQ2_Vtgt1 := hc1.2.2.2.1
  have hTOp1 := hc1.2.2.2.2.2.1
  obtain ⟨cover1, hCov1_sky, hCov1_slit⟩ := hc1.2.2.2.2.2.2.2.2.2.2
  have hArr2 := hc2.1
  have hQ1_Vsrc2 := hc2.2.2.1
  have hQ2_Vtgt2 := hc2.2.2.2.1
  have hTOp2 := hc2.2.2.2.2.2.1
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  -- Pick R1 ∈ cover1 covering (τ0, q0')
  obtain ⟨R1, hR1_mem, w1, hSame_t01, hw1_mem⟩ := hCov1_sky τ0.1 τ0.2 q0'
  let i1 := R1.P.i; let j1 := R1.P.j
  let σ1 := O1.modPatch i1; let τ1 := O2.modPatch j1
  obtain ⟨q1, hq1_0, hq1_1, hq1_mem⟩ :
      ∃ q1 : H3ModQ, q1 0 = w1.1 ∧ q1 1 = w1.2 ∧ q1 ∈ R1.window :=
    ⟨![w1.1, w1.2], rfl, rfl, hw1_mem⟩
  let p1_2 : ℂ × ℂ := (R1.P.angle q1 0, R1.P.angle q1 1)
  have hR1_Ws := R1.P.spec.2.2.2.1
  have hR1_Wt := R1.P.spec.2.2.2.2.1
  have hR1_ang := R1.P.spec.2.2.2.2.2.2.2.1
  have hR2_Ws := R2.P.spec.2.2.2.1
  have hR2_Wt := R2.P.spec.2.2.2.2.1
  have hR2_ang := R2.P.spec.2.2.2.2.2.2.2.1
  -- Sky coincidences across charts 1, 0, 2
  have hSame_t10 : P1P1Same τ1.1 τ1.2 (q1 0, q1 1) τ0.1 τ0.2 q0' := by
    rw [show (q1 0, q1 1) = w1 from Prod.ext hq1_0 hq1_1]
    exact h4rf_p1p1Same_symm hSame_t01
  have hSame_t12 : P1P1Same τ1.1 τ1.2 (q1 0, q1 1) τ2.1 τ2.2 (q2 0, q2 1) :=
    h4rf_p1p1Same_trans hSame_t10 hSame_t02'
  have hMap0_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 σ0.1 σ0.2 q0) (O2.Q x2 τ0.1 τ0.2 q0') := by
    have h := (hχ_maps ![q0'.1, q0'.2] hq0'_Vt1).2; rwa [hχ0] at h
  have hMap1_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 σ1.1 σ1.2 p1_2) (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) := (hR1_ang q1 (R1.in_parent hq1_mem)).2.2
  have hMap2_c2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
      (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q x2 τ2.1 τ2.2 (q2 0, q2 1)) := by
    have h := (hR2_ang q2 (R2.in_parent hq2_mem)).2.2
    rw [← hbase0] at h; exact h
  have hMap2_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q x2 τ2.1 τ2.2 (q2 0, q2 1)) :=
    (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ2.1, σ2.2, p2_2, rfl⟩)).mpr hMap2_c2
  have hSame_src : ∀ {a1 b1 a2 b2 : Bool} {u1 u2 v1 v2 : ℂ × ℂ} {e1 f1 e2 f2 : Bool},
      P1P1Same e1 f1 v1 e2 f2 v2 →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 a1 b1 u1) (O2.Q x2 e1 f1 v1) →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 a2 b2 u2) (O2.Q x2 e2 f2 v2) →
      P1P1Same a1 b1 u1 a2 b2 u2 := fun ht hm1 hm2 => by
    have hst := hSky2.1 _ _ _ _ _ _ ht
    obtain ⟨r1, hr1s, hr1v, hr1m⟩ := (hbij1 _ _).mp hm1
    obtain ⟨r2, hr2s, hr2v, hr2m⟩ := (hbij1 _ _).mp hm2
    have hr12 := h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 hr1s) (h4rf_atlasSame_trans hAt2 hst hr2s)
    exact hSky1.2.1.1 _ _ _ _ _ _ (h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 hr1m)
      (h4rf_atlasSame_trans hAt1 (hArr1.2.2.2.2.2.2.2.1.1 r1 r2 hr1v hr2v hr12) hr2m))
  have hSame_s10 := hSame_src hSame_t10 hMap1_c1 hMap0_c1
  have hSame_s02 := hSame_src hSame_t02' hMap0_c1 hMap2_c1
  have hSame_s12 := h4rf_p1p1Same_trans hSame_s10 hSame_s02
  have hIn_s0 : AtlasInChart O1.OY (O1.Q 0 σ0.1 σ0.2 q0) i :=
    ((hMod1_dom i q0 1).mp (hVs0_dsrc1 ⟨hq0_Vs0, one_ne_zero⟩).1.1).2
  have hIn_t0 : AtlasInChart O2.OY (O2.Q x2 τ0.1 τ0.2 q0') j :=
    ((hMod2_dom j q0' 1).mp (hVt1_dtgt1 ⟨hq0'_Vt1, one_ne_zero⟩).1.1).2
  have hIn_s1 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p1_2) i1 :=
    ((hMod1_dom i1 p1_2 1).mp (hR1_Ws (show (p1_2, (1 : ℂ)) ∈ _ from ⟨by
      rw [show (![p1_2.1, p1_2.2] : H3ModQ) = R1.P.angle q1 from h4rf_fin2_eta _]
      exact (hR1_ang q1 (R1.in_parent hq1_mem)).1, one_ne_zero⟩)).1.1).2
  have hq1_ball : (![(q1 0, q1 1).1, (q1 0, q1 1).2] : H3ModQ) ∈
      Metric.ball ![R1.P.center.1, R1.P.center.2] R1.P.radius := by
    rw [h4rf_fin2_eta]; exact R1.in_parent hq1_mem
  have hIn_t1 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1 :=
    ((hMod2_dom j1 (q1 0, q1 1) 1).mp
      (hR1_Wt (show ((q1 0, q1 1), (1 : ℂ)) ∈ _ from ⟨hq1_ball, one_ne_zero⟩)).1.1).2
  have hIn_s2 : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p2_2) i2 :=
    ((hMod1_dom i2 p2_2 1).mp (hR2_Ws (show (p2_2, (1 : ℂ)) ∈ _ from ⟨by
      rw [show (![p2_2.1, p2_2.2] : H3ModQ) = R2.P.angle q2 from h4rf_fin2_eta _]
      exact (hR2_ang q2 (R2.in_parent hq2_mem)).1, one_ne_zero⟩)).1.1).2
  have hq2_ball : (![(q2 0, q2 1).1, (q2 0, q2 1).2] : H3ModQ) ∈
      Metric.ball ![R2.P.center.1, R2.P.center.2] R2.P.radius := by
    rw [h4rf_fin2_eta]; exact R2.in_parent hq2_mem
  have hIn_t2 : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (q2 0, q2 1)) j2 := by
    have h := (hR2_Wt (show ((q2 0, q2 1), (1 : ℂ)) ∈ _ from ⟨hq2_ball, one_ne_zero⟩)).1.1
    rw [← hbase0] at h; exact ((hMod2_dom j2 (q2 0, q2 1) 1).mp h).2
  have hIn_s_cross : ∀ {a b : Bool} {u : ℂ × ℂ} {a' b' : Bool} {u' : ℂ × ℂ} {k : ι},
      P1P1Same a b u a' b' u' → AtlasInChart O1.OY (O1.Q 0 a' b' u') k →
      AtlasInChart O1.OY (O1.Q 0 a b u) k := fun hs hk =>
    (h4rf_atlasInChart_of_same hAt1 (h4rf_atlasSame_symm hAt1 (hSky1.1 _ _ _ _ _ _ hs)) hk).1
  have hIn_t_cross : ∀ {a b : Bool} {u : ℂ × ℂ} {a' b' : Bool} {u' : ℂ × ℂ} {k : κ},
      P1P1Same a b u a' b' u' → AtlasInChart O2.OY (O2.Q x2 a' b' u') k →
      AtlasInChart O2.OY (O2.Q x2 a b u) k := fun hs hk =>
    (h4rf_atlasInChart_of_same hAt2 (h4rf_atlasSame_symm hAt2 (hSky2.1 _ _ _ _ _ _ hs)) hk).1
  -- Phase lifts around y1', y0', y1
  let y1 := atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p1_2) i1
  let y1' := atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1
  let y0' := atlasCoord O2.phiY (O2.Q x2 τ0.1 τ0.2 q0') j
  have hU_s1_3_mem : f1ContactToPhase y1 1 ∈ O1.O3Op i1 i i2 :=
    (hSkyPhase1 σ1.1 σ1.2 p1_2 1 one_ne_zero).2.2.1 i1 i i2 hIn_s1
      (hIn_s_cross hSame_s10 hIn_s0) (hIn_s_cross hSame_s12 hIn_s2)
  have hDt0_c2_mem : f1ContactToPhase y0' 1 ∈ opCompDov O1 O2 c2.affHom i i2 j j2 := by
    have hMap0_c2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
        (O1.Q 0 σ0.1 σ0.2 q0) (O2.Q (c2.affHom.base 0) τ0.1 τ0.2 q0') := by
      have h1 := (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ0.1, σ0.2, q0, rfl⟩)).mp hMap0_c1
      dsimp only [opToCalibratedAffine] at h1
      rw [← hbase0]; exact h1
    have hIn_t0' : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) τ0.1 τ0.2 q0') j := by
      rw [← hbase0]; exact hIn_t0
    have hIn_t2' : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) τ2.1 τ2.2 (q2 0, q2 1)) j2 := by
      rw [← hbase0]; exact hIn_t2
    have hMap2_c2' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
        (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q (c2.affHom.base 0) τ2.1 τ2.2 (q2 0, q2 1)) := by
      rw [← hbase0]; exact hMap2_c2
    have h := h4rf_c_sc_dov_mem hO1 hO2 hArr2 hSky1 (by rwa [← hbase0]) hSkyPhase1
      (by rwa [← hbase0]) hQ1_Vsrc2 hQ2_Vtgt2 hSame_s02 hSame_t02' hIn_s0 hIn_s2
      hIn_t0' hIn_t2' hMap0_c2 hMap2_c2'
    rw [← hbase0] at h; exact h
  have hDt1_c1_mem : f1ContactToPhase y1' 1 ∈ opCompDov O1 O2 c1.affHom i1 i j1 j :=
    h4rf_c_sc_dov_mem hO1 hO2 hArr1 hSky1 hSky2 hSkyPhase1 hSkyPhase2 hQ1_Vsrc1 hQ2_Vtgt1
      hSame_s10 hSame_t10 hIn_s1 hIn_s0 hIn_t1 hIn_t0 hMap1_c1 hMap0_c1
  obtain ⟨U_t0_ov, hUt0_o, hUt0_c, hUt0_sub_all, hUt0_sub_dov2, hUt0_mem⟩ :
      ∃ U : Set F1PhasePt, IsOpen U ∧ f1IsConic U ∧ U ⊆ U_t_all ∧
        U ⊆ opCompDov O1 O2 c2.affHom i i2 j j2 ∧ f1ContactToPhase y0' 1 ∈ U :=
    ⟨U_t_all ∩ opCompDov O1 O2 c2.affHom i i2 j j2,
     hUt_o.inter (hTOp2 i i2 j j2).1.2.1,
     fun q hq c hc => ⟨hUt_c q hq.1 c hc, (hTOp2 i i2 j j2).1.2.2.1 q hq.2 c hc⟩,
     Set.inter_subset_left, Set.inter_subset_right,
     ⟨(hLift_t_all.2.2.2.2.2.2 (q0', 1) ⟨hq0'_Vt1, one_ne_zero⟩).2, hDt0_c2_mem⟩⟩
  obtain ⟨U_t1_all, hUt1_all_o, hUt1_all_c, hUt1_sub_dov1, hUt1_sub_O3_2,
      hUt1_symp, hUt1_sub_dtgt1, hUt1_phase, hUt1_all_mem⟩ :=
    h4rf_c_sc_ut1 hO1 hO2 hSky2 hSkyPhase2 hArr1 hQ1_Vsrc1 hQ2_Vtgt1
      (hTOp1 i1 i j1 j).1.2.1 (hTOp1 i1 i j1 j).1.2.2.1
      hSame_t10 hSame_t12 hIn_s1 hIn_t0 hIn_t1 hIn_t2 hMap1_c1
      hUt0_o hUt0_c hUt0_mem hU_s1_3_mem hDt1_c1_mem
  obtain ⟨Vs1_0, Vt1_0, _, _, hVs1_0o, hVt1_0o, hp1_Vs1_0, hq1_Vt1_0, hVs1_0sub, hVt1_0sub, _, _, _, _⟩ :=
    (hCov1_slit R1 hR1_mem).1 q1 hq1_mem
  have hmk_ov_s : ∀ {a b : ι} {u v : ℂ × ℂ}, P1P1Same (O1.modPatch a).1 (O1.modPatch a).2 u
      (O1.modPatch b).1 (O1.modPatch b).2 v → AtlasInChart O1.OY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 u) a →
      AtlasInChart O1.OY (O1.Q 0 (O1.modPatch b).1 (O1.modPatch b).2 v) b →
      (u, (1 : ℂ)) ∈ opModDomOv O1 0 a b := fun {a b u v} hs ha hb => by
    have hC := h4rf_p1p1Coord_of_same hs; have hba := hIn_s_cross hs hb
    exact ⟨(hMod1_dom a u 1).mpr ⟨one_ne_zero, ha⟩, hC.1, hC.2.1, ha, hba,
      (hSkyPhase1 _ _ u 1 one_ne_zero).2.1 a b ha hba,
      by rw [hC.2.2]; exact (hMod1_dom b v 1).mpr ⟨one_ne_zero, hb⟩⟩
  have hmk_ov_t : ∀ {a b : κ} {u v : ℂ × ℂ}, P1P1Same (O2.modPatch a).1 (O2.modPatch a).2 u
      (O2.modPatch b).1 (O2.modPatch b).2 v → AtlasInChart O2.OY (O2.Q x2 (O2.modPatch a).1 (O2.modPatch a).2 u) a →
      AtlasInChart O2.OY (O2.Q x2 (O2.modPatch b).1 (O2.modPatch b).2 v) b →
      (u, (1 : ℂ)) ∈ opModDomOv O2 x2 a b := fun {a b u v} hs ha hb => by
    have hC := h4rf_p1p1Coord_of_same hs; have hba := hIn_t_cross hs hb
    exact ⟨(hMod2_dom a u 1).mpr ⟨one_ne_zero, ha⟩, hC.1, hC.2.1, ha, hba,
      (hSkyPhase2 _ _ u 1 one_ne_zero).2.1 a b ha hba,
      by rw [hC.2.2]; exact (hMod2_dom b v 1).mpr ⟨one_ne_zero, hb⟩⟩
  obtain ⟨d⟩ :=
    h4rf_c_sc_boxes hO1 hO2 hQhol1 hQhol2 hMod1 hMod2 hq1_mem hq2_mem
      hSame_s10 hSame_s02 hSame_s12 hSame_t10 hSame_t02' hSame_t12
      hIn_s0 hIn_t0 hIn_s1 hIn_t1 hIn_s2 hIn_t2 hIn_s_cross hIn_t_cross hmk_ov_s hmk_ov_t
      hU_s1_3_mem hUt0_o hUt0_mem hUt1_all_o hUt1_sub_O3_2 hUt1_all_mem
      hVs0_o hq0_Vs0 hVt1_o hq0'_Vt1 hχ_cont hχ0
      hVs1_0o hVt1_0o hp1_Vs1_0 hq1_Vt1_0 hVs1_0sub hVt1_0sub
      hBs2_o hBt2_o hp2_Bs2 hq2_Bt2 hBs2_sub hBt2_sub
  exact h4rf_c_sc_lifts hO1 hO2 hMod1 hMod2 hStdT hbase0 hCt hc1 hc2 hEq
    (hCov1_slit R1 hR1_mem) hR2_slit hq1_mem hq2_mem hSame_s12 hSame_t12
    hIn_s1 hIn_s2 hIn_t1 hIn_t2 hMap1_c1 hMap2_c1 hMap2_c2
    hVs1_0sub hVt1_0sub hBs2_sub hBt2_sub hLs2 hLt2 hBs2_ov0 hOv_s02_pre hVs0_pre
    hu_an hu_ne hLift_t_all hP_an hP_unit hχ_maps hVs0_dsrc1 hVs0_dsrc2 hVt1_dtgt1 hVt1_dtgt2 hF_prop_vi
    hUt0_o hUt0_c hUt0_sub_all hUt0_sub_dov2
    hUt1_all_o hUt1_all_c hUt1_sub_dov1 hUt1_sub_O3_2 hUt1_symp hUt1_sub_dtgt1 hUt1_phase d

/-! ### 4. Module Intertwiner `c2.FMod i j v = O2.modAct x2 j (P i j) (c1.FMod i j v)` -/

private lemma h4rf_mod_eq
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
      (fun _ => c1.affHom.base 0) rt}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
      (fun _ => c2.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0))
    (hStdT : h4RootSliceStandardAtV1 Ct1)
    (hCt : ∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 Cs Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c2 Cs Ct2)
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin))
    (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym)
    (hWop_o : ∀ i j, IsOpen (W_op i j))
    (hWop_c : ∀ i j, f1IsConic (W_op i j))
    (hWop_sub : ∀ i j, W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j)
    (hWop_phase : ∀ i j, ∀ q ∈ W_op i j,
      opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q)
    (hP_an : ∀ i j, f1ZIsAnalytic 0 (W_op i j) (P i j))
    (hP_unit : ∀ i j, f1FirstUnitClass (W_op i j) (P i j))
    (hP_ul : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne)
    (hP_ur : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne)
    (hP_conj : ∀ i j (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
      Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (c2.kOp i j A)
          (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))))
    (i : ι) (j : κ)
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ))
    (hP1 : OpCompModPair O1 O2 c1.affHom i j W_src W_tgt)
    (hP2 : OpCompModPair O1 O2 c2.affHom i j W_src W_tgt)
    (hWt_sub : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
      f1ContactToPhase (atlasCoord O2.phiY
        (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j) pt'.2 ∈ W_op i j})
    (d : ℤ) (v : OpModSec) (hv : opModIsAnalytic d W_src v) :
    opModEqOn W_tgt (c2.FMod i j v) (O2.modAct (c1.affHom.base 0) j (P i j) (c1.FMod i j v)) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hDarb1 := hO1.2.2.2.1
  have hDarb2 := hO2.2.2.2.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ b, IsOpen (O2.UOp b) ∧ f1IsConic (O2.UOp b) ∧ O2.UOp b ⊆ f1ConicSector :=
    fun b => ⟨(hO2.1.1 b).1, (hO2.1.1 b).2, (hO2.2.2.2.2.1 b).1⟩
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 :=
    hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z) := by
    obtain ⟨W, hW0, hWh⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hWh ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW0, trivial⟩
    refine ⟨k, ?_, ?_⟩
    · exact (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev
    · exact hk_d.comp z ((differentiableAt_const (0 : MPt)).prodMk differentiableAt_id)
  have hStd1 : OpIsLocallyStandardModuleAtV2 O1 0 := by
    obtain ⟨W, hW0, _, hStd, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hStd 0 (mem_of_mem_nhds hW0)
  have hStd2 : OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0) := hc1.2.1
  have hbase0 : c1.affHom.base 0 = c2.affHom.base 0 := hEq.1.1.self_of_nhds
  obtain ⟨W, hW_nbhd, _hW_sub, hW_maps, _hW_unit⟩ := hEq.1.2
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hc1.1.2.2.2.2.2.2.2.2.1 p q, hc1.1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := h4rf_opComp_cont_and_smul hAt1 hAt2 (fun b => (hO2.2.2.2.2.1 b).1)
    hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
    hc1.1.2.2.2.2.2.1.1 (fun a' b' => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a' b').1) i j
  intro k pt' hpt'
  let x2 := c1.affHom.base 0
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  let q0' := pt'.1
  have hpt'_ne : pt'.2 ≠ 0 := (hP1.2.2.2.2.1 pt' hpt').1
  have hq0'_Wt : (q0', (1 : ℂ)) ∈ W_tgt := by
    have h1 := (hP1.2.2.2.2.1 pt' hpt').2 pt'.2⁻¹ (inv_ne_zero hpt'_ne)
    rwa [inv_mul_cancel₀ hpt'_ne] at h1
  obtain ⟨q0, hq0_Ws, hmaps0⟩ := hP1.2.2.2.2.2.2 (q0', (1 : ℂ)) hq0'_Wt
  have hq0'_dtgt : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 c1.affHom i j :=
    hP1.2.2.2.2.2.1 hq0'_Wt
  have hq0_dsrc : (q0, (1 : ℂ)) ∈ opCompModDsrc O1 O2 c1.affHom i j :=
    (hP1.2.2.1 hq0_Ws).1
  -- Build rooted test section on an open base B_s0_pre ∋ ![q0.1, q0.2]
  obtain ⟨R2, q2, B_s2, B_t2, B_s0_pre, Us2, Ut2, u_sec,
    hR2_slit, hq2_mem, hSame_t02', hBs2_o, hBt2_o, hBs0_pre_o,
    hp2_Bs2, hq2_Bt2, hq0_Bs0_pre, hBs2_sub, hBt2_sub, hMap2, hMapInv2,
    hLs2, hLt2, hBs2_ov0, hOv_s02_pre, hu_an, hvi_an, hu_ne⟩ :=
    h4rf_build_test_section hO1 hO2 hLoc2 hbase0 hc1 hc2 hEq hq0_dsrc.2.1 hq0'_dtgt.1.2.1 hmaps0
  -- Invert local straightenings at (O1, 0, i, q0) and (O2, x2, j, q0')
  obtain ⟨V1, rZ1, rTh1, U1, phi1, phi1Inv, st1, st1Inv, iso1, iso1Inv,
    hV1o, _, hq0V1, hrZ1, hrTh1, hV1_dom, hU1o, hU1c, hU1_sub, _,
    hphi1_an, hphi1Inv_an, hphi1_maps, hphi1Inv_maps, hphi1_l, hphi1_r,
    hphi1_hom, hphi1Inv_hom, hphi1_1f, hphi1_lam,
    hst1_sl, hst1Inv_sl, hst1_l, hst1_r, hiso1⟩ :=
    hC2b1.1.1 ι O1 0 i q0 (fun a => (hO1.2.2.2.2.1 a).1) hStd1 hq0_dsrc.1
  obtain ⟨V2, rZ2, rTh2, U2, phi2, phi2Inv, st2, st2Inv, iso2, iso2Inv,
    hV2o, _, hq0'V2, hrZ2, hrTh2, hV2_dom, hU2o, hU2c, hU2_sub, _,
    hphi2_an, hphi2Inv_an, hphi2_maps, hphi2Inv_maps, hphi2_l, hphi2_r,
    hphi2_hom, hphi2Inv_hom, hphi2_1f, hphi2_lam,
    hst2_sl, hst2Inv_sl, hst2_l, hst2_r, hiso2⟩ :=
    hC2b1.1.1 κ O2 x2 j q0' (fun b => (hO2.2.2.2.2.1 b).1) hStd2 hq0'_dtgt.1.1
  have hnear : ∀ᶠ q' in 𝓝 q0', ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 ab1 ab2 z) (O2.Q x2 τ.1 τ.2 q') := by
    have hev : ∀ᶠ q' in 𝓝 q0', (q', (1 : ℂ)) ∈ W_tgt :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hP1.2.2.2.1.mem_nhds hq0'_Wt)
    filter_upwards [hev] with q' hq'
    obtain ⟨q, _, hm⟩ := hP1.2.2.2.2.2.2 (q', (1 : ℂ)) hq'
    exact ⟨σ.1, σ.2, q, hm⟩
  obtain ⟨r_s, r_t, rZ_s, rTh_s, rZ_t, rTh_t, U_s_loc, U_t_loc, χ, χInv, lam, _,
    hr_s, hr_t, hrZ_s, hrZ_s_le, hrTh_s, hrTh_s_le, hrZ_t, hrZ_t_le, hrTh_t, hrTh_t_le,
    hVs_V1, hVt_V2, hUs_o, hUs_c, hUs_U1, hUt_o, hUt_c, hUt_sub,
    hphi1_Us, hphi2_Ut, hOp_Ut_Us, hOpInv_Us_Ut, hOp_lr, hOp_rl,
    hΦc_an, _, hχ_an, hχInv_an, _, _, hVt_props, hVs_props,
    hΦc_maps, _, _, hΦc_hom, _, hΦc_lam⟩ :=
    hC2b1.2.2 ι κ O1 O2 c1.affHom i j q0 q0' V1 V2 rZ1 rTh1 rZ2 rTh2 U1 U2 phi1 phi1Inv phi2 phi2Inv
      hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o
      hStd1 hStd2 hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
      (fun a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1
      hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
      hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
      hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps
      hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam
      hq0'_dtgt hq0_dsrc hmaps0 hnear
  -- Note χ ![q0'.1, q0'.2] = ![q0.1, q0.2] by IsSkyEmbedding
  have hχ0 : χ ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
    have hm1 := (hVt_props ![q0'.1, q0'.2] (Metric.mem_ball_self hr_t)).2.2.2.2.2.2.2
    have hqeq := h4rf_sky_preimage_unique hAt1 hAt2 hSky1 hc1.1.2.2.2.2.2.2.2.1 hbij1 hm1 hmaps0
    ext a; fin_cases a
    · exact congrArg Prod.fst hqeq
    · exact congrArg Prod.snd hqeq
  have hχInv0 : χInv ![q0.1, q0.2] = ![q0'.1, q0'.2] := by
    rw [← hχ0]; exact (hVt_props ![q0'.1, q0'.2] (Metric.mem_ball_self hr_t)).2.1
  -- Shrink convex open ball V_s0 ⊆ B_s0_pre around q0 and matched open V_t1 = V_t0 ∩ χ ⁻¹' V_s0 around q0'
  have hWs_ev : ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ W_src := by
    have hc : Continuous (fun q : H3ModQ => ((q 0, q 1), (1 : ℂ))) :=
      ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
    exact hc.continuousAt.eventually (hP1.1.mem_nhds hq0_Ws)
  have hWt_ev : ∀ᶠ q' in 𝓝 (![q0'.1, q0'.2] : H3ModQ), ((q' 0, q' 1), (1 : ℂ)) ∈ W_tgt := by
    have hc : Continuous (fun q' : H3ModQ => ((q' 0, q' 1), (1 : ℂ))) :=
      ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
    exact hc.continuousAt.eventually (hP1.2.2.2.1.mem_nhds hq0'_Wt)
  obtain ⟨r_t0, hr_t0, hr_t0_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)) hWt_ev)
  obtain ⟨r_s0, hr_s0, hr_s0_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_s))
      (Filter.inter_mem (hBs0_pre_o.mem_nhds hq0_Bs0_pre)
        (Filter.inter_mem hWs_ev ((hχInv_an ![q0.1, q0.2] (Metric.mem_ball_self hr_s)).continuousAt.eventually
          (by rw [hχInv0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t0))))))
  let V_s0 : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s0
  let V_t0 : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t0
  let V_t1 : Set H3ModQ := V_t0 ∩ χ ⁻¹' V_s0
  let W_s0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s0 ∧ pt.2 ≠ 0}
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0}
  have hVs0_sub : V_s0 ⊆ Metric.ball ![q0.1, q0.2] r_s := fun q hq => (hr_s0_sub hq).1
  have hVs0_pre : V_s0 ⊆ B_s0_pre := fun q hq => (hr_s0_sub hq).2.1
  have hVt0_sub : V_t0 ⊆ Metric.ball ![q0'.1, q0'.2] r_t := fun q hq => (hr_t0_sub hq).1
  have hVt1_o : IsOpen V_t1 :=
    (hχ_an.continuousOn.mono hVt0_sub).isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hVt1_sub : V_t1 ⊆ Metric.ball ![q0'.1, q0'.2] r_t := Set.inter_subset_left.trans hVt0_sub
  have hq0'_Vt1 : (![q0'.1, q0'.2] : H3ModQ) ∈ V_t1 :=
    ⟨Metric.mem_ball_self hr_t0, by change χ ![q0'.1, q0'.2] ∈ V_s0; rw [hχ0]; exact Metric.mem_ball_self hr_s0⟩
  have hWs0_sub : W_s0 ⊆ W_src := fun pt hpt => by
    have h1 := (hr_s0_sub hpt.1).2.2.1
    have h2 := (hP1.2.1 _ h1).2 pt.2 hpt.2
    have hpt_eq : ((![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1), pt.2) = pt :=
      Prod.ext (Prod.ext rfl rfl) rfl
    rwa [mul_one, hpt_eq] at h2
  have hWt1_sub : W_t1 ⊆ W_tgt := fun pt hpt => by
    have h1 := (hr_t0_sub hpt.1.1).2
    have h2 := (hP1.2.2.2.2.1 _ h1).2 pt.2 hpt.2
    have hpt_eq : ((![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1), pt.2) = pt :=
      Prod.ext (Prod.ext rfl rfl) rfl
    rwa [mul_one, hpt_eq] at h2
  have hWs0_o : IsOpen W_s0 := h4rf_isOpen_opCone Metric.isOpen_ball
  have hWt1_o : IsOpen W_t1 := h4rf_isOpen_opCone hVt1_o
  have hWs0_c : ∀ pt ∈ W_s0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s0 :=
    fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hWt1_c : ∀ pt ∈ W_t1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_t1 :=
    fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  -- (W_s0, W_t1) is an OpCompModBiPair for c1 and an OpCompModPair for c2
  have hBi1 : OpCompModBiPair O1 O2 c1.affHom i j W_s0 W_t1 := by
    refine ⟨⟨hWs0_o, hWs0_c, hWs0_sub.trans hP1.2.2.1, hWt1_o, hWt1_c, hWt1_sub.trans hP1.2.2.2.2.2.1, ?_⟩, ?_⟩
    · intro pt hpt
      have hp := hVt_props ![pt.1.1, pt.1.2] (hVt1_sub hpt.1)
      exact ⟨(χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1),
        ⟨by rw [h4rf_fin2_eta]; exact hpt.1.2, hpt.2⟩, hp.2.2.2.2.2.2.2⟩
    · intro pt hpt
      let q' := χInv ![pt.1.1, pt.1.2]
      have hq'_t0 : q' ∈ V_t0 := (hr_s0_sub hpt.1).2.2.2
      have hχ_q' : χ q' = ![pt.1.1, pt.1.2] := (hVs_props ![pt.1.1, pt.1.2] (hVs0_sub hpt.1)).2
      have hp := hVt_props q' (hVt0_sub hq'_t0)
      refine ⟨(q' 0, q' 1), ⟨⟨by rw [h4rf_fin2_eta]; exact hq'_t0,
        by change χ ![q' 0, q' 1] ∈ V_s0; rw [h4rf_fin2_eta, hχ_q']; exact hpt.1⟩, hpt.2⟩, ?_⟩
      have h1 := hp.2.2.2.2.2.2.2
      have heq1 : (χ q' 0, χ q' 1) = pt.1 := by rw [hχ_q']; exact Prod.ext rfl rfl
      rwa [heq1] at h1
  have hPair2 : OpCompModPair O1 O2 c2.affHom i j W_s0 W_t1 := by
    refine ⟨hWs0_o, hWs0_c, hWs0_sub.trans hP2.2.2.1, hWt1_o, hWt1_c, hWt1_sub.trans hP2.2.2.2.2.2.1, ?_⟩
    intro pt hpt
    obtain ⟨q, hq, hm1⟩ := hBi1.1.2.2.2.2.2.2 pt hpt
    refine ⟨q, hq, ?_⟩
    rw [← hbase0]
    exact (hW_maps _ _ (hW_nbhd.2 _ ⟨σ.1, σ.2, q, rfl⟩)).mp hm1
  -- Common conic open U_t_all ⊆ U_t_loc ∩ W_op i j lifting W_t1
  let U_t_all : Set F1PhasePt := U_t_loc ∩ W_op i j
  have hUt_all_o : IsOpen U_t_all := hUt_o.inter (hWop_o i j)
  have hUt_all_c : f1IsConic U_t_all := fun q hq c hc => ⟨hUt_c q hq.1 c hc, hWop_c i j q hq.2 c hc⟩
  have hLift_t_all : OpModDomLiftsInto O2 x2 j U_t_all W_t1 := by
    refine ⟨hUt_all_o, hUt_all_c, Set.inter_subset_left.trans (hUt_sub.trans (Set.inter_subset_left.trans hU2_sub)),
      hWt1_o, hWt1_c, fun pt hpt => (hP1.2.2.2.2.2.1 (hWt1_sub hpt)).1.1, fun pt hpt => ?_⟩
    have hIn := (hP1.2.2.2.2.2.1 (hWt1_sub hpt)).1.2.1
    refine ⟨hIn, ?_, (hWt_sub (hWt1_sub hpt)).2⟩
    have hT : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ h3Tube (Metric.ball ![q0'.1, q0'.2] r_t) rZ_t rTh_t :=
      ⟨hpt.2, hVt1_sub hpt.1, by simp [hrZ_t], by simp [hrTh_t], by simp [hrTh_t]⟩
    obtain ⟨t2, ht2, hphi2_eq⟩ := hphi2_lam ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt)
      ⟨⟨hT.1, hVt_V2 hT.2.1, hT.2.2.1.trans_le hrZ_t_le,
        hT.2.2.2.1.trans_le hrTh_t_le, hT.2.2.2.2.trans_le hrTh_t_le⟩, ⟨rfl, rfl, rfl, hpt.2⟩⟩
    have hm := hphi2_Ut hT
    have hphi2_eq' : phi2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 pt.1) j) t2 := hphi2_eq
    rw [hphi2_eq'] at hm
    have hsc := hUt_c _ hm (pt.2 * t2⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht2))
    rw [h4rf_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t2⁻¹ * t2 = pt.2 := by field_simp [ht2]
    rwa [hmul] at hsc
  -- Local operator maps and conjugated module morphisms G1, G2, G1Inv on (W_s0, W_t1)
  let T_s0 : Set F1PhasePt := h3Tube V_s0 rZ_s rTh_s
  let U_s0 : Set F1PhasePt := U_s_loc ∩ phi1Inv ⁻¹' T_s0
  have hUs0_o : IsOpen U_s0 :=
    (hphi1Inv_an.continuousOn.mono hUs_U1).isOpen_inter_preimage hUs_o (h4rf_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
  have hUs0_c : f1IsConic U_s0 := fun q hq c hc =>
    ⟨hUs_c q hq.1 c hc, by
      change phi1Inv (q.1, c • q.2) ∈ T_s0
      rw [hphi1Inv_hom q (hUs_U1 hq.1) c hc]
      exact h4rf_isConic_h3Tube V_s0 rZ_s rTh_s _ hq.2 c hc⟩
  have hTs0_sub : T_s0 ⊆ h3Tube (Metric.ball ![q0.1, q0.2] r_s) rZ_s rTh_s :=
    fun q hq => ⟨hq.1, hVs0_sub hq.2.1, hq.2.2⟩
  have hTs0_sub1 : T_s0 ⊆ h3Tube V1 rZ1 rTh1 := fun q hq =>
    ⟨hq.1, hVs_V1 (hVs0_sub hq.2.1), hq.2.2.1.trans_le hrZ_s_le,
      hq.2.2.2.1.trans_le hrTh_s_le, hq.2.2.2.2.trans_le hrTh_s_le⟩
  have hphi1_Us0 : Set.MapsTo phi1 T_s0 U_s0 := fun q hq =>
    ⟨hphi1_Us (hTs0_sub hq), by change phi1Inv (phi1 q) ∈ T_s0; rw [hphi1_l q (hTs0_sub1 hq)]; exact hq⟩
  have hLift_s0 : OpModDomLiftsInto O1 0 i U_s0 W_s0 := by
    refine ⟨hUs0_o, hUs0_c, Set.inter_subset_left.trans (hUs_U1.trans hU1_sub),
      hWs0_o, hWs0_c, fun pt hpt => (hP1.2.2.1 (hWs0_sub hpt)).1.1, fun pt hpt => ?_⟩
    have hIn := (hP1.2.2.1 (hWs0_sub hpt)).1.2.1
    refine ⟨hIn, ?_⟩
    have hT : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ T_s0 :=
      ⟨hpt.2, hpt.1, by simp [hrZ_s], by simp [hrTh_s], by simp [hrTh_s]⟩
    obtain ⟨t1, ht1, hphi1_eq⟩ := hphi1_lam ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt)
      ⟨hTs0_sub1 hT, ⟨rfl, rfl, rfl, hpt.2⟩⟩
    have hm := hphi1_Us0 hT
    have hphi1_eq' : phi1 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 pt.1) i) t1 := hphi1_eq
    rw [hphi1_eq'] at hm
    have hsc := hUs0_c _ hm (pt.2 * t1⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht1))
    rw [h4rf_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t1⁻¹ * t1 = pt.2 := by field_simp [ht1]
    rwa [hmul] at hsc
  -- Local sub-tubes around any w' ∈ V_t1 for pointwise intertwining
  have hloc_w' : ∀ w' : ℂ × ℂ, (![w'.1, w'.2] : H3ModQ) ∈ V_t1 →
      ∃ (V_w : Set H3ModQ) (r_w : ℝ) (U_w : Set F1PhasePt),
        IsOpen V_w ∧ V_w ⊆ V_t1 ∧ (![w'.1, w'.2] : H3ModQ) ∈ V_w ∧
        0 < r_w ∧ r_w ≤ rZ_t ∧ r_w ≤ rTh_t ∧
        IsOpen U_w ∧ f1IsConic U_w ∧ U_w ⊆ U_t_all ∧
        Set.MapsTo phi2 (h3Tube V_w r_w r_w) U_w ∧
        Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) U_w U_s0 ∧
        OpModDomLiftsInto O2 x2 j U_w {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_w ∧ pt.2 ≠ 0} := by
    intro w' hw'
    let pt_w : F1PhasePt := (![0, w'.1, w'.2], ![1, 0, 0])
    have hpt_w_phi2 : phi2 pt_w ∈ U_t_all := by
      obtain ⟨t2, ht2, heq⟩ := hphi2_lam pt_w ⟨⟨one_ne_zero, hVt_V2 (hVt1_sub hw'),
        by simp [pt_w, hrZ2], by simp [pt_w, hrTh2], by simp [pt_w, hrTh2]⟩, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
      have hl := (hLift_t_all.2.2.2.2.2.2 (w', (1 : ℂ)) ⟨hw', one_ne_zero⟩).2
      have hsc := hUt_all_c _ hl t2 ht2
      rw [h4rf_f1ContactToPhase_smul, mul_one] at hsc
      have heq' : phi2 pt_w = f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 w') j) t2 := heq
      rwa [← heq'] at hsc
    have hpt_w_Φ : phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt_w)) ∈ T_s0 := by
      have hpt_eq : pt_w = (![0, (![w'.1, w'.2] : H3ModQ) 0, (![w'.1, w'.2] : H3ModQ) 1], ![1, 0, 0]) := rfl
      change (fun pt => phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt))) pt_w ∈ T_s0
      rw [hpt_eq, hΦc_lam ![w'.1, w'.2] (hVt1_sub hw') 1 one_ne_zero, mul_one]
      exact ⟨(hVt_props ![w'.1, w'.2] (hVt1_sub hw')).2.2.1,
        by change (![χ ![w'.1, w'.2] 0, χ ![w'.1, w'.2] 1] : H3ModQ) ∈ V_s0; rw [h4rf_fin2_eta]; exact hw'.2,
        by simp [hrZ_s], by simp [hrTh_s], by simp [hrTh_s]⟩
    have hPre_o : IsOpen (h3Tube V_t1 rZ_t rTh_t ∩ phi2 ⁻¹' U_t_all ∩
        (fun pt => phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt))) ⁻¹' T_s0) := by
      have hT1o : IsOpen (h3Tube V_t1 rZ_t rTh_t) := h4rf_isOpen_h3Tube hVt1_o rZ_t rTh_t
      have hsub_t : h3Tube V_t1 rZ_t rTh_t ⊆ h3Tube (Metric.ball ![q0'.1, q0'.2] r_t) rZ_t rTh_t :=
        fun q hq => ⟨hq.1, hVt1_sub hq.2.1, hq.2.2⟩
      have hsub_2 : h3Tube V_t1 rZ_t rTh_t ⊆ h3Tube V2 rZ2 rTh2 := fun q hq =>
        ⟨hq.1, hVt_V2 (hVt1_sub hq.2.1), hq.2.2.1.trans_le hrZ_t_le,
          hq.2.2.2.1.trans_le hrTh_t_le, hq.2.2.2.2.trans_le hrTh_t_le⟩
      have h1 := (hphi2_an.continuousOn.mono hsub_2).isOpen_inter_preimage hT1o hUt_all_o
      exact (hΦc_an.continuousOn.mono (Set.inter_subset_left.trans hsub_t)).isOpen_inter_preimage
        h1 (h4rf_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
    have hpt_w_mem : pt_w ∈ h3Tube V_t1 rZ_t rTh_t ∩ phi2 ⁻¹' U_t_all ∩
        (fun pt => phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt))) ⁻¹' T_s0 :=
      ⟨⟨⟨one_ne_zero, hw', by simp [pt_w, hrZ_t], by simp [pt_w, hrTh_t], by simp [pt_w, hrTh_t]⟩,
        hpt_w_phi2⟩, hpt_w_Φ⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp hPre_o pt_w hpt_w_mem
    obtain ⟨r_v, hr_v, hr_v_sub⟩ := Metric.isOpen_iff.mp hVt1_o ![w'.1, w'.2] hw'
    let r_w : ℝ := min (min r0 r_v) (min rZ_t rTh_t)
    have hr_w : 0 < r_w := by positivity
    let V_w : Set H3ModQ := Metric.ball ![w'.1, w'.2] r_w
    let U_w : Set F1PhasePt := U_t_all ∩ (opCompPhaseMap O1 c1.affHom i j) ⁻¹' U_s0
    have hUw_o : IsOpen U_w :=
      (hgood1.1.mono fun _ h => (hUt_sub h.1).2).isOpen_inter_preimage hUt_all_o hUs0_o
    have hUw_c : f1IsConic U_w := fun q hq c hc =>
      ⟨hUt_all_c q hq.1 c hc, by
        change opCompPhaseMap O1 c1.affHom i j (q.1, c • q.2) ∈ U_s0
        rw [hgood1.2 q (hUt_sub hq.1.1).2 c hc]
        exact hUs0_c _ hq.2 c hc⟩
    have hVw_sub : V_w ⊆ V_t1 :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v_sub
    have hphi2_Uw : Set.MapsTo phi2 (h3Tube V_w r_w r_w) U_w := fun q hq => by
      have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt_w < r0 := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm, pi_norm_lt_iff hr0]
          intro a; fin_cases a
          · simpa [pt_w] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · have h1 := (norm_le_pi_norm (h3BaseQ q - ![w'.1, w'.2]) 0).trans_lt
              (by simpa [V_w, Metric.mem_ball, dist_eq_norm] using hq.2.1)
            simpa [h3BaseQ, pt_w] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · have h1 := (norm_le_pi_norm (h3BaseQ q - ![w'.1, w'.2]) 1).trans_lt
              (by simpa [V_w, Metric.mem_ball, dist_eq_norm] using hq.2.1)
            simpa [h3BaseQ, pt_w] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · rw [dist_eq_norm, pi_norm_lt_iff hr0]
          intro a; fin_cases a
          · simp [pt_w, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr0]
          · simpa [pt_w, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
              hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · simpa [pt_w, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
              hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h1 := hr0_sub hq1_dist
      have hEq1 : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
        Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
      have hT1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ h3Tube V2 rZ2 rTh2 :=
        ⟨h1.1.1.1, hVt_V2 (hVt1_sub h1.1.1.2.1), h1.1.1.2.2.1.trans_le hrZ_t_le,
          h1.1.1.2.2.2.1.trans_le hrTh_t_le, h1.1.1.2.2.2.2.trans_le hrTh_t_le⟩
      have hhom := hphi2_hom _ hT1 (q.2 0) hq.1
      rw [hEq1] at hhom; rw [hhom]
      exact hUw_c _ ⟨h1.1.2, hOp_Ut_Us h1.1.2.1, h1.2⟩ (q.2 0) hq.1
    refine ⟨V_w, r_w, U_w, Metric.isOpen_ball, hVw_sub, Metric.mem_ball_self hr_w,
      hr_w, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      hUw_o, hUw_c, Set.inter_subset_left, hphi2_Uw, fun _ h => h.2, ?_⟩
    refine ⟨hUw_o, hUw_c, Set.inter_subset_left.trans hLift_t_all.2.2.1,
      h4rf_isOpen_opCone Metric.isOpen_ball,
      fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
      fun pt hpt => hLift_t_all.2.2.2.2.2.1 ⟨hVw_sub hpt.1, hpt.2⟩, fun pt hpt => ?_⟩
    refine ⟨(hLift_t_all.2.2.2.2.2.2 pt ⟨hVw_sub hpt.1, hpt.2⟩).1, ?_⟩
    have hT : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ h3Tube V_w r_w r_w :=
      ⟨hpt.2, hpt.1, by simp [hr_w], by simp [hr_w], by simp [hr_w]⟩
    obtain ⟨t2, ht2, heq⟩ := hphi2_lam ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt)
      ⟨⟨hpt.2, hVt_V2 (hVt1_sub (hVw_sub hpt.1)),
        by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩, ⟨rfl, rfl, rfl, hpt.2⟩⟩
    have hm := hphi2_Uw hT
    have heq' : phi2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 pt.1) j) t2 := heq
    rw [heq'] at hm
    have hsc := hUw_c _ hm (pt.2 * t2⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht2))
    rw [h4rf_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t2⁻¹ * t2 = pt.2 := by field_simp [ht2]
    rwa [hmul] at hsc
  -- Define G1, G2, G1Inv and psi_st
  rcases hStd1 with ⟨_, _, _, _, _, hStd1_an, _⟩
  rcases hStd2 with ⟨_, _, _, _, hStd2_c, hStd2_an, hStd2_one, hStd2_mul, _, _,
    hStd2_madd, hStd2_msmul, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨inv1, hinv1⟩ := (hc1.2.2.2.2.2.2.2.1 i j).2.1
  let psi_st : F1ZSym → F1ZSym := fun Q => st2 (c2.kOp i j (st1Inv Q))
  let G1 : OpModSec → OpModSec := fun u => iso2 (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))
  let G2 : OpModSec → OpModSec := fun u => iso2 (c2.FMod i j (iso1Inv u))
  let G1Inv : OpModSec → OpModSec := fun w => iso1 (inv1 (O2.modAct x2 j (f1ZAdjoint 0 (P i j)) (iso2Inv w)))
  have hi1 := hiso1 V_s0 Metric.isOpen_ball (hVs0_sub.trans hVs_V1)
  have hi2 := hiso2 V_t1 hVt1_o (hVt1_sub.trans hVt_V2)
  have hP_an_all : f1ZIsAnalytic 0 U_t_all (P i j) :=
    h4rf_f1ZIsAnalytic_mono hUt_all_o hUt_all_c Set.inter_subset_right (hP_an i j)
  have hPa_an_all : f1ZIsAnalytic 0 U_t_all (f1ZAdjoint 0 (P i j)) :=
    h4rf_f1ZAdjoint_analytic hF1 hP_an_all
  have hF1_m := (hc1.2.2.2.2.2.2.2.1 i j).1 W_s0 W_t1 hBi1.1
  have hF2_m := (hc2.2.2.2.2.2.2.2.1 i j).1 W_s0 W_t1 hPair2
  have hinv1_m := hinv1 W_s0 W_t1 hBi1
  have hG1_an : ∀ d0 u, opModIsAnalytic d0 W_s0 u → opModIsAnalytic d0 W_t1 (G1 u) := fun d0 u hu => by
    have h1 := hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2
    have h2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all h1
    rw [zero_add] at h2
    exact (hi2.2.2.2.1 d0 _ h2).1
  have hG2_an : ∀ d0 u, opModIsAnalytic d0 W_s0 u → opModIsAnalytic d0 W_t1 (G2 u) := fun d0 u hu =>
    (hi2.2.2.2.1 d0 _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2)).1
  have hG1_semi : h4IsOpModSemiOn T_s0 W_s0 W_t1 h4GermStdModAct h4GermStdModAct psi_st G1 := by
    refine ⟨fun d0 m1 m2 h1 h2 heq => ?_, fun d0 m1 m2 h1 h2 => ?_,
      fun d0 s u hu => ?_, hG1_an, fun m d0 Q u hQ hu => ?_⟩
    · have ha1 := hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m1 h1).2
      have ha2 := hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m2 h2).2
      have hb1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all ha1
      have hb2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all ha2
      rw [zero_add] at hb1 hb2
      exact (hi2.1 d0 _ _ hb1 hb2 (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _
        hLift_t_all hP_an_all hP_an_all ha1 ha2 (h4rf_f1ZEqOn_refl _ _)
        (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 m1 h1).2 (hi1.2.2.2.1 d0 m2 h2).2 (hi1.1 d0 m1 m2 h1 h2 heq).2))).1
    · have ha1 := (hi1.2.2.2.1 d0 m1 h1).2
      have ha2 := (hi1.2.2.2.1 d0 m2 h2).2
      have hf1 := hF1_m.2.2.2 d0 _ ha1
      have hf2 := hF1_m.2.2.2 d0 _ ha2
      have hp1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf1
      have hp2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf2
      rw [zero_add] at hp1 hp2
      have hsum := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
        (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_add h1 h2)).2)
      rw [zero_add] at hsum
      have heq1 : opModEqOn W_t1
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (opModAdd m1 m2))))
          (opModAdd (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv m1)))
            (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv m2)))) :=
        h4rf_opModEqOn_trans
          (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
            (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_add h1 h2)).2)
            (h4rf_opModIsAnalytic_add hf1 hf2) (h4rf_f1ZEqOn_refl _ _)
            (h4rf_opModEqOn_trans
              (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_add h1 h2)).2
                (h4rf_opModIsAnalytic_add ha1 ha2) (hi1.2.1 d0 m1 m2 h1 h2).2)
              (hF1_m.2.1 d0 _ _ ha1 ha2)))
          (hStd2_madd j U_t_all W_t1 0 d0 (P i j) _ _ hLift_t_all hP_an_all hf1 hf2)
      exact h4rf_opModEqOn_trans
        (hi2.1 d0 _ _ hsum (h4rf_opModIsAnalytic_add hp1 hp2) heq1).1
        (hi2.2.1 d0 _ _ hp1 hp2).1
    · have ha := (hi1.2.2.2.1 d0 u hu).2
      have hf := hF1_m.2.2.2 d0 _ ha
      have hp := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf
      rw [zero_add] at hp
      have hs_an := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
        (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hu)).2)
      rw [zero_add] at hs_an
      have heq1 : opModEqOn W_t1
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (opModSmul s u))))
          (opModSmul s (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))) :=
        h4rf_opModEqOn_trans
          (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
            (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hu)).2)
            (h4rf_opModIsAnalytic_smul s hf) (h4rf_f1ZEqOn_refl _ _)
            (h4rf_opModEqOn_trans
              (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hu)).2
                (h4rf_opModIsAnalytic_smul s ha) (hi1.2.2.1 d0 s u hu).2)
              (hF1_m.2.2.1 d0 s _ ha)))
          (hStd2_msmul j U_t_all W_t1 0 d0 s (P i j) _ hLift_t_all hP_an_all hf)
      exact h4rf_opModEqOn_trans
        (hi2.1 d0 _ _ hs_an (h4rf_opModIsAnalytic_smul s hp) heq1).1
        (hi2.2.2.1 d0 s _ hp).1
    · intro r pt_a hpt_a
      obtain ⟨V_w, r_w, U_w, hVwo, hVw_sub, hpt_Vw, hr_w, hrw_z, hrw_th,
        hUwo, hUwc, hUw_sub, hphi2_Uw, hOp_Uw, hLift_w⟩ := hloc_w' pt_a.1 hpt_a.1
      let W_w : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_w ∧ pt.2 ≠ 0}
      have hWw_sub : W_w ⊆ W_t1 := fun pt hpt => ⟨hVw_sub hpt.1, hpt.2⟩
      have hpt_Ww : pt_a ∈ W_w := ⟨hpt_Vw, hpt_a.2⟩
      have hA_an : f1ZIsAnalytic m U_s0 (st1Inv Q) :=
        ((hst1Inv_sl T_s0 U_s0 (h4rf_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
          (h4rf_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 hUs0_o hUs0_c
          (Set.inter_subset_left.trans hUs_U1) (fun _ h => h.2)).2.2.2.2.1 m Q hQ).1
      have hst1A : f1ZEqOn T_s0 (st1 (st1Inv Q)) Q :=
        hst1_r T_s0 (h4rf_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
          (h4rf_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 m Q hQ
      have hGerm_s : opModEqOn W_s0 (h4GermStdModAct Q u) (opStdModAct m d0 Q u) :=
        hH4b2.1.2.2 V_s0 rZ_s rTh_s W_s0 m d0 Q u Metric.isOpen_ball hrZ_s hrTh_s
          hWs0_o (fun pt hpt => ⟨hpt.2, hpt.1⟩) hQ hu
      have hAct_s : opModEqOn W_s0 (iso1 (O1.modAct 0 i (st1Inv Q) (iso1Inv u))) (opStdModAct m d0 Q u) := by
        have h1 := hi1.2.2.2.2.2 U_s0 rZ_s rTh_s hrZ_s hrZ_s_le hrTh_s hrTh_s_le
          hUs0_o hUs0_c (Set.inter_subset_left.trans hUs_U1) hphi1_Us0 m d0 (st1Inv Q) (iso1Inv u)
          hA_an (hi1.2.2.2.1 d0 u hu).2
        have h2 := (hi1.2.2.2.2.1 d0 u hu).2
        intro r0 pt hpt
        rw [h1 r0 pt hpt]
        have hcongr := (hG1.2.2.2.1 V_s0 rZ_s rTh_s Metric.isOpen_ball hrZ_s hrTh_s).2.1
          m (st1 (st1Inv Q)) Q (opModToH3Form d0 (iso1 (iso1Inv u))) (opModToH3Form d0 u)
          hst1A
          (fun k0 qt hqt => by
            have h2p := h2 (d0 - k0) ((qt.1 0, qt.1 1), qt.2)
              ⟨by rw [h4rf_fin2_eta]; exact hqt.1, hqt.2⟩
            simpa [opModToH3Form] using h2p)
        by_cases hr0 : r0 ≤ m + d0
        · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte, h4rf_h3Act_eq_g1Act]
          exact hcongr (m + d0 - r0).toNat (![pt.1.1, pt.1.2], pt.2) hpt
        · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte]
      have hGerm_an : opModIsAnalytic (m + d0) W_s0 (h4GermStdModAct Q u) :=
        h4rf_opModIsAnalytic_congr
          (hi1.2.2.2.1 (m + d0) _ (hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
            hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2)).1
          (h4rf_opModEqOn_trans hAct_s (h4rf_opModEqOn_symm hGerm_s))
      have hiso1_act : opModEqOn W_s0 (iso1Inv (h4GermStdModAct Q u)) (O1.modAct 0 i (st1Inv Q) (iso1Inv u)) :=
        h4rf_opModEqOn_trans
          (hi1.1 (m + d0) _ _ hGerm_an
            (hi1.2.2.2.1 (m + d0) _ (hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
              hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2)).1
            (h4rf_opModEqOn_trans hGerm_s (h4rf_opModEqOn_symm hAct_s))).2
          (hi1.2.2.2.2.1 (m + d0) _ (hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
            hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2)).1
      have hPair1_w : OpCompModPair O1 O2 c1.affHom i j W_s0 W_w :=
        ⟨hBi1.1.1, hBi1.1.2.1, hBi1.1.2.2.1, h4rf_isOpen_opCone hVwo,
          fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
          hWw_sub.trans hBi1.1.2.2.2.2.2.1, fun p hp => hBi1.1.2.2.2.2.2.2 p (hWw_sub hp)⟩
      have hUw_sub_Wop : U_w ⊆ W_op i j := hUw_sub.trans Set.inter_subset_right
      have hk1A_an : f1ZIsAnalytic m U_w (c1.kOp i j (st1Inv Q)) :=
        ((hc1.2.2.2.2.1 i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
          hUwo hUwc (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).1) hOp_Uw).2.2.2.2.1 m _ hA_an).1
      have hOp2_Uw : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) U_w U_s0 := fun q hq => by
        rw [← hWop_phase i j q (hUw_sub_Wop hq)]; exact hOp_Uw hq
      have hk2A_an : f1ZIsAnalytic m U_w (c2.kOp i j (st1Inv Q)) :=
        ((hc2.2.2.2.2.1 i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
          hUwo hUwc (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).2) hOp2_Uw).2.2.2.2.1 m _ hA_an).1
      have hP_an_w : f1ZIsAnalytic 0 U_w (P i j) := h4rf_f1ZIsAnalytic_mono hUwo hUwc hUw_sub hP_an_all
      have hPa_an_w : f1ZIsAnalytic 0 U_w (f1ZAdjoint 0 (P i j)) := h4rf_f1ZIsAnalytic_mono hUwo hUwc hUw_sub hPa_an_all
      have hcomm_P : f1ZEqOn U_w (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q)))
          (f1ZProd m 0 (c2.kOp i j (st1Inv Q)) (P i j)) := by
        have hconj := hP_conj i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
          hUwo hUwc hUw_sub_Wop hOp_Uw m (st1Inv Q) hA_an
        have h1 := h4rf_f1ZProd_congr hUwo m 0 hconj (h4rf_f1ZEqOn_refl U_w (P i j))
        have hPA_an : f1ZIsAnalytic m U_w (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))) := by
          have h0 := h4rf_f1ZProd_analytic hF1 hP_an_w hk1A_an
          rwa [zero_add] at h0
        have h2 := h4rf_f1ZProd_assoc hF1 hPA_an hPa_an_w hP_an_w
        rw [add_zero] at h2
        have h3 := h4rf_f1ZProd_congr hUwo m 0
          (h4rf_f1ZEqOn_refl U_w (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))))
          (h4rf_f1ZEqOn_mono hUw_sub_Wop (hP_ul i j))
        have h4 := h4rf_f1ZProd_one_right hF1 hPA_an
        exact h4rf_f1ZEqOn_symm
          (h4rf_f1ZEqOn_trans h1 (h4rf_f1ZEqOn_trans h2 (h4rf_f1ZEqOn_trans h3 h4)))
      have hF1_mw := (hc1.2.2.2.2.2.2.2.1 i j).1 W_s0 W_w hPair1_w
      have hF1_act_w := (hc1.2.2.2.2.2.2.2.1 i j).2.2 U_s0 U_w W_s0 W_w hPair1_w hLift_s0 hLift_w
        (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).1) hOp_Uw m d0 (st1Inv Q) (iso1Inv u)
        hA_an (hi1.2.2.2.1 d0 u hu).2
      have hF1_u_w : opModIsAnalytic d0 W_w (c1.FMod i j (iso1Inv u)) :=
        h4rf_opModIsAnalytic_mono (h4rf_isOpen_opCone hVwo)
          (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
          hWw_sub (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2)
      have hP_F1_w : opModIsAnalytic d0 W_w (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u))) := by
        have h1 := hStd2_an j U_w W_w 0 d0 (P i j) _ hLift_w hP_an_w hF1_u_w
        rwa [zero_add] at h1
      have hact_eq_w : opModEqOn W_w
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (h4GermStdModAct Q u))))
          (O2.modAct x2 j (c2.kOp i j (st1Inv Q)) (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))) := by
        have hact1_an := hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
          hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2
        have h1 := hStd2_c j U_w W_w 0 (m + d0) (P i j) (P i j) _ _ hLift_w hP_an_w hP_an_w
          (hF1_mw.2.2.2 (m + d0) _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2)
          (hStd2_an j U_w W_w m d0 _ _ hLift_w hk1A_an hF1_u_w)
          (h4rf_f1ZEqOn_refl _ _)
          (h4rf_opModEqOn_trans
            (hF1_mw.1 (m + d0) _ _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2 hact1_an hiso1_act) hF1_act_w)
        have h2 := h4rf_opModEqOn_symm
          (hStd2_mul j U_w W_w 0 m d0 (P i j) (c1.kOp i j (st1Inv Q)) _ hLift_w hP_an_w hk1A_an hF1_u_w)
        have h3 := hStd2_c j U_w W_w (0 + m) d0
          (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))) (f1ZProd m 0 (c2.kOp i j (st1Inv Q)) (P i j))
          _ _ hLift_w
          (h4rf_f1ZProd_analytic hF1 hP_an_w hk1A_an)
          (by rw [zero_add]; simpa only [add_zero] using h4rf_f1ZProd_analytic hF1 hk2A_an hP_an_w)
          hF1_u_w hF1_u_w hcomm_P (h4rf_opModEqOn_refl _ _)
        have h4 := hStd2_mul j U_w W_w m 0 d0 (c2.kOp i j (st1Inv Q)) (P i j) _ hLift_w hk2A_an hP_an_w hF1_u_w
        exact h4rf_opModEqOn_trans h1 (h4rf_opModEqOn_trans h2 (h4rf_opModEqOn_trans h3 h4))
      have hi2_w := hiso2 V_w hVwo (hVw_sub.trans (hVt1_sub.trans hVt_V2))
      have hst2_eq := hi2_w.2.2.2.2.2 U_w r_w r_w hr_w (hrw_z.trans hrZ_t_le) hr_w (hrw_th.trans hrTh_t_le)
        hUwo hUwc (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
        hphi2_Uw m d0 (c2.kOp i j (st1Inv Q)) _ hk2A_an hP_F1_w
      have hpsi_an_w : f1ZIsAnalytic m (h3Tube V_w r_w r_w) (psi_st Q) :=
        ((hst2_sl U_w (h3Tube V_w r_w r_w) hUwo hUwc
          (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
          (h4rf_isOpen_h3Tube hVwo r_w r_w) (h4rf_isConic_h3Tube V_w r_w r_w)
          (fun q hq => ⟨hq.1, hVt_V2 (hVt1_sub (hVw_sub hq.2.1)),
            hq.2.2.1.trans_le (hrw_z.trans hrZ_t_le),
            hq.2.2.2.1.trans_le (hrw_th.trans hrTh_t_le),
            hq.2.2.2.2.trans_le (hrw_th.trans hrTh_t_le)⟩)
          hphi2_Uw).2.2.2.2.1 m _ hk2A_an).1
      have hGerm_t := hH4b2.1.2.2 V_w r_w r_w W_w m d0 (psi_st Q) (G1 u) hVwo hr_w hr_w
        (h4rf_isOpen_opCone hVwo) (fun p hp => ⟨hp.2, hp.1⟩) hpsi_an_w
        (h4rf_opModIsAnalytic_mono (h4rf_isOpen_opCone hVwo)
          (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
          hWw_sub (hG1_an d0 u hu))
      have hlhs_an : opModIsAnalytic (m + d0) W_w
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (h4GermStdModAct Q u)))) := by
        have h1 := hStd2_an j U_w W_w 0 (m + d0) (P i j) _ hLift_w hP_an_w
          (hF1_mw.2.2.2 (m + d0) _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2)
        rwa [zero_add] at h1
      have hrhs_an : opModIsAnalytic (m + d0) W_w
          (O2.modAct x2 j (c2.kOp i j (st1Inv Q)) (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))) :=
        hStd2_an j U_w W_w m d0 _ _ hLift_w hk2A_an hP_F1_w
      exact (h4rf_opModEqOn_trans
        (hi2_w.1 (m + d0) _ _ hlhs_an hrhs_an hact_eq_w).1
        (h4rf_opModEqOn_trans hst2_eq (h4rf_opModEqOn_symm hGerm_t))) r pt_a hpt_Ww
  have hG2_semi : h4IsOpModSemiOn T_s0 W_s0 W_t1 h4GermStdModAct h4GermStdModAct psi_st G2 := by
    refine ⟨fun d0 m1 m2 h1 h2 heq =>
        (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m1 h1).2) (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m2 h2).2)
          (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 m1 h1).2 (hi1.2.2.2.1 d0 m2 h2).2 (hi1.1 d0 m1 m2 h1 h2 heq).2)).1,
      fun d0 m1 m2 h1 h2 => by
        have ha1 := (hi1.2.2.2.1 d0 m1 h1).2
        have ha2 := (hi1.2.2.2.1 d0 m2 h2).2
        have hf1 := hF2_m.2.2.2 d0 _ ha1
        have hf2 := hF2_m.2.2.2 d0 _ ha2
        exact h4rf_opModEqOn_trans
          (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_add h1 h2)).2)
            (h4rf_opModIsAnalytic_add hf1 hf2)
            (h4rf_opModEqOn_trans
              (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_add h1 h2)).2
                (h4rf_opModIsAnalytic_add ha1 ha2) (hi1.2.1 d0 m1 m2 h1 h2).2)
              (hF2_m.2.1 d0 _ _ ha1 ha2))).1
          (hi2.2.1 d0 _ _ hf1 hf2).1,
      fun d0 s u hu => by
        have ha := (hi1.2.2.2.1 d0 u hu).2
        have hf := hF2_m.2.2.2 d0 _ ha
        exact h4rf_opModEqOn_trans
          (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hu)).2)
            (h4rf_opModIsAnalytic_smul s hf)
            (h4rf_opModEqOn_trans
              (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hu)).2
                (h4rf_opModIsAnalytic_smul s ha) (hi1.2.2.1 d0 s u hu).2)
              (hF2_m.2.2.1 d0 s _ ha))).1
          (hi2.2.2.1 d0 s _ hf).1,
      hG2_an, fun m d0 Q u hQ hu r pt_a hpt_a => ?_⟩
    obtain ⟨V_w, r_w, U_w, hVwo, hVw_sub, hpt_Vw, hr_w, hrw_z, hrw_th,
      hUwo, hUwc, hUw_sub, hphi2_Uw, hOp_Uw, hLift_w⟩ := hloc_w' pt_a.1 hpt_a.1
    let W_w : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_w ∧ pt.2 ≠ 0}
    have hWw_sub : W_w ⊆ W_t1 := fun pt hpt => ⟨hVw_sub hpt.1, hpt.2⟩
    have hpt_Ww : pt_a ∈ W_w := ⟨hpt_Vw, hpt_a.2⟩
    have hA_an : f1ZIsAnalytic m U_s0 (st1Inv Q) :=
      ((hst1Inv_sl T_s0 U_s0 (h4rf_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
        (h4rf_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 hUs0_o hUs0_c
        (Set.inter_subset_left.trans hUs_U1) (fun _ h => h.2)).2.2.2.2.1 m Q hQ).1
    have hst1A : f1ZEqOn T_s0 (st1 (st1Inv Q)) Q :=
      hst1_r T_s0 (h4rf_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
        (h4rf_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 m Q hQ
    have hGerm_s : opModEqOn W_s0 (h4GermStdModAct Q u) (opStdModAct m d0 Q u) :=
      hH4b2.1.2.2 V_s0 rZ_s rTh_s W_s0 m d0 Q u Metric.isOpen_ball hrZ_s hrTh_s
        hWs0_o (fun pt hpt => ⟨hpt.2, hpt.1⟩) hQ hu
    have hAct_s : opModEqOn W_s0 (iso1 (O1.modAct 0 i (st1Inv Q) (iso1Inv u))) (opStdModAct m d0 Q u) := by
      have h1 := hi1.2.2.2.2.2 U_s0 rZ_s rTh_s hrZ_s hrZ_s_le hrTh_s hrTh_s_le
        hUs0_o hUs0_c (Set.inter_subset_left.trans hUs_U1) hphi1_Us0 m d0 (st1Inv Q) (iso1Inv u)
        hA_an (hi1.2.2.2.1 d0 u hu).2
      have h2 := (hi1.2.2.2.2.1 d0 u hu).2
      intro r0 pt hpt
      rw [h1 r0 pt hpt]
      have hcongr := (hG1.2.2.2.1 V_s0 rZ_s rTh_s Metric.isOpen_ball hrZ_s hrTh_s).2.1
        m (st1 (st1Inv Q)) Q (opModToH3Form d0 (iso1 (iso1Inv u))) (opModToH3Form d0 u)
        hst1A
        (fun k0 qt hqt => by
          have h2p := h2 (d0 - k0) ((qt.1 0, qt.1 1), qt.2)
            ⟨by rw [h4rf_fin2_eta]; exact hqt.1, hqt.2⟩
          simpa [opModToH3Form] using h2p)
      by_cases hr0 : r0 ≤ m + d0
      · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte, h4rf_h3Act_eq_g1Act]
        exact hcongr (m + d0 - r0).toNat (![pt.1.1, pt.1.2], pt.2) hpt
      · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte]
    have hact1_an := hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
      hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2
    have hGerm_an : opModIsAnalytic (m + d0) W_s0 (h4GermStdModAct Q u) :=
      h4rf_opModIsAnalytic_congr (hi1.2.2.2.1 (m + d0) _ hact1_an).1
        (h4rf_opModEqOn_trans hAct_s (h4rf_opModEqOn_symm hGerm_s))
    have hiso1_act : opModEqOn W_s0 (iso1Inv (h4GermStdModAct Q u)) (O1.modAct 0 i (st1Inv Q) (iso1Inv u)) :=
      h4rf_opModEqOn_trans
        (hi1.1 (m + d0) _ _ hGerm_an (hi1.2.2.2.1 (m + d0) _ hact1_an).1
          (h4rf_opModEqOn_trans hGerm_s (h4rf_opModEqOn_symm hAct_s))).2
        (hi1.2.2.2.2.1 (m + d0) _ hact1_an).1
    have hPair2_w : OpCompModPair O1 O2 c2.affHom i j W_s0 W_w :=
      ⟨hPair2.1, hPair2.2.1, hPair2.2.2.1, h4rf_isOpen_opCone hVwo,
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
        hWw_sub.trans hPair2.2.2.2.2.2.1, fun p hp => hPair2.2.2.2.2.2.2 p (hWw_sub hp)⟩
    have hUw_sub_Wop : U_w ⊆ W_op i j := hUw_sub.trans Set.inter_subset_right
    have hOp2_Uw : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) U_w U_s0 := fun q hq => by
      rw [← hWop_phase i j q (hUw_sub_Wop hq)]; exact hOp_Uw hq
    have hk2A_an : f1ZIsAnalytic m U_w (c2.kOp i j (st1Inv Q)) :=
      ((hc2.2.2.2.2.1 i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
        hUwo hUwc (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).2) hOp2_Uw).2.2.2.2.1 m _ hA_an).1
    have hF2_mw := (hc2.2.2.2.2.2.2.2.1 i j).1 W_s0 W_w hPair2_w
    have hF2_act_w := (hc2.2.2.2.2.2.2.2.1 i j).2.2 U_s0 U_w W_s0 W_w hPair2_w hLift_s0
      (by rw [← hbase0]; exact hLift_w)
      (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).2) hOp2_Uw m d0 (st1Inv Q) (iso1Inv u)
      hA_an (hi1.2.2.2.1 d0 u hu).2
    rw [← hbase0] at hF2_act_w
    have hF2_u_w : opModIsAnalytic d0 W_w (c2.FMod i j (iso1Inv u)) :=
      h4rf_opModIsAnalytic_mono (h4rf_isOpen_opCone hVwo)
        (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
        hWw_sub (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2)
    have hact_eq_w : opModEqOn W_w
        (c2.FMod i j (iso1Inv (h4GermStdModAct Q u)))
        (O2.modAct x2 j (c2.kOp i j (st1Inv Q)) (c2.FMod i j (iso1Inv u))) :=
      h4rf_opModEqOn_trans
        (hF2_mw.1 (m + d0) _ _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2 hact1_an hiso1_act) hF2_act_w
    have hi2_w := hiso2 V_w hVwo (hVw_sub.trans (hVt1_sub.trans hVt_V2))
    have hst2_eq := hi2_w.2.2.2.2.2 U_w r_w r_w hr_w (hrw_z.trans hrZ_t_le) hr_w (hrw_th.trans hrTh_t_le)
      hUwo hUwc (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
      hphi2_Uw m d0 (c2.kOp i j (st1Inv Q)) _ hk2A_an hF2_u_w
    have hpsi_an_w : f1ZIsAnalytic m (h3Tube V_w r_w r_w) (psi_st Q) :=
      ((hst2_sl U_w (h3Tube V_w r_w r_w) hUwo hUwc
        (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
        (h4rf_isOpen_h3Tube hVwo r_w r_w) (h4rf_isConic_h3Tube V_w r_w r_w)
        (fun q hq => ⟨hq.1, hVt_V2 (hVt1_sub (hVw_sub hq.2.1)),
          hq.2.2.1.trans_le (hrw_z.trans hrZ_t_le),
          hq.2.2.2.1.trans_le (hrw_th.trans hrTh_t_le),
          hq.2.2.2.2.trans_le (hrw_th.trans hrTh_t_le)⟩)
        hphi2_Uw).2.2.2.2.1 m _ hk2A_an).1
    have hGerm_t := hH4b2.1.2.2 V_w r_w r_w W_w m d0 (psi_st Q) (G2 u) hVwo hr_w hr_w
      (h4rf_isOpen_opCone hVwo) (fun p hp => ⟨hp.2, hp.1⟩) hpsi_an_w
      (h4rf_opModIsAnalytic_mono (h4rf_isOpen_opCone hVwo)
        (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
        hWw_sub (hG2_an d0 u hu))
    exact (h4rf_opModEqOn_trans
      (hi2_w.1 (m + d0) _ _ (hF2_mw.2.2.2 (m + d0) _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2)
        (hStd2_an j U_w W_w m d0 _ _ hLift_w hk2A_an hF2_u_w) hact_eq_w).1
      (h4rf_opModEqOn_trans hst2_eq (h4rf_opModEqOn_symm hGerm_t))) r pt_a hpt_Ww
  -- Two-sided inverse properties of G1Inv
  have hG1Inv_an : ∀ d0 w, opModIsAnalytic d0 W_t1 w → opModIsAnalytic d0 W_s0 (G1Inv w) := fun d0 w hw => by
    have h1 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all (hi2.2.2.2.1 d0 w hw).2
    rw [zero_add] at h1
    exact (hi1.2.2.2.1 d0 _ (hinv1_m.2.2.2.1 d0 _ h1)).1
  have hG1Inv_l : ∀ d0 u, opModIsAnalytic d0 W_s0 u → opModEqOn W_s0 (G1Inv (G1 u)) u := fun d0 u hu => by
    have ha := (hi1.2.2.2.1 d0 u hu).2
    have hf := hF1_m.2.2.2 d0 _ ha
    have hp := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf
    rw [zero_add] at hp
    have h2 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all
      (hi2.2.2.2.1 d0 _ (hi2.2.2.2.1 d0 _ hp).1).2
    rw [zero_add] at h2
    have heq_pa : opModEqOn W_t1 (O2.modAct x2 j (f1ZAdjoint 0 (P i j)) (iso2Inv (G1 u))) (c1.FMod i j (iso1Inv u)) := by
      have hstep1 := hStd2_c j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _
        hLift_t_all hPa_an_all hPa_an_all (hi2.2.2.2.1 d0 _ (hi2.2.2.2.1 d0 _ hp).1).2 hp
        (h4rf_f1ZEqOn_refl _ _) (hi2.2.2.2.2.1 d0 _ hp).1
      have hstep2 := h4rf_opModEqOn_symm
        (hStd2_mul j U_t_all W_t1 0 0 d0 (f1ZAdjoint 0 (P i j)) (P i j) _ hLift_t_all hPa_an_all hP_an_all hf)
      have hstep3 := hStd2_c j U_t_all W_t1 0 d0 (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne _ _
        hLift_t_all
        (h4rf_f1ZProd_analytic hF1 hPa_an_all hP_an_all)
        (h4rf_f1ZOne_analytic hUt_all_o hUt_all_c) hf hf
        (h4rf_f1ZEqOn_mono Set.inter_subset_right (hP_ul i j)) (h4rf_opModEqOn_refl _ _)
      have hstep4 := hStd2_one j U_t_all W_t1 d0 _ hLift_t_all hf
      exact h4rf_opModEqOn_trans hstep1 (h4rf_opModEqOn_trans hstep2 (h4rf_opModEqOn_trans hstep3 hstep4))
    have h3 := h4rf_opModEqOn_trans (hinv1_m.1 d0 _ _ h2 hf heq_pa) (hinv1_m.2.2.2.2.1 d0 _ ha)
    exact h4rf_opModEqOn_trans (hi1.1 d0 _ _ (hinv1_m.2.2.2.1 d0 _ h2) ha h3).1 (hi1.2.2.2.2.1 d0 u hu).2
  have hG1Inv_r : ∀ d0 w, opModIsAnalytic d0 W_t1 w →
      opModIsAnalytic d0 W_s0 (G1Inv w) ∧ opModEqOn W_t1 (G1 (G1Inv w)) w := fun d0 w hw => by
    refine ⟨hG1Inv_an d0 w hw, ?_⟩
    have hb := (hi2.2.2.2.1 d0 w hw).2
    have hpa := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb
    rw [zero_add] at hpa
    have hinv_a := hinv1_m.2.2.2.1 d0 _ hpa
    have h1 := h4rf_opModEqOn_trans
      (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (hi1.2.2.2.1 d0 _ hinv_a).1).2 hinv_a (hi1.2.2.2.2.1 d0 _ hinv_a).1)
      (hinv1_m.2.2.2.2.2 d0 _ hpa)
    have h2 := hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
      (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (hi1.2.2.2.1 d0 _ hinv_a).1).2) hpa (h4rf_f1ZEqOn_refl _ _) h1
    have h3 := h4rf_opModEqOn_symm
      (hStd2_mul j U_t_all W_t1 0 0 d0 (P i j) (f1ZAdjoint 0 (P i j)) _ hLift_t_all hP_an_all hPa_an_all hb)
    have h4 := hStd2_c j U_t_all W_t1 0 d0 (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne _ _
      hLift_t_all
      (h4rf_f1ZProd_analytic hF1 hP_an_all hPa_an_all)
      (h4rf_f1ZOne_analytic hUt_all_o hUt_all_c) hb hb
      (h4rf_f1ZEqOn_mono Set.inter_subset_right (hP_ur i j)) (h4rf_opModEqOn_refl _ _)
    have h5 := hStd2_one j U_t_all W_t1 d0 _ hLift_t_all hb
    have hpa2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
      (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (hi1.2.2.2.1 d0 _ hinv_a).1).2)
    rw [zero_add] at hpa2
    exact h4rf_opModEqOn_trans
      (hi2.1 d0 _ _ hpa2 hb (h4rf_opModEqOn_trans h2 (h4rf_opModEqOn_trans h3 (h4rf_opModEqOn_trans h4 h5)))).1
      (hi2.2.2.2.2.1 d0 w hw).2
  have hG1Inv_c : ∀ d0 m1 m2, opModIsAnalytic d0 W_t1 m1 → opModIsAnalytic d0 W_t1 m2 →
      opModEqOn W_t1 m1 m2 → opModEqOn W_s0 (G1Inv m1) (G1Inv m2) := fun d0 m1 m2 h1 h2 heq => by
    have hb1 := (hi2.2.2.2.1 d0 m1 h1).2
    have hb2 := (hi2.2.2.2.1 d0 m2 h2).2
    have hp1 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb1
    have hp2 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb2
    rw [zero_add] at hp1 hp2
    exact (hi1.1 d0 _ _ (hinv1_m.2.2.2.1 d0 _ hp1) (hinv1_m.2.2.2.1 d0 _ hp2)
      (hinv1_m.1 d0 _ _ hp1 hp2 (hStd2_c j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _
        hLift_t_all hPa_an_all hPa_an_all hb1 hb2 (h4rf_f1ZEqOn_refl _ _) (hi2.1 d0 m1 m2 h1 h2 heq).2))).1
  have hG1Inv_sm : ∀ d0 (s : ℂ) w, opModIsAnalytic d0 W_t1 w →
      opModEqOn W_s0 (G1Inv (opModSmul s w)) (opModSmul s (G1Inv w)) := fun d0 s w hw => by
    have hb := (hi2.2.2.2.1 d0 w hw).2
    have hp := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb
    rw [zero_add] at hp
    have hps := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all
      (hi2.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hw)).2
    rw [zero_add] at hps
    have h1 := h4rf_opModEqOn_trans
      (hStd2_c j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _
        hLift_t_all hPa_an_all hPa_an_all (hi2.2.2.2.1 d0 _ (h4rf_opModIsAnalytic_smul s hw)).2
        (h4rf_opModIsAnalytic_smul s hb) (h4rf_f1ZEqOn_refl _ _) (hi2.2.2.1 d0 s w hw).2)
      (hStd2_msmul j U_t_all W_t1 0 d0 s (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb)
    have h2 := h4rf_opModEqOn_trans (hinv1_m.1 d0 _ _ hps (h4rf_opModIsAnalytic_smul s hp) h1)
      (hinv1_m.2.2.1 d0 s _ hp)
    exact h4rf_opModEqOn_trans
      (hi1.1 d0 _ _ (hinv1_m.2.2.2.1 d0 _ hps) (h4rf_opModIsAnalytic_smul s (hinv1_m.2.2.2.1 d0 _ hp)) h2).1
      (hi1.2.2.1 d0 s _ (hinv1_m.2.2.2.1 d0 _ hp)).1
  -- Nonvanishing principal symbol of G1 opModGen0 via h4rf_opModIsAnalytic_drop
  have hG1_ne : ∃ pt0 ∈ W_t1, opModPrincipal 0 (G1 opModGen0) pt0.1 pt0.2 ≠ 0 := by
    by_contra hno
    push Not at hno
    have hgen0 : opModIsAnalytic 0 W_s0 opModGen0 := h4rf_opModGen0_analytic hWs0_o hWs0_c
    have hdrop : opModIsAnalytic (-1) W_t1 (G1 opModGen0) :=
      h4rf_opModIsAnalytic_drop (hG1_an 0 opModGen0 hgen0) hno
    have hinv_m1 : opModIsAnalytic (-1) W_s0 (G1Inv (G1 opModGen0)) := hG1Inv_an (-1) _ hdrop
    have h0_val : G1Inv (G1 opModGen0) 0 q0 1 = 0 :=
      hinv_m1.1 0 (by omega) (q0, (1 : ℂ)) ⟨Metric.mem_ball_self hr_s0, one_ne_zero⟩
    have h1_val := hG1Inv_l 0 opModGen0 hgen0 0 (q0, (1 : ℂ)) ⟨Metric.mem_ball_self hr_s0, one_ne_zero⟩
    rw [h0_val] at h1_val
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [opModGen0] using h1_val.symm)
  -- Apply End(ℳ_0) = ℂ
  obtain ⟨c_sc, hc_sc⟩ := hC2b1.1.2.1 V_s0 V_t1 rZ_s rTh_s psi_st G1 G2 G1Inv Metric.isOpen_ball
    (convex_ball (![q0.1, q0.2] : H3ModQ) r_s0).isPreconnected ⟨![q0.1, q0.2], Metric.mem_ball_self hr_s0⟩
    hVt1_o hrZ_s hrTh_s hG1_semi hG2_semi hG1Inv_l hG1Inv_r hG1Inv_c hG1Inv_sm hG1_ne
  -- Unconjugate to obtain c2.FMod i j w = c_sc • O2.modAct x2 j (P i j) (c1.FMod i j w) on W_t1
  have hF_prop : ∀ (d0 : ℤ) (w : OpModSec), opModIsAnalytic d0 W_s0 w →
      opModEqOn W_t1 (c2.FMod i j w) (opModSmul c_sc (O2.modAct x2 j (P i j) (c1.FMod i j w))) := by
    intro d0 w hw
    have hu := (hi1.2.2.2.1 d0 w hw).1
    have hsc := hc_sc d0 (iso1 w) hu
    have hF2w_eq : opModEqOn W_t1 (G2 (iso1 w)) (iso2 (c2.FMod i j w)) :=
      (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ hu).2) (hF2_m.2.2.2 d0 w hw)
        (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ hu).2 hw (hi1.2.2.2.2.1 d0 w hw).1)).1
    have hPF1_an : opModIsAnalytic d0 W_t1 (O2.modAct x2 j (P i j) (c1.FMod i j w)) := by
      have h1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all (hF1_m.2.2.2 d0 w hw)
      rwa [zero_add] at h1
    have hPF1_iso_an : opModIsAnalytic d0 W_t1 (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (iso1 w)))) := by
      have h1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
        (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ hu).2)
      rwa [zero_add] at h1
    have hG1w_eq : opModEqOn W_t1 (G1 (iso1 w)) (iso2 (O2.modAct x2 j (P i j) (c1.FMod i j w))) :=
      (hi2.1 d0 _ _ hPF1_iso_an hPF1_an
        (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
          (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ hu).2) (hF1_m.2.2.2 d0 w hw) (h4rf_f1ZEqOn_refl _ _)
          (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ hu).2 hw (hi1.2.2.2.2.1 d0 w hw).1))).1
    have hIso_eq : opModEqOn W_t1 (iso2 (c2.FMod i j w))
        (opModSmul c_sc (iso2 (O2.modAct x2 j (P i j) (c1.FMod i j w)))) :=
      h4rf_opModEqOn_trans (h4rf_opModEqOn_symm hF2w_eq)
        (h4rf_opModEqOn_trans hsc fun r pt hpt => by
          simp only [opModSmul]; rw [hG1w_eq r pt hpt])
    exact h4rf_opModEqOn_trans
      (h4rf_opModEqOn_symm (hi2.2.2.2.2.1 d0 _ (hF2_m.2.2.2 d0 w hw)).1)
      (h4rf_opModEqOn_trans
        (hi2.1 d0 _ _ (hi2.2.2.2.1 d0 _ (hF2_m.2.2.2 d0 w hw)).1
          (h4rf_opModIsAnalytic_smul c_sc (hi2.2.2.2.1 d0 _ hPF1_an).1) hIso_eq).2
        (h4rf_opModEqOn_trans
          (hi2.2.2.1 d0 c_sc _ (hi2.2.2.2.1 d0 _ hPF1_an).1).2
          fun r pt hpt => by simp only [opModSmul]; rw [(hi2.2.2.2.2.1 d0 _ hPF1_an).1 r pt hpt]))
  -- Determine c_sc = 1 from rooted slit-read comparison (ZERO opModGen0, ZERO h4HasOrder0SymbolLaw)
  have hvi_Ws0 : opModIsAnalytic 0 W_s0 (O1.tauMod 0 i R2.P.i u_sec) :=
    h4rf_opModIsAnalytic_mono hWs0_o hWs0_c
      (show W_s0 ⊆ h1SymbolCone B_s0_pre from fun p hp => ⟨hVs0_pre hp.1, hp.2⟩) hvi_an
  have hc_eq_one : c_sc = 1 :=
    h4rf_c_sc_eq_one hO1 hO2 hLoc2 hStdT hbase0 (hCt hbase0) hc1 hc2 hEq
      hR2_slit hq2_mem hSame_t02' hBs2_o hBt2_o hp2_Bs2 hq2_Bt2 hBs2_sub hBt2_sub hMap2 hMapInv2
      hLs2 hLt2 hBs2_ov0 hOv_s02_pre hu_an hu_ne Metric.isOpen_ball (Metric.mem_ball_self hr_s0) hVs0_pre
      hVt1_o hq0'_Vt1 hUt_all_o hUt_all_c hLift_t_all hP_an_all
      (h4rf_f1FirstUnitClass_mono Set.inter_subset_right (hP_unit i j))
      (hχ_an.continuousOn.mono hVt1_sub) hχ0
      (fun u hu => ⟨hu.2, (hVt_props u (hVt1_sub hu)).2.2.2.2.2.2.2⟩)
      hBi1.1.2.2.1 hPair2.2.2.1 hBi1.1.2.2.2.2.2.1 hPair2.2.2.2.2.2.1
      (hF_prop 0 (O1.tauMod 0 i R2.P.i u_sec) hvi_Ws0)
  have hfin := hF_prop d v (h4rf_opModIsAnalytic_mono hWs0_o hWs0_c hWs0_sub hv) k pt' ⟨hq0'_Vt1, hpt'_ne⟩
  rw [hc_eq_one] at hfin
  simpa [opModSmul] using hfin

/-! ### 5. Invariance of Rooted Slit-Mark Comparison under `OpPhysicalHomEquivV2` -/

private lemma h4rf_clause4_invariance
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
      (fun _ => c1.affHom.base 0) rt)
    (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
      (fun _ => c2.affHom.base 0) rt)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0))
    (hCt : ∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1)
    (hF2_an : ∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v))
    (hEquiv : OpPhysicalHomEquivV2 O1 O2 c1 c2)
    (R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2) :
    h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod := by
  refine ⟨h4rf_window_exists_subpairs R2, ?_⟩
  intro q hq Vs Vt hVso hVs hVto hVt hMap hMapInv Us Ut Ls Lt Is It zs zt hzs hzt ps pt hps hpt hs ht v
  let x2 := c1.affHom.base 0
  set i2 := R2.P.i; set j2 := R2.P.j
  set σ2 := O1.modPatch i2; set τ2 := O2.modPatch j2
  set p2_2 : ℂ × ℂ := (R2.P.angle q 0, R2.P.angle q 1)
  have hps_v : (![ps.1.1, ps.1.2] : H3ModQ) = R2.P.angle q := by
    ext a; fin_cases a <;> simp [hps, p2_2]
  have hpt_v : (![pt.1.1, pt.1.2] : H3ModQ) = q := by
    ext a; fin_cases a <;> simp [hpt]
  have hq_Vt : q ∈ Vt := by rw [← hpt_v]; exact ht.1
  have hp2_Vs : R2.P.angle q ∈ Vs := hMap hq_Vt
  rcases hEquiv with ⟨P, hEq, W_op, hWop_props, hWop_sky, hWop_P, _⟩
  have hbase0 : c1.affHom.base 0 = c2.affHom.base 0 := hEq.1.1.self_of_nhds
  obtain ⟨W_aff, hW_aff_nbhd, _, hW_aff_maps, hW_aff_unit⟩ := hEq.1.2
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hQhol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z) := by
    obtain ⟨W0, hW0, hWh⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hWh ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW0, trivial⟩
    exact ⟨k, (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev,
      hk_d.comp z ((differentiableAt_const (0 : MPt)).prodMk differentiableAt_id)⟩
  obtain ⟨W1_op, hW1_op_m, _, hW1_op⟩ := hO1.2.2.2.2.2.2.2.2.1
  have hSkyPhase1 := hW1_op 0 (mem_of_mem_nhds hW1_op_m)
  obtain ⟨W1_mod, hW1_mod_m, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_m)
  obtain ⟨W2_loc, hW2_loc_m, _, hW2_hol, hW2_loc⟩ := hLoc2
  have hQhol2 : ∀ ab1 ab2, IsAtlasHolOn O2.OY O2.phiY Set.univ (fun z : ℂ × ℂ => O2.Q x2 ab1 ab2 z) := by
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hW2_hol ab1 ab2 (x2, z) ⟨mem_of_mem_nhds hW2_loc_m, trivial⟩
    exact ⟨k, (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev,
      hk_d.comp z ((differentiableAt_const x2).prodMk differentiableAt_id)⟩
  have hW2_at := hW2_loc x2 (mem_of_mem_nhds hW2_loc_m)
  have hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 := hW2_at.1
  have hSkyPhase2 := hW2_at.2.1
  have hMod2 : OpIsLocallyStandardModuleAtV2 O2 x2 := hc1.2.1
  have hMod1_o := hMod1; have hMod2_o := hMod2
  rcases hMod1_o with ⟨_, hMod1_dom, _, _, _, _, _, _, _, _, _, _, _, _, hMod1_tau,
    _, _, _, _, _, hMod1_sky, hMod1_skyCoc⟩
  rcases hMod2_o with ⟨_, hMod2_dom, _, _, _, hMod2_an, _, _, _, _, _, _, _, _, hMod2_tau,
    _, _, _, _, _, hMod2_sky, hMod2_skyCoc⟩
  rcases hc1 with ⟨hArr1, _, hQ1_Vsrc1, hQ2_Vtgt1, _, hTOp1, _, hFMod1, hModOv1, hhF1, hCov1⟩
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  obtain ⟨hF1_fun, hhF1_ev⟩ := hhF1
  have hhF1_0 := hhF1_ev.self_of_nhds
  obtain ⟨cover1, hCov1_sky, hCov1_slit⟩ := hCov1
  rcases R2.P.spec with ⟨_, _, _, hR2_Ws, hR2_Wt, _, _, hR2_ang, hR2_angInv, _⟩
  have hcone_c : ∀ V : Set H3ModQ, ∀ z ∈ h1SymbolCone V, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ h1SymbolCone V :=
    fun _ _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  -- (A) Establish OpCompModPair for both c2 and c1 on (h1SymbolCone Vs, h1SymbolCone Vt) and Vt ⊆ W_mod_tgt
  have hPair2_full : OpCompModPair O1 O2 c2.affHom i2 j2 (h1SymbolCone Vs) (h1SymbolCone Vt) := by
    refine ⟨h4rf_isOpen_h1SymbolCone hVso, hcone_c Vs, fun z hz => hR2_Ws ⟨(hVs hz.1).1, hz.2⟩,
      h4rf_isOpen_h1SymbolCone hVto, hcone_c Vt, fun z hz => hR2_Wt ⟨R2.in_parent (hVt hz.1), hz.2⟩,
      fun z hz => ?_⟩
    set u : H3ModQ := ![z.1.1, z.1.2]
    have hu_Vt : u ∈ Vt := hz.1
    refine ⟨(R2.P.angle u 0, R2.P.angle u 1), ⟨by simpa [h4rf_fin2_eta] using hMap hu_Vt, hz.2⟩, ?_⟩
    simpa [u] using (hR2_ang u (R2.in_parent (hVt hu_Vt))).2.2
  have hf2 : opModIsAnalytic 0 (h1SymbolCone Vt) (c2.FMod i2 j2 v.val) :=
    hF2_an i2 j2 _ _ hPair2_full 0 v.val v.property
  have hVt_in_Wop : ∀ u ∈ Vt, ∀ t' : ℂ, t' ≠ 0 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (u 0, u 1)) j2) t' ∈ W_op i2 j2 := by
    intro u hu t' ht'
    have hu_Wt : ((u 0, u 1), (1 : ℂ)) ∈ h1SymbolCone (Metric.ball ![R2.P.center.1, R2.P.center.2] R2.P.radius) :=
      ⟨by rw [h4rf_fin2_eta]; exact R2.in_parent (hVt hu), one_ne_zero⟩
    have hIn_t : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (u 0, u 1)) j2 := by
      have h1 := (hR2_Wt hu_Wt).1.2.1
      simpa [x2, hbase0] using h1
    have hu_s := hMap hu
    have hus_Ws : ((R2.P.angle u 0, R2.P.angle u 1), (1 : ℂ)) ∈ h1SymbolCone R2.P.source :=
      ⟨by rw [h4rf_fin2_eta]; exact (hVs hu_s).1, one_ne_zero⟩
    have hIn_s : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 (R2.P.angle u 0, R2.P.angle u 1)) i2 :=
      (hR2_Ws hus_Ws).1.2.1
    have hy_V2 : atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 (R2.P.angle u 0, R2.P.angle u 1)) i2 ∈ c2.affHom.Vsrc i2 :=
      (hR2_Ws hus_Ws).1.2.2.1
    have hy'_V2 : atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (u 0, u 1)) j2 ∈ c2.affHom.Vtgt j2 := by
      have h1 := (hR2_Wt hu_Wt).1.2.2.2.1
      rw [h4rf_f1PhaseToContact_contactToPhase _ one_ne_zero] at h1
      simpa [x2, hbase0] using h1
    have hm2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
        (O1.Q 0 σ2.1 σ2.2 (R2.P.angle u 0, R2.P.angle u 1)) (O2.Q x2 τ2.1 τ2.2 (u 0, u 1)) := by
      simpa [x2, hbase0] using (hR2_ang u (R2.in_parent (hVt hu))).2.2
    have hm1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 σ2.1 σ2.2 (R2.P.angle u 0, R2.P.angle u 1)) (O2.Q x2 τ2.1 τ2.2 (u 0, u 1)) :=
      (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ2.1, σ2.2, (R2.P.angle u 0, R2.P.angle u 1), rfl⟩)).mpr hm2
    exact hWop_sky i2 j2 σ2.1 σ2.2 (R2.P.angle u 0, R2.P.angle u 1) τ2.1 τ2.2 (u 0, u 1) t' ht'
      hIn_s hIn_t (hQ1_Vsrc1 _ _ _ _ hIn_s) hy_V2 (hQ2_Vtgt1 _ _ _ _ hIn_t).1 hy'_V2 hm1 hm2
  have hmk_dsrc1 : ∀ (u_s : H3ModQ) (u_t : H3ModQ) (t : ℂ), u_s ∈ Vs → u_t ∈ Vt → t ≠ 0 →
      R2.P.angle u_t = u_s → ((u_s 0, u_s 1), t) ∈ opCompModDsrc O1 O2 c1.affHom i2 j2 ∧
        ((u_t 0, u_t 1), t) ∈ opCompModDtgt O1 O2 c1.affHom i2 j2 ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
          (O1.Q 0 σ2.1 σ2.2 (u_s 0, u_s 1)) (O2.Q x2 τ2.1 τ2.2 (u_t 0, u_t 1)) := by
    intro u_s u_t t hus hut ht0 hang
    have hus_Ws : ((u_s 0, u_s 1), t) ∈ h1SymbolCone R2.P.source :=
      ⟨by rw [h4rf_fin2_eta]; exact (hVs hus).1, ht0⟩
    have hut_Wt : ((u_t 0, u_t 1), t) ∈ h1SymbolCone (Metric.ball ![R2.P.center.1, R2.P.center.2] R2.P.radius) :=
      ⟨by rw [h4rf_fin2_eta]; exact R2.in_parent (hVt hut), ht0⟩
    have hIn_s : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 (u_s 0, u_s 1)) i2 := (hR2_Ws hus_Ws).1.2.1
    have hIn_t : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (u_t 0, u_t 1)) j2 := by
      simpa [x2, hbase0] using (hR2_Wt hut_Wt).1.2.1
    have hm2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
        (O1.Q 0 σ2.1 σ2.2 (u_s 0, u_s 1)) (O2.Q x2 τ2.1 τ2.2 (u_t 0, u_t 1)) := by
      have h1 := (hR2_ang u_t (R2.in_parent (hVt hut))).2.2
      rw [hang] at h1; simpa [x2, hbase0] using h1
    have hm1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 σ2.1 σ2.2 (u_s 0, u_s 1)) (O2.Q x2 τ2.1 τ2.2 (u_t 0, u_t 1)) :=
      (hW_aff_maps _ _ (hW_aff_nbhd.2 _ ⟨σ2.1, σ2.2, (u_s 0, u_s 1), rfl⟩)).mpr hm2
    have hfwd := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s (hQ1_Vsrc1 _ _ _ _ hIn_s) hIn_t hm1
    have hu_ne := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i2 _ j2 (hQ1_Vsrc1 _ _ _ _ hIn_s) hfwd.1).1
    refine ⟨⟨(hMod1_dom i2 _ t).mpr ⟨ht0, hIn_s⟩, hIn_s, hQ1_Vsrc1 _ _ _ _ hIn_s, hfwd.1, ?_⟩,
      ⟨(hMod2_dom j2 _ t).mpr ⟨ht0, hIn_t⟩, hIn_t, (hWop_props i2 j2).2.2.1 (hVt_in_Wop u_t hut t ht0) |>.1⟩,
      hm1⟩
    rw [hfwd.2]
    exact ((hWop_props i2 j2).2.2.1 (hVt_in_Wop u_t hut _ (mul_ne_zero (inv_ne_zero hu_ne) ht0))).1
  have hPair1_full : OpCompModPair O1 O2 c1.affHom i2 j2 (h1SymbolCone Vs) (h1SymbolCone Vt) := by
    refine ⟨h4rf_isOpen_h1SymbolCone hVso, hcone_c Vs, fun z hz => ?_,
      h4rf_isOpen_h1SymbolCone hVto, hcone_c Vt, fun z hz => ?_, fun z hz => ?_⟩
    · set u_s : H3ModQ := ![z.1.1, z.1.2]
      have hus : u_s ∈ Vs := hz.1
      have hut : R2.P.angleInv u_s ∈ Vt := hMapInv hus
      have hang : R2.P.angle (R2.P.angleInv u_s) = u_s := (hR2_angInv u_s (hVs hus).1).2
      have h := hmk_dsrc1 u_s (R2.P.angleInv u_s) z.2 hus hut hz.2 hang
      exact ⟨by simpa [u_s] using h.1, (R2.P.angleInv u_s 0, R2.P.angleInv u_s 1), h.2.1, by simpa [u_s] using h.2.2⟩
    · set u_t : H3ModQ := ![z.1.1, z.1.2]
      have hut : u_t ∈ Vt := hz.1
      have h := hmk_dsrc1 (R2.P.angle u_t) u_t z.2 (hMap hut) hut hz.2 rfl
      exact ⟨by simpa [u_t] using h.2.1, (R2.P.angle u_t 0, R2.P.angle u_t 1), h.1, by simpa [u_t] using h.2.2⟩
    · set u_t : H3ModQ := ![z.1.1, z.1.2]
      have hut : u_t ∈ Vt := hz.1
      have h := hmk_dsrc1 (R2.P.angle u_t) u_t z.2 (hMap hut) hut hz.2 rfl
      exact ⟨(R2.P.angle u_t 0, R2.P.angle u_t 1), ⟨by simpa [h4rf_fin2_eta] using hMap hut, hz.2⟩,
        by simpa [u_t] using h.2.2⟩
  have hWt_in_Wmod : h1SymbolCone Vt ⊆
      {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i2 j2 ∩ opCompModDtgtV2 O1 O2 c2.affHom i2 j2 |
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 pt'.1) j2) pt'.2 ∈ W_op i2 j2} :=
    fun z hz => ⟨⟨hPair1_full.2.2.2.2.2.1 hz, hPair2_full.2.2.2.2.2.1 hz⟩, by
      simpa using hVt_in_Wop ![z.1.1, z.1.2] hz.1 z.2 hz.2⟩
  have hF2_eq_PF1 : opModEqOn (h1SymbolCone Vt) (c2.FMod i2 j2 v.val)
      (O2.modAct x2 j2 (P i2 j2) (c1.FMod i2 j2 v.val)) :=
    (hWop_P i2 j2).2.2.2.2.2 (h1SymbolCone Vs) (h1SymbolCone Vt) hPair1_full hPair2_full hWt_in_Wmod 0 v.val v.property
  have hf1 : opModIsAnalytic 0 (h1SymbolCone Vt) (c1.FMod i2 j2 v.val) :=
    ((hFMod1 i2 j2).1 _ _ hPair1_full).2.2.2 0 v.val v.property
  -- Show root germ of c2.FMod i2 j2 v equals root germ of c1.FMod i2 j2 v at pt
  have hLt_x2 : OpModDomLiftsInto O2 x2 j2 Ut (h1SymbolCone Vt) := by simpa [x2, hbase0] using Lt
  let Ut_W : Set F1PhasePt := Ut ∩ W_op i2 j2
  have hUtW_o : IsOpen Ut_W := Lt.1.inter (hWop_props i2 j2).1
  have hUtW_c : f1IsConic Ut_W := fun z hz c hc => ⟨Lt.2.1 z hz.1 c hc, (hWop_props i2 j2).2.1 z hz.2 c hc⟩
  have hLt_W : OpModDomLiftsInto O2 x2 j2 Ut_W (h1SymbolCone Vt) :=
    ⟨hUtW_o, hUtW_c, Set.inter_subset_left.trans hLt_x2.2.2.1, hLt_x2.2.2.2.1, hLt_x2.2.2.2.2.1,
     hLt_x2.2.2.2.2.2.1, fun z hz => ⟨(hLt_x2.2.2.2.2.2.2 z hz).1, (hLt_x2.2.2.2.2.2.2 z hz).2,
       by simpa using hVt_in_Wop ![z.1.1, z.1.2] hz.1 z.2 hz.2⟩⟩
  have hP_an_W : f1ZIsAnalytic 0 Ut_W (P i2 j2) :=
    h4rf_f1ZIsAnalytic_mono hUtW_o hUtW_c Set.inter_subset_right (hWop_P i2 j2).1
  have hP_u_W : f1FirstUnitClass Ut_W (P i2 j2) :=
    h4rf_f1FirstUnitClass_mono Set.inter_subset_right (hWop_P i2 j2).2.1
  have hPF1_an : opModIsAnalytic 0 (h1SymbolCone Vt) (O2.modAct x2 j2 (P i2 j2) (c1.FMod i2 j2 v.val)) := by
    have h1 := hMod2_an j2 Ut_W (h1SymbolCone Vt) 0 0 (P i2 j2) _ hLt_W hP_an_W hf1
    rwa [zero_add] at h1
  have hGerm_c2_c1 :
      (Quot.mk (H1RootGermRelV1 (O := O2) (x := x2) (i := j2) (p := pt))
        ⟨Ut, h1SymbolCone Vt, hLt_x2, ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩ : H1RootGermV1 O2 x2 j2 pt) =
      Quot.mk _ ⟨Ut, h1SymbolCone Vt, hLt_x2, ht, ⟨c1.FMod i2 j2 v.val, hf1⟩⟩ := by
    have h1 := h4rf_germ_restrict_eq O2 x2 j2 hLt_x2 hLt_W ht ht Set.inter_subset_left Subset.rfl
      ⟨c2.FMod i2 j2 v.val, hf2⟩ ⟨O2.modAct x2 j2 (P i2 j2) (c1.FMod i2 j2 v.val), hPF1_an⟩ hF2_eq_PF1
    have h2 := h4rf_germ_unit_invariant O2 x2 j2 Ut_W (h1SymbolCone Vt) pt hLt_W ht
      (P i2 j2) hP_an_W hP_u_W ⟨c1.FMod i2 j2 v.val, hf1⟩ hPF1_an
    have h3 := (h4rf_germ_restrict_eq O2 x2 j2 hLt_x2 hLt_W ht ht Set.inter_subset_left Subset.rfl
      ⟨c1.FMod i2 j2 v.val, hf1⟩ ⟨c1.FMod i2 j2 v.val, hf1⟩ (h4rf_opModEqOn_refl _ _)).symm
    exact h1.trans (h2.trans h3)
  -- (B) Cross single overlap (i1, j1) ↔ (i2, j2) for c1 using R1 ∈ cover1
  obtain ⟨R1, hR1_mem, w1, hSame_t21, hw1_mem⟩ := hCov1_sky τ2.1 τ2.2 (q 0, q 1)
  set i1 := R1.P.i; set j1 := R1.P.j
  set σ1 := O1.modPatch i1; set τ1 := O2.modPatch j1
  set q1 : H3ModQ := ![w1.1, w1.2]
  have hq1_mem : q1 ∈ R1.window := hw1_mem
  set p1_2 : ℂ × ℂ := (R1.P.angle q1 0, R1.P.angle q1 1)
  rcases R1.P.spec with ⟨_, _, _, hR1_Ws, hR1_Wt, hR1_angAn, hR1_angInvAn, hR1_ang, _, _⟩
  have hSame_t12 : P1P1Same τ1.1 τ1.2 (q1 0, q1 1) τ2.1 τ2.2 (q 0, q 1) :=
    h4rf_p1p1Same_symm (by simpa [q1] using hSame_t21)
  have hC_t12 := h4rf_p1p1Coord_of_same hSame_t12
  have hC_t21 := h4rf_p1p1Coord_of_same (h4rf_p1p1Same_symm hSame_t12)
  have hMap1_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 σ1.1 σ1.2 p1_2) (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) :=
    (hR1_ang q1 (R1.in_parent hq1_mem)).2.2
  have hMap2_c1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
      (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) :=
    (hmk_dsrc1 (R2.P.angle q) q 1 hp2_Vs hq_Vt one_ne_zero rfl).2.2
  have hSame_s12 : P1P1Same σ1.1 σ1.2 p1_2 σ2.1 σ2.2 p2_2 := by
    have hst := hSky2.1 _ _ _ _ _ _ hSame_t12
    obtain ⟨r1, hr1s, hr1v, hr1m⟩ := (hbij1 _ _).mp hMap1_c1
    obtain ⟨r2, hr2s, hr2v, hr2m⟩ := (hbij1 _ _).mp hMap2_c1
    have hr12 := h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 hr1s) (h4rf_atlasSame_trans hAt2 hst hr2s)
    have hss := h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 hr1m)
      (h4rf_atlasSame_trans hAt1 (hArr1.2.2.2.2.2.2.2.1.1 r1 r2 hr1v hr2v hr12) hr2m)
    exact hSky1.2.1.1 _ _ _ _ _ _ hss
  have hC_s12 := h4rf_p1p1Coord_of_same hSame_s12
  have hp1_R1Ws : (p1_2, (1 : ℂ)) ∈ h1SymbolCone R1.P.source :=
    ⟨by rw [h4rf_fin2_eta]; exact (hR1_ang q1 (R1.in_parent hq1_mem)).1, one_ne_zero⟩
  have hq1_R1Wt : ((q1 0, q1 1), (1 : ℂ)) ∈ h1SymbolCone (Metric.ball ![R1.P.center.1, R1.P.center.2] R1.P.radius) :=
    ⟨by rw [h4rf_fin2_eta]; exact R1.in_parent hq1_mem, one_ne_zero⟩
  have hp2_R2Ws : (p2_2, (1 : ℂ)) ∈ h1SymbolCone R2.P.source :=
    ⟨by rw [h4rf_fin2_eta]; exact (hVs hp2_Vs).1, one_ne_zero⟩
  have hq2_R2Wt : ((q 0, q 1), (1 : ℂ)) ∈ h1SymbolCone (Metric.ball ![R2.P.center.1, R2.P.center.2] R2.P.radius) :=
    ⟨by rw [h4rf_fin2_eta]; exact R2.in_parent hq, one_ne_zero⟩
  have hIn_s1 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p1_2) i1 := (hR1_Ws hp1_R1Ws).1.2.1
  have hIn_t1 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1 := (hR1_Wt hq1_R1Wt).1.2.1
  have hIn_s2 : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p2_2) i2 := (hR2_Ws hp2_R2Ws).1.2.1
  have hIn_t2 : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) j2 := by
    simpa [x2, hbase0] using (hR2_Wt hq2_R2Wt).1.2.1
  let y1 := atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p1_2) i1
  let y2 := atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 p2_2) i2
  let y1' := atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1
  let y2' := atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) j2
  have hIn_s_cross : ∀ {a b : ι} {u v0 : ℂ × ℂ},
      P1P1Same (O1.modPatch a).1 (O1.modPatch a).2 u (O1.modPatch b).1 (O1.modPatch b).2 v0 →
      AtlasInChart O1.OY (O1.Q 0 (O1.modPatch b).1 (O1.modPatch b).2 v0) b →
      AtlasInChart O1.OY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 u) b := fun hs' hb =>
    (h4rf_atlasInChart_of_same hAt1 (h4rf_atlasSame_symm hAt1 (hSky1.1 _ _ _ _ _ _ hs')) hb).1
  have hIn_t_cross : ∀ {a b : κ} {u v0 : ℂ × ℂ},
      P1P1Same (O2.modPatch a).1 (O2.modPatch a).2 u (O2.modPatch b).1 (O2.modPatch b).2 v0 →
      AtlasInChart O2.OY (O2.Q x2 (O2.modPatch b).1 (O2.modPatch b).2 v0) b →
      AtlasInChart O2.OY (O2.Q x2 (O2.modPatch a).1 (O2.modPatch a).2 u) b := fun hs' hb =>
    (h4rf_atlasInChart_of_same hAt2 (h4rf_atlasSame_symm hAt2 (hSky2.1 _ _ _ _ _ _ hs')) hb).1
  have hDov1_mem : f1ContactToPhase y1' 1 ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 := by
    have hpc1 := h4rf_f1PhaseToContact_contactToPhase y1' one_ne_zero
    have hOOp2 := (hSkyPhase2 τ1.1 τ1.2 (q1 0, q1 1) 1 one_ne_zero).2.1 j1 j2 hIn_t1 (hIn_t_cross hSame_t12 hIn_t2)
    have hphi_12 : O2.phiY j1 j2 y1' = y2' :=
      (h4rf_atlasSame_trans hAt2 (h4rf_atlasSame_symm hAt2 (h4rf_atlasInChart_same hIn_t1))
        (h4rf_atlasSame_trans hAt2 (hSky2.1 _ _ _ _ _ _ hSame_t12) (h4rf_atlasInChart_same hIn_t2))).2
    have hVtgt1 := (hQ2_Vtgt1 _ _ _ _ hIn_t1).1; have hVtgt2 := (hQ2_Vtgt1 _ _ _ _ hIn_t2).1
    have hinv1 := h4rf_atlasMapsTo_coord hAt2 hAt1 hArr1.2.2.2.2.2.2.2.1 hIn_t1 hVtgt1 hIn_s1 ((hbij1 _ _).mp hMap1_c1)
    have hinv2 := h4rf_atlasMapsTo_coord hAt2 hAt1 hArr1.2.2.2.2.2.2.2.1 hIn_t2 hVtgt2 hIn_s2 ((hbij1 _ _).mp hMap2_c1)
    have hfwd1 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hIn_t1 hMap1_c1
    have hfwd2 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) hIn_t2 hMap2_c1
    have hu1_ne := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hfwd1.1).1
    have hu2_ne := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i2 y2 j2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) hfwd2.1).1
    have hc12_ne : O2.cY j1 j2 y1' ≠ 0 := by
      have h := (hO2.2.2.2.2.2.1 j1 j2).1 hOOp2; rw [hpc1] at h
      exact h4rf_holoLineBundle_ne_zero hAt2 hCon2.1 h
    refine ⟨hOOp2, by rwa [hpc1], by rwa [hpc1, hphi_12], by rw [hpc1]; exact hinv1.1,
      by rw [hpc1, hphi_12]; exact hinv2.1, ?_, ?_⟩
    · dsimp only [opCompPhaseMap]; rw [hpc1, hinv1.2]
      exact (hSkyPhase1 σ1.1 σ1.2 p1_2 _ (mul_ne_zero hu1_ne one_ne_zero)).2.1 i1 i2 hIn_s1 (hIn_s_cross hSame_s12 hIn_s2)
    · dsimp only [opCompPhaseMap, f1ContactSymplect]
      have hpc2' := h4rf_f1PhaseToContact_contactToPhase (O2.phiY j1 j2 y1') (mul_ne_zero (inv_ne_zero hc12_ne) one_ne_zero)
      have h1_eq : (f1ContactToPhase y1' 1).2 0 = 1 := rfl
      rw [hpc1, h1_eq, hpc2', hphi_12, hinv2.2]
      exact (hSkyPhase1 σ2.1 σ2.2 p2_2 _ (mul_ne_zero hu2_ne (mul_ne_zero (inv_ne_zero hc12_ne) one_ne_zero))).1 i2 hIn_s2
  obtain ⟨Vs1_0, Vt1_0, Us1_0, Ut1_0, hVs1_0o, hVt1_0o, hp1_Vs1_0, hq1_Vt1_0, hVs1_0sub, hVt1_0sub,
    _, _, hLs1_0, hLt1_0⟩ := (hCov1_slit R1 hR1_mem).1 q1 hq1_mem
  have hOv_s12_o := h4rf_isOpen_opModDomOv_base hAt1 hQhol1 hMod1 (hO1.1.2.1 i1 i2).1
  have hOv_s21_o := h4rf_isOpen_opModDomOv_base hAt1 hQhol1 hMod1 (hO1.1.2.1 i2 i1).1
  have hOv_t12_o := h4rf_isOpen_opModDomOv_base hAt2 hQhol2 hMod2 (hO2.1.2.1 j1 j2).1
  have hOv_t21_o := h4rf_isOpen_opModDomOv_base hAt2 hQhol2 hMod2 (hO2.1.2.1 j2 j1).1
  have hmk_ov_s : ∀ {a b : ι} {u v0 : ℂ × ℂ}, P1P1Same (O1.modPatch a).1 (O1.modPatch a).2 u
      (O1.modPatch b).1 (O1.modPatch b).2 v0 → AtlasInChart O1.OY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 u) a →
      AtlasInChart O1.OY (O1.Q 0 (O1.modPatch b).1 (O1.modPatch b).2 v0) b →
      (u, (1 : ℂ)) ∈ opModDomOv O1 0 a b := fun {a b u v0} hs' ha hb => by
    have hC := h4rf_p1p1Coord_of_same hs'; have hba := hIn_s_cross hs' hb
    exact ⟨(hMod1_dom a u 1).mpr ⟨one_ne_zero, ha⟩, hC.1, hC.2.1, ha, hba,
      (hSkyPhase1 _ _ u 1 one_ne_zero).2.1 a b ha hba,
      by rw [hC.2.2]; exact (hMod1_dom b v0 1).mpr ⟨one_ne_zero, hb⟩⟩
  have hmk_ov_t : ∀ {a b : κ} {u v0 : ℂ × ℂ}, P1P1Same (O2.modPatch a).1 (O2.modPatch a).2 u
      (O2.modPatch b).1 (O2.modPatch b).2 v0 → AtlasInChart O2.OY (O2.Q x2 (O2.modPatch a).1 (O2.modPatch a).2 u) a →
      AtlasInChart O2.OY (O2.Q x2 (O2.modPatch b).1 (O2.modPatch b).2 v0) b →
      (u, (1 : ℂ)) ∈ opModDomOv O2 x2 a b := fun {a b u v0} hs' ha hb => by
    have hC := h4rf_p1p1Coord_of_same hs'; have hba := hIn_t_cross hs' hb
    exact ⟨(hMod2_dom a u 1).mpr ⟨one_ne_zero, ha⟩, hC.1, hC.2.1, ha, hba,
      (hSkyPhase2 _ _ u 1 one_ne_zero).2.1 a b ha hba,
      by rw [hC.2.2]; exact (hMod2_dom b v0 1).mpr ⟨one_ne_zero, hb⟩⟩
  let U_t1_all : Set F1PhasePt := Ut1_0 ∩ opCompDov O1 O2 c1.affHom i1 i2 j1 j2
  have hUt1_all_o : IsOpen U_t1_all := hLt1_0.1.inter (hTOp1 i1 i2 j1 j2).1.2.1
  have hUt1_all_c : f1IsConic U_t1_all := fun z hz c hc =>
    ⟨hLt1_0.2.1 z hz.1 c hc, (hTOp1 i1 i2 j1 j2).1.2.2.1 z hz.2 c hc⟩
  let B_s2' : Set H3ModQ := Vs ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i2 i1}
  have hBs2'_o : IsOpen B_s2' := hVso.inter hOv_s21_o
  have hp2_Bs2' : R2.P.angle q ∈ B_s2' :=
    ⟨hp2_Vs, hmk_ov_s (h4rf_p1p1Same_symm hSame_s12) hIn_s2 hIn_s1⟩
  let B_t2' : Set H3ModQ := Vt ∩ {u | ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j2 j1}
  have hBt2'_o : IsOpen B_t2' := hVto.inter hOv_t21_o
  have hq2_Bt2' : q ∈ B_t2' :=
    ⟨hq_Vt, hmk_ov_t (h4rf_p1p1Same_symm hSame_t12) hIn_t2 hIn_t1⟩
  have hBs1_base_o : IsOpen (Vs1_0 ∩ {u ∈ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O1 0 i1 i2} |
      (σ1.1 ≠ σ2.1 → u 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord σ1 σ2 (u 0, u 1)).1, (p1p1Coord σ1 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2'}) :=
    hVs1_0o.inter (h4rf_p1p1_preimage_open hOv_s12_o hBs2'_o)
  let B_t1_lift : Set H3ModQ := {u | AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 ∧
    f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1) 1 ∈ U_t1_all}
  have hBt1_lift_o : IsOpen B_t1_lift := h4rf_isOpen_lift_base hAt2 hQhol2 j1 hUt1_all_o
  have hBt1_base_o : IsOpen (Vt1_0 ∩ B_t1_lift ∩
      {u ∈ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j1 j2} |
        (τ1.1 ≠ τ2.1 → u 0 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ) ∈ B_t2'}) :=
    (hVt1_0o.inter hBt1_lift_o).inter (h4rf_p1p1_preimage_open hOv_t12_o hBt2'_o)
  let B_t1 : Set H3ModQ :=
    (Vt1_0 ∩ B_t1_lift ∩
      {u ∈ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j1 j2} |
        (τ1.1 ≠ τ2.1 → u 0 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → u 1 ≠ 0) ∧
        (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ) ∈ B_t2'}) ∩
    R1.P.angle ⁻¹' (Vs1_0 ∩ {u ∈ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O1 0 i1 i2} |
      (σ1.1 ≠ σ2.1 → u 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord σ1 σ2 (u 0, u 1)).1, (p1p1Coord σ1 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2'})
  have hBt1_o : IsOpen B_t1 :=
    (hR1_angAn.continuousOn.mono fun _ h => R1.in_parent (hVt1_0sub h.1.1)).isOpen_inter_preimage hBt1_base_o hBs1_base_o
  have hq1_Bt1 : q1 ∈ B_t1 :=
    ⟨⟨⟨hq1_Vt1_0, ⟨hIn_t1,
        (hLt1_0.2.2.2.2.2.2 ((q1 0, q1 1), 1) ⟨by simpa [h4rf_fin2_eta] using hq1_Vt1_0, one_ne_zero⟩).2,
        hDov1_mem⟩⟩,
      ⟨hmk_ov_t hSame_t12 hIn_t1 hIn_t2, hC_t12.1, hC_t12.2.1,
        by simpa [hC_t12.2.2, h4rf_fin2_eta] using hq2_Bt2'⟩⟩,
     ⟨hp1_Vs1_0, ⟨hmk_ov_s hSame_s12 hIn_s1 hIn_s2, hC_s12.1, hC_s12.2.1,
        by simpa [p1_2, hC_s12.2.2, p2_2, h4rf_fin2_eta] using hp2_Bs2'⟩⟩⟩
  let B_s1 : Set H3ModQ :=
    (Vs1_0 ∩ {u ∈ {w | ((w 0, w 1), (1 : ℂ)) ∈ opModDomOv O1 0 i1 i2} |
      (σ1.1 ≠ σ2.1 → u 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord σ1 σ2 (u 0, u 1)).1, (p1p1Coord σ1 σ2 (u 0, u 1)).2] : H3ModQ) ∈ B_s2'}) ∩
    R1.P.angleInv ⁻¹' B_t1
  have hBs1_o : IsOpen B_s1 :=
    (hR1_angInvAn.continuousOn.mono fun _ h => (hVs1_0sub h.1).1).isOpen_inter_preimage hBs1_base_o hBt1_o
  have hp1_Bs1 : R1.P.angle q1 ∈ B_s1 :=
    ⟨hq1_Bt1.2, by change R1.P.angleInv (R1.P.angle q1) ∈ B_t1
                   rw [(hR1_ang q1 (R1.in_parent hq1_mem)).2.1]; exact hq1_Bt1⟩
  -- Build lifts, overlap pairs, and apply hc1 Clause (5) on h1SymbolCone B_t1
  have hLs1 : OpModDomLiftsInto O1 0 i1 Us1_0 (h1SymbolCone B_s1) :=
    h4rf_lifts_mono hLs1_0 (h4rf_isOpen_h1SymbolCone hBs1_o) (hcone_c B_s1) (fun z hz => ⟨hz.1.1.1, hz.2⟩)
  have hLt1 : OpModDomLiftsInto O2 x2 j1 U_t1_all (h1SymbolCone B_t1) := by
    refine ⟨hUt1_all_o, hUt1_all_c, Set.inter_subset_left.trans hLt1_0.2.2.1,
      h4rf_isOpen_h1SymbolCone hBt1_o, hcone_c B_t1,
      fun z hz => hLt1_0.2.2.2.2.2.1 ⟨hz.1.1.1.1, hz.2⟩,
      fun z hz => ⟨(hLt1_0.2.2.2.2.2.2 z ⟨hz.1.1.1.1, hz.2⟩).1, ?_⟩⟩
    have hsc := hUt1_all_c _ hz.1.1.1.2.2 z.2 hz.2
    rwa [h4rf_f1ContactToPhase_smul, mul_one] at hsc
  have hOv_s12 : OpModOvPair O1 0 i1 i2 (h1SymbolCone B_s2') (h1SymbolCone B_s1) :=
    ⟨h4rf_isOpen_h1SymbolCone hBs2'_o, hcone_c B_s2',
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i2 i1).2.1 (fun _ h => h.2),
     h4rf_isOpen_h1SymbolCone hBs1_o, hcone_c B_s1,
     h4rf_opModDomOv_conic hMod1 (hO1.1.2.1 i1 i2).2.1 (fun _ h => h.1.2.1),
     fun z hz => ⟨hz.1.1.2.2.2.2, hz.2⟩⟩
  have hOv_t12 : OpModOvPair O2 x2 j1 j2 (h1SymbolCone B_t2') (h1SymbolCone B_t1) :=
    ⟨h4rf_isOpen_h1SymbolCone hBt2'_o, hcone_c B_t2',
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j2 j1).2.1 (fun _ h => h.2),
     h4rf_isOpen_h1SymbolCone hBt1_o, hcone_c B_t1,
     h4rf_opModDomOv_conic hMod2 (hO2.1.2.1 j1 j2).2.1 (fun _ h => h.1.2.1),
     fun z hz => ⟨hz.1.1.2.2.2.2, hz.2⟩⟩
  have hv_Bs2'_an : opModIsAnalytic 0 (h1SymbolCone B_s2') v.val :=
    h4rf_opModIsAnalytic_mono (h4rf_isOpen_h1SymbolCone hBs2'_o) (hcone_c B_s2')
      (show h1SymbolCone B_s2' ⊆ h1SymbolCone Vs from fun z hz => ⟨hz.1.1, hz.2⟩) v.property
  have hTau12_v_an : opModIsAnalytic 0 (h1SymbolCone B_s1) (O1.tauMod 0 i1 i2 v.val) :=
    (hMod1_tau i1 i2 _ _ hOv_s12).2.2.2 0 v.val hv_Bs2'_an
  have hF1_Bt2'_an : opModIsAnalytic 0 (h1SymbolCone B_t2') (c1.FMod i2 j2 v.val) :=
    h4rf_opModIsAnalytic_mono (h4rf_isOpen_h1SymbolCone hBt2'_o) (hcone_c B_t2')
      (show h1SymbolCone B_t2' ⊆ h1SymbolCone Vt from fun z hz => ⟨hz.1.1, hz.2⟩) hf1
  have hTau2_F1_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val)) :=
    (hMod2_tau j1 j2 _ _ hOv_t12).2.2.2 0 _ hF1_Bt2'_an
  have hPair1_B1 : OpCompModPair O1 O2 c1.affHom i1 j1 (h1SymbolCone B_s1) (h1SymbolCone B_t1) :=
    ⟨h4rf_isOpen_h1SymbolCone hBs1_o, hcone_c B_s1, fun z hz => hR1_Ws ⟨(hVs1_0sub hz.1.1.1).1, hz.2⟩,
     h4rf_isOpen_h1SymbolCone hBt1_o, hcone_c B_t1, fun z hz => hR1_Wt ⟨R1.in_parent (hVt1_0sub hz.1.1.1.1), hz.2⟩,
     fun z hz => ⟨(R1.P.angle ![z.1.1, z.1.2] 0, R1.P.angle ![z.1.1, z.1.2] 1),
       ⟨⟨by simpa [h4rf_fin2_eta] using hz.1.2,
         by simp only [Set.mem_preimage]
            rw [h4rf_fin2_eta, (hR1_ang _ (R1.in_parent (hVt1_0sub hz.1.1.1.1))).2.1]
            exact hz.1⟩, hz.2⟩,
       (hR1_ang ![z.1.1, z.1.2] (R1.in_parent (hVt1_0sub hz.1.1.1.1))).2.2⟩⟩
  have hF1_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t1) (c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val)) :=
    ((hFMod1 i1 j1).1 _ _ hPair1_B1).2.2.2 0 _ hTau12_v_an
  have hBt1_dov : h1SymbolCone B_t1 ⊆ opCompModDovV2 O1 O2 c1.affHom i1 i2 j1 j2 := fun z hz => by
    have hdt1 := hR1_Wt ⟨R1.in_parent (hVt1_0sub hz.1.1.1.1), hz.2⟩
    have hdt2 := hPair1_full.2.2.2.2.2.1 ⟨(hOv_t12.2.2.2.2.2.2 z hz).1.1, hz.2⟩
    have hov := hOv_t12.2.2.2.2.2.1 hz
    refine ⟨⟨hdt1.1, hov.2.1, hov.2.2.1, hov.2.2.2.2.1, hdt2.1,
      (hLt1.2.2.2.2.2.2 z hz).2.2⟩, hdt1, hdt2⟩
  have hModOv_eq : opModEqOn (h1SymbolCone B_t1)
      (c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val))
      (O2.modAct x2 j1 (c1.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val))) :=
    hModOv1 i1 i2 j1 j2 (h1SymbolCone B_s2') (h1SymbolCone B_t1)
      ⟨h4rf_isOpen_h1SymbolCone hBs2'_o, hcone_c B_s2'⟩
      (fun z hz => ⟨hPair1_full.2.2.1 ⟨hz.1.1, hz.2⟩, hOv_s12.2.2.1 hz⟩)
      ⟨h4rf_isOpen_h1SymbolCone hBt1_o, hcone_c B_t1⟩ hBt1_dov
      (fun z hz q1s hmap => by
        have hq1s_eq := h4rf_sky_preimage_unique hAt1 hAt2 hSky1 hArr1.2.2.2.2.2.2.2.1 hbij1 hmap
          (hR1_ang ![z.1.1, z.1.2] (R1.in_parent (hVt1_0sub hz.1.1.1.1))).2.2
        rw [hq1s_eq]
        exact ⟨hz.1.2.2.2.2.2, hz.2⟩)
      0 v.val hv_Bs2'_an
  have hT1_an : f1ZIsAnalytic 0 U_t1_all (c1.TOp i1 i2 j1 j2) :=
    h4rf_f1ZIsAnalytic_mono hUt1_all_o hUt1_all_c Set.inter_subset_right (hTOp1 i1 i2 j1 j2).1
  have hT1_u : f1FirstUnitClass U_t1_all (c1.TOp i1 i2 j1 j2) :=
    h4rf_f1FirstUnitClass_mono Set.inter_subset_right (hTOp1 i1 i2 j1 j2).2.1
  have hT1_tau_an : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (c1.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val))) := by
    have h1 := hMod2_an j1 U_t1_all (h1SymbolCone B_t1) 0 0 (c1.TOp i1 i2 j1 j2) _ hLt1 hT1_an hTau2_F1_an
    rwa [zero_add] at h1
  -- Evaluate angular reads at ps1 = (p1_2, ps.2) and pt1 = ((q1 0, q1 1), pt.2)
  have hp1_in_Bs1 : (p1_2, ps.2) ∈ h1SymbolCone B_s1 := ⟨by rw [h4rf_fin2_eta]; exact hp1_Bs1, hs.2⟩
  have hq1_in_Bt1 : ((q1 0, q1 1), pt.2) ∈ h1SymbolCone B_t1 := ⟨by rw [h4rf_fin2_eta]; exact hq1_Bt1, ht.2⟩
  have hp1_in_Cs1 : (p1_2, ps.2) ∈ h1SymbolCone (Cs.V R1.s) := ⟨(hVs1_0sub hp1_in_Bs1.1.1.1).2, hs.2⟩
  have hq1_in_Ct1 : ((q1 0, q1 1), pt.2) ∈ h1SymbolCone (Ct1.V R1.t) := ⟨R1.in_target (hVt1_0sub hq1_in_Bt1.1.1.1.1), ht.2⟩
  have hp2_in_Bs2' : ps ∈ h1SymbolCone B_s2' := ⟨by rw [hps_v]; exact hp2_Bs2', hs.2⟩
  have hq2_in_Bt2' : pt ∈ h1SymbolCone B_t2' := ⟨by rw [hpt_v]; exact hq2_Bt2', ht.2⟩
  have hp2_in_Cs2 : ps ∈ h1SymbolCone (Cs.V R2.s) := ⟨(hVs hs.1).2, hs.2⟩
  have hq2_in_Ct2 : pt ∈ h1SymbolCone (Ct2.V R2.t) := ⟨R2.in_target (hVt ht.1), ht.2⟩
  have hGerm_ov :
      (Quot.mk (H1RootGermRelV1 (O := O2) (x := x2) (i := j1) (p := ((q1 0, q1 1), pt.2)))
        ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1, ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hF1_tau_an⟩⟩ :
        H1RootGermV1 O2 x2 j1 ((q1 0, q1 1), pt.2)) =
      Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
        ⟨O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val), hTau2_F1_an⟩⟩ :=
    (h4rf_germ_restrict_eq O2 x2 j1 hLt1 hLt1 hq1_in_Bt1 hq1_in_Bt1 Subset.rfl Subset.rfl
      ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hF1_tau_an⟩
      ⟨O2.modAct x2 j1 (c1.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val)), hT1_tau_an⟩
      hModOv_eq).trans
      (h4rf_germ_unit_invariant O2 x2 j1 U_t1_all (h1SymbolCone B_t1) _ hLt1 hq1_in_Bt1
        (c1.TOp i1 i2 j1 j2) hT1_an hT1_u ⟨_, hTau2_F1_an⟩ hT1_tau_an)
  obtain ⟨Is1, zs1, hzs1, hps1⟩ := h4rf_slit_cover σ1 p1_2 hs.2
  obtain ⟨It1, zt1, hzt1, hpt1⟩ := h4rf_slit_cover τ1 (q1 0, q1 1) ht.2
  obtain ⟨hf1_r, hR1_sl, _⟩ := (hCov1_slit R1 hR1_mem).2 q1 hq1_mem B_s1 B_t1 hBs1_o
    (fun _ h => hVs1_0sub h.1.1) hBt1_o (fun _ h => hVt1_0sub h.1.1.1)
    (fun u hu => ⟨hu.2, by change R1.P.angleInv (R1.P.angle u) ∈ B_t1
                           rw [(hR1_ang u (R1.in_parent (hVt1_0sub hu.1.1.1))).2.1]; exact hu⟩)
    (fun _ h => h.2) Us1_0 U_t1_all hLs1 hLt1 Is1 It1 zs1 zt1 hzs1 hzt1
    (by simp [hps1, p1_2]) (by simp [hpt1]) (by simpa [hps1] using hp1_in_Bs1) (by simpa [hpt1] using hq1_in_Bt1)
    ⟨O1.tauMod 0 i1 i2 v.val, hTau12_v_an⟩
  have hR1_ang_eq :
      h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), pt.2) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hF1_tau_an⟩⟩) =
      ((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
        h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (p1_2, ps.2) hp1_in_Cs1
          (R1.source_index ▸ Quot.mk _ ⟨Us1_0, h1SymbolCone B_s1, hLs1, hp1_in_Bs1,
            ⟨O1.tauMod 0 i1 i2 v.val, hTau12_v_an⟩⟩) := by
    simp only [h1GermSlitReadV1] at hR1_sl
    have hT1 := h4rf_singleLine_angular_eq_pt Ct1 R1.target_base R1.target_index hpt1 hLt1
      (by simpa [hpt1] using hq1_in_Bt1) hq1_in_Bt1
      (by simpa [hpt1] using hq1_in_Ct1) hq1_in_Ct1
      ⟨c1.FMod R1.P.i R1.P.j (O1.tauMod 0 i1 i2 v.val), hf1_r⟩
      ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hF1_tau_an⟩ rfl
    have hS1 := h4rf_singleLine_angular_eq_pt Cs R1.source_base R1.source_index hps1 hLs1
      (by simpa [hps1] using hp1_in_Bs1) hp1_in_Bs1
      (by simpa [hps1] using hp1_in_Cs1) hp1_in_Cs1
      ⟨O1.tauMod 0 i1 i2 v.val, hTau12_v_an⟩
      ⟨O1.tauMod 0 i1 i2 v.val, hTau12_v_an⟩ rfl
    rw [hT1, hS1] at hR1_sl
    have hνs1 := h4rf_flat_read_ne_zero (Cs.flat_iso 0 ⟨R1.s, R1.source_base⟩) hzs1
    have hνt1 := h4rf_flat_read_ne_zero (Ct1.flat_iso x2 ⟨R1.t, R1.target_base⟩) hzt1
    exact mul_right_cancel₀ (mul_ne_zero hνt1 hνs1) (by linear_combination hR1_sl)
  have hLs2' : OpModDomLiftsInto O1 0 i2 Us (h1SymbolCone B_s2') :=
    h4rf_lifts_mono Ls (h4rf_isOpen_h1SymbolCone hBs2'_o) (hcone_c B_s2') (fun z hz => ⟨hz.1.1, hz.2⟩)
  have hLt2' : OpModDomLiftsInto O2 (c2.affHom.base 0) j2 Ut (h1SymbolCone B_t2') :=
    h4rf_lifts_mono Lt (h4rf_isOpen_h1SymbolCone hBt2'_o) (hcone_c B_t2') (fun z hz => ⟨hz.1.1, hz.2⟩)
  have hCs_ang :
      h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (p1_2, ps.2) hp1_in_Cs1
        (R1.source_index ▸ Quot.mk _ ⟨Us1_0, h1SymbolCone B_s1, hLs1, hp1_in_Bs1,
          ⟨O1.tauMod 0 i1 i2 v.val, hTau12_v_an⟩⟩) =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 *
        h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
          (R2.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by
    have hRestr : (Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := i2) (p := ps))
        ⟨Us, h1SymbolCone B_s2', hLs2', hp2_in_Bs2', ⟨v.val, hv_Bs2'_an⟩⟩ : H1RootGermV1 O1 0 i2 ps) =
        Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩ :=
      (h4rf_germ_restrict_eq O1 0 i2 Ls hLs2' hs hp2_in_Bs2' Subset.rfl (fun z hz => ⟨hz.1.1, hz.2⟩)
        v ⟨v.val, hv_Bs2'_an⟩ (h4rf_opModEqOn_refl _ _)).symm
    rw [← hRestr]
    have haux : ∀ (a1 a2 : ι) (hS1 : Cs.index R1.s = a1) (hS2 : Cs.index R2.s = a2)
        (hov : OpModOvPair O1 0 a1 a2 (h1SymbolCone B_s2') (h1SymbolCone B_s1))
        (La : OpModDomLiftsInto O1 0 a1 Us1_0 (h1SymbolCone B_s1))
        (Lb : OpModDomLiftsInto O1 0 a2 Us (h1SymbolCone B_s2'))
        (ht_an : opModIsAnalytic 0 (h1SymbolCone B_s1) (O1.tauMod 0 a1 a2 v.val))
        (hpc : p1p1Coord (O1.modPatch a1) (O1.modPatch a2) p1_2 = ps.1),
        h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (p1_2, ps.2) hp1_in_Cs1
          (hS1 ▸ Quot.mk _ ⟨Us1_0, h1SymbolCone B_s1, La, hp1_in_Bs1, ⟨O1.tauMod 0 a1 a2 v.val, ht_an⟩⟩) =
        O1.rootTrans a1 a2 0 (O1.modPatch a1).1 (O1.modPatch a1).2 p1_2 *
          h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
            (hS2 ▸ Quot.mk _ ⟨Us, h1SymbolCone B_s2', Lb, hp2_in_Bs2', ⟨v.val, hv_Bs2'_an⟩⟩) := by
      intro a1 a2 hS1 hS2 hov La Lb ht_an hpc; subst hS1 hS2
      exact Cs.angular R1.s R2.s 0 R1.source_base R2.source_base Us1_0 Us
        (h1SymbolCone B_s1) (h1SymbolCone B_s2') hov La Lb
        (fun z hz => ⟨(hVs1_0sub hz.1.1.1).2, hz.2⟩) (fun z hz => ⟨(hVs hz.1.1).2, hz.2⟩)
        (p1_2, ps.2) ps hpc hp1_in_Bs1 hp2_in_Bs2' hp1_in_Cs1 hp2_in_Cs2 ⟨v.val, hv_Bs2'_an⟩ ht_an
    exact haux i1 i2 R1.source_index R2.source_index hOv_s12 hLs1 hLs2' hTau12_v_an (hC_s12.2.2.trans hps.symm)
  have hCt_ang :
      h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), pt.2) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val), hTau2_F1_an⟩⟩) =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
        h1GermAngularReadV1 (Ct2.line R2.t) (c2.affHom.base 0) R2.target_base pt hq2_in_Ct2
          (R2.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩) := by
    have hRestr_t :
        (Quot.mk (H1RootGermRelV1 (O := O2) (x := c2.affHom.base 0) (i := j2) (p := pt))
          ⟨Ut, h1SymbolCone B_t2', hLt2', hq2_in_Bt2', ⟨c1.FMod i2 j2 v.val, hF1_Bt2'_an⟩⟩ :
          H1RootGermV1 O2 (c2.affHom.base 0) j2 pt) =
        Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩ := by
      have h1 := (h4rf_germ_restrict_eq O2 (c2.affHom.base 0) j2 Lt hLt2' ht hq2_in_Bt2' Subset.rfl
        (fun z hz => ⟨hz.1.1, hz.2⟩) ⟨c1.FMod i2 j2 v.val, hf1⟩ ⟨c1.FMod i2 j2 v.val, hF1_Bt2'_an⟩
        (h4rf_opModEqOn_refl _ _)).symm
      have h2 : (Quot.mk (H1RootGermRelV1 (O := O2) (x := c2.affHom.base 0) (i := j2) (p := pt))
          ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c1.FMod i2 j2 v.val, hf1⟩⟩ : H1RootGermV1 O2 (c2.affHom.base 0) j2 pt) =
          Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩ := by
        have haux : ∀ (x' : MPt) (hx : x2 = x') (L' : OpModDomLiftsInto O2 x' j2 Ut (h1SymbolCone Vt)),
            (Quot.mk (H1RootGermRelV1 (O := O2) (x := x') (i := j2) (p := pt))
              ⟨Ut, h1SymbolCone Vt, L', ht, ⟨c1.FMod i2 j2 v.val, hf1⟩⟩ : H1RootGermV1 O2 x' j2 pt) =
            Quot.mk _ ⟨Ut, h1SymbolCone Vt, L', ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩ := by
          intro x' hx L'; subst hx
          exact hGerm_c2_c1.symm
        exact haux (c2.affHom.base 0) hbase0 Lt
      exact h1.trans h2
    rw [← hRestr_t]
    exact h4rf_ct2_angular_eq hbase0 (hCt hbase0) R1.t R2.t R1.target_base R2.target_base j1 j2
      R1.target_index R2.target_index U_t1_all Ut (h1SymbolCone B_t1) (h1SymbolCone B_t2')
      hOv_t12 hLt1 hLt2' (fun z hz => ⟨R1.in_target (hVt1_0sub hz.1.1.1.1), hz.2⟩)
      (fun z hz => ⟨R2.in_target (hVt hz.1.1), hz.2⟩)
      ((q1 0, q1 1), pt.2) pt (hC_t12.2.2.trans hpt.symm) hq1_in_Bt1 hq2_in_Bt2' hq1_in_Ct1 hq2_in_Ct2
      ⟨c1.FMod i2 j2 v.val, hF1_Bt2'_an⟩ hTau2_F1_an
  -- Cocycle cancel
  have hp1_1_Bs1 : (p1_2, (1 : ℂ)) ∈ h1SymbolCone B_s1 := ⟨by rw [h4rf_fin2_eta]; exact hp1_Bs1, one_ne_zero⟩
  have hq1_1_Bt1 : ((q1 0, q1 1), (1 : ℂ)) ∈ h1SymbolCone B_t1 := ⟨by rw [h4rf_fin2_eta]; exact hq1_Bt1, one_ne_zero⟩
  have hSkyCoc1 : O1.cY i1 i2 y1 * O1.skyFrame 0 i1 p1_2 =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 * O1.skyFrame 0 i2 p2_2 := by
    simpa [y1, σ1, σ2, hC_s12.2.2] using hMod1_skyCoc i1 i2 (p1_2, 1) (hOv_s12.2.2.2.2.2.1 hp1_1_Bs1)
  have hSkyCoc2 : O2.cY j1 j2 y1' * O2.skyFrame x2 j1 (q1 0, q1 1) =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * O2.skyFrame x2 j2 (q 0, q 1) := by
    simpa [y1', τ1, τ2, hC_t12.2.2] using hMod2_skyCoc j1 j2 ((q1 0, q1 1), 1) (hOv_t12.2.2.2.2.2.1 hq1_1_Bt1)
  have hSame_y12 : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) :=
    h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 (h4rf_atlasInChart_same hIn_s1))
      (h4rf_atlasSame_trans hAt1 (hSky1.1 _ _ _ _ _ _ hSame_s12) (h4rf_atlasInChart_same hIn_s2))
  have hfwd1_1 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hIn_t1 hMap1_c1
  have hfwd1_2 := h4rf_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn_s2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) hIn_t2 hMap2_c1
  have hIn_f2_j2 : y2 ∈ c2.affHom.Vsrc i2 ∧ AtlasInChart O2.OY (c2.affHom.f (i2, y2)) j2 := by
    have h1 := (hR2_Ws hp2_R2Ws).1
    exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  have hUnit_eq2 : c2.affHom.unit i2 j2 y2 = c1.affHom.unit i2 j2 y2 := by
    have hu := (hW_aff_unit i2 i2 j2 y2 y2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) hIn_f2_j2.1
      (by obtain ⟨r, hr, hrW⟩ := hW_aff_nbhd.2 _ ⟨σ2.1, σ2.2, p2_2, rfl⟩
          exact ⟨r, h4rf_atlasSame_trans hAt1 (h4rf_atlasSame_symm hAt1 (h4rf_atlasInChart_same hIn_s2)) hr, hrW⟩)
      (h4rf_atlasSame_refl hAt1 ((hArr1.2.2.2.2.1.1 i2).2 (hQ1_Vsrc1 _ _ _ _ hIn_s2))) hfwd1_2.1 hIn_f2_j2.2).1
    dsimp only [opToCalibratedAffine] at hu
    rw [hCon1.1.2.1 i2 y2 ((hArr1.2.2.2.2.1.1 i2).2 (hQ1_Vsrc1 _ _ _ _ hIn_s2)), mul_one] at hu; exact hu
  have hUnitCoc12 : c2.affHom.unit i2 j2 y2 * O1.cY i1 i2 y1 = O2.cY j1 j2 y1' * c1.affHom.unit i1 j1 y1 := by
    rw [hUnit_eq2]
    have h := (hArr1.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 (hQ1_Vsrc1 _ _ _ _ hIn_s1)
      (hQ1_Vsrc1 _ _ _ _ hIn_s2) hSame_y12 hfwd1_1.1 hfwd1_2.1).1
    dsimp only [opToCalibratedAffine] at h
    rwa [hfwd1_1.2] at h
  have hu1_ne : c1.affHom.unit i1 j1 y1 ≠ 0 := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 (hQ1_Vsrc1 _ _ _ _ hIn_s1) hfwd1_1.1).1
  have hu2_ne : c2.affHom.unit i2 j2 y2 ≠ 0 := by
    rw [hUnit_eq2]; exact (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i2 y2 j2 (hQ1_Vsrc1 _ _ _ _ hIn_s2) hfwd1_2.1).1
  have hSk1_ne : O1.skyFrame 0 i1 p1_2 ≠ 0 := (hMod1_sky i1 (p1_2, 1) ((hMod1_dom i1 p1_2 1).mpr ⟨one_ne_zero, hIn_s1⟩)).2
  have hSk2_ne : O1.skyFrame 0 i2 p2_2 ≠ 0 := (hMod1_sky i2 (p2_2, 1) ((hMod1_dom i2 p2_2 1).mpr ⟨one_ne_zero, hIn_s2⟩)).2
  have hSkt1_ne : O2.skyFrame x2 j1 (q1 0, q1 1) ≠ 0 := (hMod2_sky j1 ((q1 0, q1 1), 1) ((hMod2_dom j1 _ 1).mpr ⟨one_ne_zero, hIn_t1⟩)).2
  have hc2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hy1'_oy : y1' ∈ O2.OY j1 j2 := by
      have h := (hO2.2.2.2.2.2.1 j1 j2).1 (hOv_t12.2.2.2.2.2.1 hq1_1_Bt1).2.2.2.2.2.1
      rwa [h4rf_f1PhaseToContact_contactToPhase _ one_ne_zero] at h
    exact h4rf_holoLineBundle_ne_zero hAt2 hCon2.1 hy1'_oy
  have hRoot2_ne : O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hSkyCoc2; exact mul_ne_zero hc2_ne hSkt1_ne hSkyCoc2
  have hCF : R1.contactFactor q1 * O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, ← hbase0]
    exact h4rf_prop_cocycle_cancel hu1_ne hu2_ne hSk1_ne hSk2_ne hc2_ne hSkyCoc1 hSkyCoc2 hUnitCoc12
  have hAng_eq :
      h1GermAngularReadV1 (Ct2.line R2.t) (c2.affHom.base 0) R2.target_base pt hq2_in_Ct2
        (R2.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩) =
      ((O2.coneFrame (c2.affHom.base 0) / O1.coneFrame 0) * R2.contactFactor q) *
        h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
          (R2.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by
    have hL : h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), pt.2) hq1_in_Ct1
        (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
          ⟨c1.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hF1_tau_an⟩⟩) =
        h1GermAngularReadV1 (Ct1.line R1.t) x2 R1.target_base ((q1 0, q1 1), pt.2) hq1_in_Ct1
          (R1.target_index ▸ Quot.mk _ ⟨U_t1_all, h1SymbolCone B_t1, hLt1, hq1_in_Bt1,
            ⟨O2.tauMod x2 j1 j2 (c1.FMod i2 j2 v.val), hTau2_F1_an⟩⟩) := by rw [hGerm_ov]
    rw [hR1_ang_eq, hCs_ang, hCt_ang] at hL
    apply mul_left_cancel₀ hRoot2_ne
    rw [show O2.coneFrame (c2.affHom.base 0) = O2.coneFrame x2 from congrArg O2.coneFrame hbase0.symm]
    calc O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
            h1GermAngularReadV1 (Ct2.line R2.t) (c2.affHom.base 0) R2.target_base pt hq2_in_Ct2
              (R2.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c2.FMod i2 j2 v.val, hf2⟩⟩)
        = ((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
            (O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 *
              h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
                (R2.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩)) := hL.symm
      _ = (O2.coneFrame x2 / O1.coneFrame 0) * (R1.contactFactor q1 * O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2) *
            h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
              (R2.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by ring
      _ = (O2.coneFrame x2 / O1.coneFrame 0) * (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R2.contactFactor q) *
            h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
              (R2.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by rw [hCF]
      _ = O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
            (((O2.coneFrame x2 / O1.coneFrame 0) * R2.contactFactor q) *
              h1GermAngularReadV1 (Cs.line R2.s) 0 R2.source_base ps hp2_in_Cs2
                (R2.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩)) := by ring
  have hEq_slit :
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct2 R2.target_base R2.target_index)
        (c2.affHom.base 0) (Set.mem_singleton _) (Ct2.flat (c2.affHom.base 0)) It zt hq2_in_Ct2
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c2.FMod R2.P.i R2.P.j v.val, hf2⟩⟩) *
      h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs =
      ((O2.coneFrame (c2.affHom.base 0) / O1.coneFrame 0) * R2.contactFactor q) *
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R2.source_base R2.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs hp2_in_Cs2
        (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) *
      h1ProjectiveFlatReadV1 (Ct2.flat (c2.affHom.base 0)) It zt := by
    simp only [h1GermSlitReadV1]
    have hT2 := h4rf_singleLine_angular_eq_pt Ct2 R2.target_base R2.target_index
      (rfl : h1RootOpMarkV1 It zt = pt) Lt ht ht hq2_in_Ct2 hq2_in_Ct2
      ⟨c2.FMod R2.P.i R2.P.j v.val, hf2⟩ ⟨c2.FMod i2 j2 v.val, hf2⟩ rfl
    have hS2 := h4rf_singleLine_angular_eq_pt Cs R2.source_base R2.source_index
      (rfl : h1RootOpMarkV1 Is zs = ps) Ls hs hs hp2_in_Cs2 hp2_in_Cs2 v v rfl
    rw [hT2, hS2, hAng_eq]; ring
  refine ⟨hf2, hEq_slit, ?_⟩
  · intro hsrc
    have hνs_ne : h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs ≠ 0 :=
      h4rf_flat_read_ne_zero (Cs.flat_iso 0 ⟨R2.s, R2.source_base⟩) hzs
    apply mul_right_cancel₀ hνs_ne
    rw [hEq_slit, hsrc]
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, hps, hpt, p2_2, σ2, i2]
    have hc1_ne : O1.coneFrame 0 ≠ 0 := hhF1_0.1
    have hSk2_ne' : O1.skyFrame 0 R2.P.i (R2.P.angle q 0, R2.P.angle q 1) ≠ 0 := hSk2_ne
    field_simp [hc1_ne, hSk2_ne']

/-! ### 6. Main Theorem Assembly -/

theorem S_h_4c2c_rooted_faithfulness_v1_v1
    (hOpInt : T_h_4c2c_rooted_op_intertwiner_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1) :
    T_h_4c2c_rooted_faithfulness_v1 := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- (1) Unconditional unrefined rooted faithfulness.
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c1 c2 rs rt Cs Ct1 Ct2
      hO1 hO2 hLoc2 hStdT hCt hc1 hc2
    constructor
    · exact fun ⟨_, hP⟩ => hP.1
    · intro hEq
      obtain ⟨W_op, P, hWop_props, hWop_sky, hWop_P, hWop_T⟩ :=
        hOpInt.1 c1 c2 hO1 hO2 hc1.1 hc2.1
          (fun ab1' ab2' z' j hIn => (hc1.2.2.2.1 ab1' ab2' z' j hIn).2)
          hc1.2.2.2.2.1 hc2.2.2.2.2.1 hc1.2.2.2.2.2.1 hc2.2.2.2.2.2.1 hEq
      refine ⟨P, hEq, W_op,
        fun i j => ⟨(hWop_props i j).1, (hWop_props i j).2.1,
          (hWop_props i j).2.2.1, (hWop_props i j).2.2.2.1⟩,
        hWop_sky,
        fun i j => ⟨(hWop_P i j).1, (hWop_P i j).2.1, (hWop_P i j).2.2.1,
          (hWop_P i j).2.2.2.1,
          fun V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hMap1 _ m A hA =>
            (hWop_P i j).2.2.2.2 V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hMap1 m A hA,
          fun W_src W_tgt hP1 hP2 hWt_sub d v hv =>
            h4rf_mod_eq hF1 hG1 hH4b2 hC2b1 hO1 hO2 hLoc2 hStdT hCt hc1 hc2 hEq W_op P
              (fun a b => (hWop_props a b).1) (fun a b => (hWop_props a b).2.1)
              (fun a b => (hWop_props a b).2.2.1) (fun a b => (hWop_props a b).2.2.2.1)
              (fun a b => (hWop_P a b).1) (fun a b => (hWop_P a b).2.1)
              (fun a b => (hWop_P a b).2.2.1) (fun a b => (hWop_P a b).2.2.2.1)
              (fun a b => (hWop_P a b).2.2.2.2) i j W_src W_tgt hP1 hP2 hWt_sub d v hv⟩,
        hWop_T⟩
  · -- (2) Exact normalized-unitary counit uniqueness.
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c1 c2 P P' rs rt Cs Ct1
      hO1 hO2 hc1 hP hP'
    exact hOpInt.2.1 c1 c2 P P' hO1 hO2 hc1.1 hc1.2.2.2.2.1 hP hP'
  · -- (3a) Reflexivity.
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c rs rt Cs Ct hO1 hO2 hc
    exact hOpInt.2.2.1 c hO1 hO2 hc.1 hc.2.1
      (fun ab1' ab2' z' j hIn => (hc.2.2.2.1 ab1' ab2' z' j hIn).2)
      hc.2.2.2.2.1 (fun i1 i2 j1 j2 => (hc.2.2.2.2.2.1 i1 i2 j1 j2).1)
      (fun i j W_src W_tgt hPair d v hv => ((hc.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hPair).2.2.2 d v hv)
  · -- (3b) Symmetry.
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c1 c2 rs rt Cs Ct1 Ct2 hO1 hO2 hc1 hc2 h12
    exact hOpInt.2.2.2.1 c1 c2 hO1 hO2 hc1.1 hc2.1 hc1.2.1 hc1.2.2.2.2.1
      (fun i1 i2 j1 j2 => (hc1.2.2.2.2.2.1 i1 i2 j1 j2).1)
      (fun i1 i2 j1 j2 => (hc2.2.2.2.2.2.1 i1 i2 j1 j2).1)
      (fun i j W_src W_tgt hPair d v hv => ((hc1.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hPair).2.2.2 d v hv)
      (fun i j W_src W_tgt hPair d v hv => ((hc2.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hPair).2.2.2 d v hv)
      h12
  · -- (3c) Transitivity.
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c1 c2 c3 rs rt Cs Ct1 Ct2 Ct3
      hO1 hO2 hc1 hc2 hc3 h12 h23
    exact hOpInt.2.2.2.2 c1 c2 c3 hO1 hO2 hc1.1 hc2.1 hc3.1 hc1.2.1
      hc2.2.2.1 hc2.2.2.2.1 hc1.2.2.2.2.1
      (fun i1 i2 j1 j2 => (hc1.2.2.2.2.2.1 i1 i2 j1 j2).1)
      (fun i1 i2 j1 j2 => (hc2.2.2.2.2.2.1 i1 i2 j1 j2).1)
      (fun i1 i2 j1 j2 => (hc3.2.2.2.2.2.1 i1 i2 j1 j2).1)
      (fun i j W_src W_tgt hPair d v hv => ((hc1.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hPair).2.2.2 d v hv)
      (fun i j W_src W_tgt hPair d v hv => ((hc2.2.2.2.2.2.2.2.1 i j).1 W_src W_tgt hPair).2.2.2 d v hv)
      h12 h23
  · -- (4) Invariance of rooted slit-mark comparison under `OpPhysicalHomEquivV2`.
    intro Lam ι κ α β _ _ O1 O2 rho E phi psi c1 c2 rs rt Cs Ct1 Ct2
      hO1 hO2 hLoc2 hCt hc1 hF2_an hEquiv R2
    exact h4rf_clause4_invariance Cs Ct1 Ct2 hO1 hO2 hLoc2 hCt hc1 hF2_an hEquiv R2

end ProjectiveTwistorEinsteinGerms.Cards

end


