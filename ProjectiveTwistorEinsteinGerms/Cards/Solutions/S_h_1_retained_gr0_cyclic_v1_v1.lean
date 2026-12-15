module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_retained_gr0_cyclic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology BigOperators Matrix Classical Nat

private lemma chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private lemma chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private lemma h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private theorem chosen_mod_sym_congr (hG1 : T_g_1_local_model_v1)
    {V : Set H3ModQ} {rz rθ : ℝ} (hV : IsOpen V) (hz : 0 < rz) (hθ : 0 < rθ)
    {m d : ℤ} {P Q : F1ZSym} {v w : OpModSec}
    (hPQ : f1ZEqOn (h3Tube V rz rθ) P Q) (hvw : opModEqOn (h1SymbolCone V) v w) :
    opModEqOn (h1SymbolCone V) (opStdModAct m d P v) (opStdModAct m d Q w) := by
  have hForm : g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d w) := by
    intro r qt hqt
    have he : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := funext fun j => by fin_cases j <;> rfl
    exact hvw (d - r) ((qt.1 0, qt.1 1), qt.2) ⟨by rw [he]; exact hqt.1, hqt.2⟩
  have hG := (hG1.2.2.2.1 V rz rθ hV hz hθ).2.1 m P Q _ _ hPQ hForm
  intro k pt hpt
  by_cases hk : k ≤ m + d
  · simp only [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act, ite_eq_left hk]
    exact hG (m + d - k).toNat (![pt.1.1, pt.1.2], pt.2) hpt
  · simp [opStdModAct, opModOfH3Form, hk]

private theorem chosen_lift_act (hG : T_g_1_local_model_v1) {V : Set H3ModQ} {r rθ : ℝ}
    (hV : IsOpen V) (hr : 0 < r) (hrθ : 0 < rθ)
    (hOne : f1ZIsAnalytic 0 (h3Tube V r rθ) f1ZOne)
    {m : OpModSec} (hm : opModIsAnalytic 0 (h1SymbolCone V) m) :
    let Q := g1FormToSym 0 (opModToH3Form 0 m)
    f1ZIsAnalytic 0 (h3Tube V r rθ) Q ∧
      opModEqOn (h1SymbolCone V) (opStdModAct 0 0 Q opModGen0) m := by
  intro Q
  have hGeo : opModToH3Set (h1SymbolCone V) = g1ConeDom V := by
    ext p
    have he : (![p.1 0, p.1 1] : H3ModQ) = p.1 := funext fun i => by fin_cases i <;> rfl
    change ((![p.1 0, p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ (p.1 ∈ V ∧ p.2 ≠ 0)
    rw [he]
  have hForm : g1ModIsAnalytic 0 (g1ConeDom V) (opModToH3Form 0 m) := hGeo ▸ hm.2
  have hEl := hG.2.2.1 V r rθ 0 f1ZOne hV hr hrθ
  have hCyc := (hEl hOne).2.2.2.2.2.2.1 _ hForm
  refine ⟨hCyc.1, ?_⟩
  have hGen : opModToH3Form 0 opModGen0 = g1ModGen := by
    funext j q t
    simp [opModToH3Form, opModGen0, g1ModGen]
  intro d p hp
  by_cases hd : d ≤ 0
  · have hz : (0 : ℤ) - (↑((0 - d).toNat) : ℤ) = d := by omega
    have hEq := hCyc.2 (0 - d).toNat (![p.1.1, p.1.2], p.2) hp
    simpa only [opStdModAct, add_zero, opModOfH3Form, h4c2_h3Act_eq_g1Act, hGen,
      ite_eq_left hd, opModToH3Form, Matrix.cons_val_zero, Matrix.cons_val_one, hz] using hEq
  · simp [opStdModAct, opModOfH3Form, hd, hm.1 d (lt_of_not_ge hd) p hp]

private theorem rp_axis_base (q : H3ModQ) :
    h3BaseQ (h1SymbolAxis q) = q := by
  funext k
  fin_cases k <;> rfl

private theorem rp_axis_mem
    {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) :
    h1SymbolAxis q ∈ h3Tube V rZ rTh ∩ h3Lambda0Set := by
  refine ⟨⟨one_ne_zero, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
  · rwa [rp_axis_base]
  · simpa [h1SymbolAxis] using hrZ
  · simpa [h1SymbolAxis] using hrTh
  · simpa [h1SymbolAxis] using hrTh

private theorem rp_std_drop (P : F1ZSym) (v : OpModSec)
    (q : ℂ × ℂ) (t : ℂ) :
    opModPrincipal 0 (opStdModAct 0 0 P v) q t =
      f1Principal 0 P (h1SymbolAxis ![q.1, q.2]) * opModPrincipal 0 v q t := by
  simp only [opModPrincipal, opStdModAct, opModOfH3Form, add_zero, le_refl, ↓reduceIte,
    sub_self, Int.toNat_zero, h3Act, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, zpow_zero, h3ModIterQ, h3ModPiece, opModToH3Form,
    f1Principal, h1SymbolAxis]

private theorem rp_lift_scale {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (y : P9Pt) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (h : f1ContactToPhase y t ∈ U) :
    f1Principal 0 P (f1ContactToPhase y s) = f1Principal 0 P (f1ContactToPhase y t) := by
  have hhom : f1IsHomog 0 U (f1Principal 0 P) := (hP.2.2.2.1 0).2
  have hscale :
      ((f1ContactToPhase y t).1, (s / t) • (f1ContactToPhase y t).2) = f1ContactToPhase y s := by
    have hst : (s / t) * t = s := div_mul_cancel₀ s ht
    refine Prod.ext ?_ ?_
    · rfl
    · funext k
      fin_cases k
      · exact hst
      · change (s / t) * (t * y 2) = s * y 2
        rw [← mul_assoc, hst]
      · change (s / t) * (t * y 3) = s * y 3
        rw [← mul_assoc, hst]
  rw [← hscale]
  simpa only [zpow_zero, one_mul] using hhom _ h (s / t) (div_ne_zero hs ht)

private theorem rp_analytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem cyclic_actual_principal {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {o : (ℂ × ℂ) × ℂ}
    (A : H1SymbolStdChart O x i U W o) (hL : OpModDomLiftsInto O x i U (h1SymbolCone A.V))
    (P : F1ZSym) (v : OpModSec) (hP : f1ZIsAnalytic 0 U P)
    (hv : opModIsAnalytic 0 (h1SymbolCone A.V) v) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone A.V) :
    opModPrincipal 0 (A.iso (O.modAct x i P v)) p.1 p.2 =
      f1Principal 0 P (h1SymbolSkyLift O x i p) * opModPrincipal 0 (A.iso v) p.1 p.2 := by
  have heq := A.intertwines 0 0 P v hP hv 0 p hp
  change opModPrincipal 0 (A.iso (O.modAct x i P v)) p.1 p.2 =
    opModPrincipal 0 (opStdModAct 0 0 (A.straight P) (A.iso v)) p.1 p.2 at heq
  rw [heq, rp_std_drop]
  have hAxisMem := (rp_axis_mem hp.1 A.pos_rZ A.pos_rTheta).1
  have hPull := (A.straight_local.2.2.2.2.1 0 P hP).2 _ hAxisMem
  change f1Principal 0 (A.straight P) _ = f1Principal 0 P (A.phase _) at hPull
  obtain ⟨t, ht, hAxis⟩ := A.axis_mapsTo _ hp.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hAxis
  rw [hPull, hAxis]
  exact congrArg (fun c => c * opModPrincipal 0 (A.iso v) p.1 p.2)
    (rp_lift_scale hP _ hp.2 ht (hL.2.2.2.2.2.2 p hp).2)

private theorem retained_cyclic_source
    (hG : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1) :
    h1HasRetainedGr0CyclicSourceV1 := by
  intro ι O x j Us Ws' os As S operatorPair hChosen hStd hU Ws hLs g
  let Z := h3Tube As.V As.rZ As.rTheta
  have hZo : IsOpen Z := chosen_isOpen_h3Tube As.isOpen_base _ _
  have hZc : f1IsConic Z := chosen_isConic_h3Tube _ _ _
  have hUsS : Us ⊆ S.U := by rw [hU]
  have hBack := operatorPair.backward Z Us hZo hZc (fun _ h => h)
    hLs.1 hLs.2.1 hUsS (fun _ h => S.into_tube (hUsS h))
  have hOne := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 Z hZo hZc).1
  have hGen := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Ws hLs.2.2.2.1 hLs.2.2.2.2.1
  have hg : opModIsAnalytic 0 Ws g := (As.iso_analytic 0 _ hGen).2
  have hgInv : opModEqOn Ws (As.iso g) opModGen0 := (As.iso_inverse 0 _ hGen).2
  have hUnit (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Ws) :
      opModPrincipal 0 (As.iso g) p.1 p.2 = 1 := by
    simpa [opModPrincipal, opModGen0] using hgInv 0 p hp
  have hConeEq : {p ∈ O.modDom x j | (![p.1.1, p.1.2] : H3ModQ) ∈ As.V} = Ws := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.2, ((hStd.1 j).2 p hp.1).1⟩
    · intro hp
      exact ⟨hLs.2.2.2.2.2.1 hp, hp.1⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hChosenMod⟩ := hChosen
  have hMod := hChosenMod As.V As.isOpen_base (fun _ h => h)
  rw [hConeEq] at hMod
  have hStd' := hStd
  obtain ⟨_, _, _, _, _, hAna, _⟩ := hStd'
  have hAnaS (P : F1ZSym) (hP : f1ZIsAnalytic 0 Us P) :
      opModIsAnalytic 0 Ws (O.modAct x j P g) := by
    simpa only [add_zero] using hAna j Us Ws 0 0 P g hLs hP hg
  have hCyclic (v : OpModSec) (hv : opModIsAnalytic 0 Ws v) :
      ∃ P : F1ZSym, f1ZIsAnalytic 0 Us P ∧ opModEqOn Ws (O.modAct x j P g) v := by
    have hm := (As.iso_analytic 0 v hv).1
    obtain ⟨hQ, hQgen⟩ := chosen_lift_act hG As.isOpen_base As.pos_rZ As.pos_rTheta hOne hm
    let Q := g1FormToSym 0 (opModToH3Form 0 (As.iso v))
    let P := operatorPair.inv Q
    have hPA := (hBack.2.2.2.2.1 0 Q hQ).1
    have hRight := operatorPair.right_inv Z hZo hZc (fun _ h => h) 0 Q hQ
    have hEq : opModEqOn Ws (As.iso (O.modAct x j P g)) (As.iso v) := by
      have hCon := chosen_mod_sym_congr (m := 0) (d := 0) hG As.isOpen_base As.pos_rZ As.pos_rTheta
        hRight hgInv
      intro k p hp
      exact (As.intertwines 0 0 P g hPA hg k p hp).trans
        ((hCon k p hp).trans (hQgen k p hp))
    have hInvEq := (hMod.1 0 _ _ (As.iso_analytic 0 _ (hAnaS P hPA)).1 hm hEq).2
    have hsL := (As.iso_inverse 0 _ (hAnaS P hPA)).1
    have hsR := (As.iso_inverse 0 _ hv).1
    have hFull : opModEqOn Ws (O.modAct x j P g) v := by
      intro k p hp
      exact (hsL k p hp).symm.trans ((hInvEq k p hp).trans (hsR k p hp))
    exact ⟨P, hPA, hFull⟩
  refine ⟨hg, hUnit, ?_⟩
  intro v
  obtain ⟨P, hP, hEq⟩ := hCyclic v.val v.property
  refine ⟨P, hP, hEq, ?_⟩
  intro p hp a
  let u : H1SymbolSection Ws := ⟨g, hg⟩
  let w : H1SymbolSection Ws := ⟨opModSmul 0 g, rp_analytic_smul 0 hg⟩
  let au : H1SymbolSection Ws := ⟨opModSmul a g, rp_analytic_smul a hg⟩
  refine ⟨au.property, Quot.sound (H1SymbolFiberRel.balance P hP u w ?_ ?_), ?_⟩
  · intro k q hq
    simpa [w, u, opModAdd, opModSmul] using (hEq k q hq).symm
  · intro k q _
    simp [a, w, u, opModAdd, opModSmul]
  · have hEqIso := As.iso_congr 0 _ _ (hAnaS P hP) v.property hEq 0 p hp
    have hAct := cyclic_actual_principal As hLs P g hP hg p hp
    change opModPrincipal 0 (As.iso (O.modAct x j P g)) p.1 p.2 =
      opModPrincipal 0 (As.iso v.val) p.1 p.2 at hEqIso
    calc
      opModPrincipal 0 (As.iso v.val) p.1 p.2 =
          f1Principal 0 P (h1SymbolSkyLift O x j p) * opModPrincipal 0 (As.iso g) p.1 p.2 :=
        hEqIso.symm.trans hAct
      _ = a := by rw [hUnit p hp, mul_one]

private theorem retained_cyclic_overlap (hSource : h1HasRetainedGr0CyclicSourceV1) :
    h1HasRetainedGr0CyclicOverlapV1 := by
  intro ι O x i j Us Ut Ws' Wt' os ot As At S operatorPair hChosen hStd hU Ws Wt Φ hLs hLt hOv hO hMaps hPhi g
  obtain ⟨hg, _, hCyclic⟩ := hSource As S operatorPair hChosen hStd hU hLs
  have hStd' := hStd
  obtain ⟨_, _, _, _, _, hAna, _⟩ := hStd'
  intro ps hps pt hpt hPhase gain G v hv
  obtain ⟨t, ht, hPhase⟩ := hPhase
  obtain ⟨P, hP, hEq, hCoord⟩ := hCyclic ⟨v, hv⟩
  obtain ⟨_, _, hSrcCoord⟩ := hCoord ps hps
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hTau, _, hSemi, _, _, _, _, _⟩ := hStd
  have hTau := hTau i j Ws Wt hOv
  have hTauA := hTau.2.2.2
  have hTauG := hTauA 0 g hg
  have hPV : opModIsAnalytic 0 Ws (O.modAct x j P g) := by
    simpa only [add_zero] using hAna j Us Ws 0 0 P g hLs hP hg
  have hPP := hPhi.2.2.2.2.1 0 P hP
  have hTgtAn : opModIsAnalytic 0 Wt (O.modAct x i (O.phiOp i j P) (O.tauMod x i j g)) := by
    simpa only [add_zero] using hAna i Ut Wt 0 0 (O.phiOp i j P) _ hLt hPP.1 hTauG
  have hSemi := hSemi i j Us Ut Ws Wt hOv hLs hLt hO hMaps 0 0 P g hP hg
  have hCong := hTau.1 0 _ _ hPV hv hEq
  have hTgtEq : opModEqOn Wt (O.tauMod x i j v)
      (O.modAct x i (O.phiOp i j P) (O.tauMod x i j g)) :=
    fun k p hp => (hCong k p hp).symm.trans (hSemi k p hp)
  have hTgtV := At.iso_congr 0 _ _ (hTauA 0 v hv) hTgtAn hTgtEq 0 pt hpt
  change opModPrincipal 0 (At.iso (O.tauMod x i j v)) pt.1 pt.2 =
    opModPrincipal 0 (At.iso (O.modAct x i (O.phiOp i j P) (O.tauMod x i j g))) pt.1 pt.2 at hTgtV
  have hTgt := cyclic_actual_principal At hLt (O.phiOp i j P) (O.tauMod x i j g) hPP.1 hTauG pt hpt
  have hPull := hPP.2 _ (hLt.2.2.2.2.2.2 pt hpt).2
  change f1Principal 0 (O.phiOp i j P) (h1SymbolSkyLift O x i pt) =
    f1Principal 0 P (Φ (h1SymbolSkyLift O x i pt)) at hPull
  rw [hPhase] at hPull
  have hScale : f1Principal 0 P (h1SymbolSkyLift O x j (ps.1, t)) =
      f1Principal 0 P (h1SymbolSkyLift O x j ps) :=
    rp_lift_scale hP _ hps.2 ht (hLs.2.2.2.2.2.2 ps hps).2
  change opModPrincipal 0 (At.iso (O.tauMod x i j v)) pt.1 pt.2 =
    gain * opModPrincipal 0 (As.iso v) ps.1 ps.2
  rw [hTgtV, hTgt, hPull, hScale, hSrcCoord]
  exact mul_comm _ _

theorem S_h_1_retained_gr0_cyclic_v1_v1
    (hG : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_1_retained_gr0_cyclic_v1 :=
  ⟨retained_cyclic_source hG hA, retained_cyclic_overlap (retained_cyclic_source hG hA)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
