module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_tau_germ_triple_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_retained_gr0_cyclic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

private theorem eqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (hab : opModEqOn W a b) (hbc : opModEqOn W b c) : opModEqOn W a c :=
  fun k p hp => (hab k p hp).trans (hbc k p hp)

private theorem add_congr {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (hab : opModEqOn W a b) :
    opModEqOn W (opModAdd c a) (opModAdd c b) :=
  fun k p hp => congrArg (fun z => c k p.1 p.2 + z) (hab k p hp)

private theorem analytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem analytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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
private theorem h4c2_principal_lift_scale {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (y : P9Pt) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (h : f1ContactToPhase y t ∈ U) :
    f1Principal 0 P (f1ContactToPhase y s) = f1Principal 0 P (f1ContactToPhase y t) := by
  have hhom : f1IsHomog 0 U (f1Principal 0 P) := by
    intro q hq c hc
    simpa only [f1Principal, f1Piece, f1ToDrop, Nat.cast_zero, sub_zero] using
      (hP.2.2.2.1 0).2 q hq c hc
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


private theorem analytic_symbol_mono {U W : Set F1PhasePt} {P : F1ZSym}
    (hWo : IsOpen W) (hWc : f1IsConic W) (hSub : W ⊆ U) (hP : f1ZIsAnalytic 0 U P) :
    f1ZIsAnalytic 0 W P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hSub hq),hWo,hWc,?_,?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hSub,fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩
  · exact fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hSub)

private def tau_fiber
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {U_i U_j : Set F1PhasePt} {W_i W_j : Set ((ℂ × ℂ) × ℂ)}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hi : OpModDomLiftsInto O x i U_i W_i) (hj : OpModDomLiftsInto O x j U_j W_j)
    (hOv : OpModOvPair O x i j W_j W_i) (hUi : U_i ⊆ O.OOp i j)
    (hMaps : Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) U_i U_j)
    {p_i p_j : (ℂ × ℂ) × ℂ} (hpi : p_i ∈ W_i) (hpj : p_j ∈ W_j)
    (hPhase : ∃ t : ℂ, t ≠ 0 ∧
      f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i p_i) =
        h1SymbolSkyLift O x j (p_j.1,t)) :
    H1SymbolFiber O x j U_j W_j p_j → H1SymbolFiber O x i U_i W_i p_i := by
  let τ := O.tauMod x i j
  let k := O.phiOp i j
  have hLocal := hO.2.1 i j U_j U_i hj.1 hj.2.1 hj.2.2.1 hi.1 hi.2.1 hUi hMaps
  have hK0 := hLocal.2.2.2.2.1 0
  have hpiL := (hi.2.2.2.2.2.2 p_i hpi).2
  have hpjL := (hj.2.2.2.2.2.2 p_j hpj).2
  have hpull (P : F1ZSym) (hP : f1ZIsAnalytic 0 U_j P) :
      f1Principal 0 (k P) (h1SymbolSkyLift O x i p_i) = f1Principal 0 P (h1SymbolSkyLift O x j p_j) := by
    obtain ⟨t,ht,hPhase⟩ := hPhase
    have h := (hK0 P hP).2 (h1SymbolSkyLift O x i p_i) hpiL
    change f1Principal 0 (k P) _ =
      f1Principal 0 P (f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i p_i)) at h
    rw [h,hPhase]
    exact h4c2_principal_lift_scale hP _ (hj.2.2.2.2.1 p_j hpj).1 ht hpjL
  have hAct (P : F1ZSym) (v : OpModSec) (hP : f1ZIsAnalytic 0 U_j P) (hv : opModIsAnalytic 0 W_j v) :
      opModIsAnalytic 0 W_j (O.modAct x j P v) := by
    simpa only [add_zero] using hStd.2.2.2.2.2.1 j U_j W_j 0 0 P v hj hP hv
  obtain ⟨hFc,hFa,hFs,hFan⟩ := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j W_j W_i hOv
  have hSemi := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j U_j U_i W_j W_i hOv hj hi hUi hMaps
  let mapSec : H1SymbolSection W_j → H1SymbolSection W_i := fun v => ⟨τ v.val,hFan 0 v.val v.property⟩
  have hRel : ∀ a b, H1SymbolFiberRel O x j U_j W_j p_j a b →
      H1SymbolFiberRel O x i U_i W_i p_i (mapSec a) (mapSec b) := by
    intro a b h
    cases h with
    | agree he =>
      exact .agree (hFc 0 a.val b.val a.property b.property he)
    | lower v hv he =>
      refine .lower (mapSec v) (hFan (-1) v.val hv) ?_
      exact eqOn_trans
        (hFc 0 a.val _ a.property (analytic_add b.property v.property) he)
        (hFa 0 b.val v.val b.property v.property)
    | balance P hP v w ha hb =>
      have hvP := hAct P v.val hP v.property
      have hScale := analytic_smul (f1Principal 0 P (h1SymbolSkyLift O x j p_j)) v.property
      refine .balance (k P) (hK0 P hP).1 (mapSec v) (mapSec w) ?_ ?_
      · exact eqOn_trans
          (hFc 0 a.val _ a.property (analytic_add w.property hvP) ha)
          (eqOn_trans (hFa 0 w.val _ w.property hvP) (add_congr (hSemi 0 0 P v.val hP v.property)))
      · rw [hpull P hP]
        exact eqOn_trans
          (hFc 0 b.val _ b.property (analytic_add w.property hScale) hb)
          (eqOn_trans (hFa 0 w.val _ w.property hScale)
            (add_congr (hFs 0 (f1Principal 0 P (h1SymbolSkyLift O x j p_j)) v.val v.property)))
  exact Quot.lift (fun a => Quot.mk _ (mapSec a)) (fun a b hab => Quot.sound (hRel a b hab))

private theorem tau_fiber_rep
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {U_i U_j : Set F1PhasePt} {W_i W_j : Set ((ℂ × ℂ) × ℂ)}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hi : OpModDomLiftsInto O x i U_i W_i) (hj : OpModDomLiftsInto O x j U_j W_j)
    (hOv : OpModOvPair O x i j W_j W_i) (hUi : U_i ⊆ O.OOp i j)
    (hMaps : Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) U_i U_j)
    {p_i p_j : (ℂ × ℂ) × ℂ} (hpi : p_i ∈ W_i) (hpj : p_j ∈ W_j)
    (hPhase : ∃ t : ℂ, t ≠ 0 ∧
      f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i p_i) =
        h1SymbolSkyLift O x j (p_j.1,t))
    (v : H1SymbolSection W_j) (h : opModIsAnalytic 0 W_i (O.tauMod x i j v.val)) :
    tau_fiber hO hStd hi hj hOv hUi hMaps hpi hpj hPhase (Quot.mk _ v) =
      Quot.mk _ ⟨O.tauMod x i j v.val,h⟩ := rfl

private def include_fibre
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {U : Set F1PhasePt}
    {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hL : OpModDomLiftsInto O x i U W) (hp : p ∈ W) :
    H1SymbolFiber O x i U W p → H1RootGermV1 O x i p :=
  Quot.lift (fun v => Quot.mk _ ⟨U,W,hL,hp,v⟩) (fun v w h =>
    Quot.sound ⟨U,W,hL,hp,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,
      v,w,fun _ _ _ => rfl,fun _ _ _ => rfl,Quot.sound h⟩)

private theorem include_fibre_bij_congr
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {U : Set F1PhasePt}
    {W W' : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hEq : W' = W) (hL : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (hL' : OpModDomLiftsInto O x i U W') (hp' : p ∈ W') :
    Function.Bijective (include_fibre hL' hp') → Function.Bijective (include_fibre hL hp) := by
  subst W'
  exact id

private theorem chosen_fibre_bijective
    (hCyc : T_h_1_retained_gr0_cyclic_v1)
    (hModel : T_h_1_chosen_straightening_germ_model_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {U : Set F1PhasePt}
    {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hL : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (A : H1SymbolStdChart O x i U W p)
    (S : H1ChosenStraighteningPhaseInverseV1 A.V A.rZ A.rTheta A.phase)
    (s : H1ChosenStraighteningOperatorInverseV1 S A.straight)
    (hChosen : H1ChosenStraighteningV1 O x i p.1 A.V A.rZ A.rTheta A.phase A.straight A.iso A.inv)
    (hU : S.U = U) (hW : h1SymbolCone A.V = W) :
    Function.Bijective (include_fibre hL hp) := by
  have hL₀ : OpModDomLiftsInto O x i U (h1SymbolCone A.V) := hW.symm ▸ hL
  have hp' : p ∈ h1SymbolCone A.V := hW.symm ▸ hp
  have hL' : OpModDomLiftsInto O x i S.U (h1SymbolCone A.V) := hU.symm ▸ hL₀
  apply include_fibre_bij_congr hW hL hp hL₀ hp'
  obtain ⟨e,hEv⟩ := hModel p.1 A.V A.rZ A.rTheta A.phase A.straight A.iso A.inv hStd hChosen S s hL' p hp'
  obtain ⟨hg,hUnit,hCycSrc⟩ := hCyc.1 A S s hChosen hStd hU hL₀
  let g := A.inv opModGen0
  let rep (c : ℂ) : H1SymbolSection (h1SymbolCone A.V) :=
    ⟨opModSmul c g,analytic_smul c hg⟩
  let val (v : H1SymbolSection (h1SymbolCone A.V)) := opModPrincipal 0 (A.iso v.val) p.1 p.2
  have hNormal (v : H1SymbolSection (h1SymbolCone A.V)) :
      (Quot.mk _ v : H1SymbolFiber O x i U (h1SymbolCone A.V) p) = Quot.mk _ (rep (val v)) := by
    obtain ⟨P,_,_,h⟩ := hCycSrc v
    obtain ⟨_,he,hv⟩  := h p hp'
    change val v = _ at hv
    rw [hv]
    exact he
  have hRep (c : ℂ) : val (rep c) = c := by
    have h := A.iso_smul 0 c g hg 0 p hp'
    change val (rep c) = c * opModPrincipal 0 (A.iso g) p.1 p.2 at h
    exact h.trans (by rw [hUnit p hp',mul_one])
  have hSub : S.U ⊆ U := by
    intro q hq
    rw [← hU]
    exact hq
  have hRead (v : H1SymbolSection (h1SymbolCone A.V)) :
      e (include_fibre hL₀ hp' (Quot.mk _ v)) = val v := by
    have hh : include_fibre hL₀ hp' (Quot.mk _ v) =
        Quot.mk _ ⟨S.U,h1SymbolCone A.V,hL',hp',v⟩ :=
      Quot.sound ⟨S.U,h1SymbolCone A.V,hL',hp',hSub,
        Subset.rfl,Subset.rfl,Subset.rfl,v,v,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩
    rw [hh]
    exact hEv ⟨S.U,h1SymbolCone A.V,hL',hp',v⟩
  constructor
  · intro a b
    refine Quot.inductionOn a (fun ar => Quot.inductionOn b (fun br h => ?_))
    have hEq := congrArg e h
    rw [hRead ar,hRead br] at hEq
    rw [hNormal ar,hNormal br,hEq]
  · intro v
    refine ⟨Quot.mk _ (rep (e v)),e.injective ?_⟩
    rw [hRead,hRep]

private theorem tau_triple_in_fibre
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {i j k : ι}
    {U_i : Set F1PhasePt} {W_i W_k : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hL : OpModDomLiftsInto O x i U_i W_i) (hp : p ∈ W_i)
    (hPhase3 : U_i ⊆ O.O3Op i j k) (hModule3 : W_i ⊆ opModDom3 O x i j k)
    (hWko : IsOpen W_k) (hWkc : ∀ w ∈ W_k, w.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (w.1,c * w.2) ∈ W_k)
    (hWk : W_k ⊆ opModDomOv O x k j ∩ opModDomOv O x k i)
    (hAng : ∀ w ∈ W_i, (p1p1Coord (O.modPatch i) (O.modPatch k) w.1,w.2) ∈ W_k)
    (v : H1SymbolSection W_k)
    (h₁ : opModIsAnalytic 0 W_i (O.tauMod x i j (O.tauMod x j k v.val)))
    (h₂ : opModIsAnalytic 0 W_i (O.tauMod x i k v.val)) :
    (Quot.mk _ ⟨O.tauMod x i j (O.tauMod x j k v.val),h₁⟩ : H1SymbolFiber O x i U_i W_i p) =
      Quot.mk _ ⟨O.tauMod x i k v.val,h₂⟩ := by
  let C := O.COp i j k
  have hNorm := hO.1.2.2.2.2.2.2.2.1 i j k
  have hC := analytic_symbol_mono hL.1 hL.2.1 hPhase3 hNorm.1
  have hOne : f1Principal 0 C (h1SymbolSkyLift O x i p) = 1 :=
    hNorm.2.1.2 _ (hPhase3 (hL.2.2.2.2.2.2 p hp).2)
  let u : H1SymbolSection W_i := ⟨O.tauMod x i k v.val,h₂⟩
  let z : H1SymbolSection W_i := ⟨opModSmul 0 u.val,analytic_smul 0 h₂⟩
  have hTrip := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j k W_k W_i
    ⟨hWko,hWkc⟩ hWk ⟨hL.2.2.2.1,hL.2.2.2.2.1⟩ hModule3 hAng 0 v.val v.property
  apply Quot.sound (H1SymbolFiberRel.balance C hC u z ?_ ?_)
  · intro d q hq
    simpa [z,opModAdd,opModSmul] using hTrip d q hq
  · intro d q _
    simp [hOne,z,u,opModAdd,opModSmul]

theorem S_h_1_actual_tau_germ_triple_v1_v1
    (hCyc : T_h_1_retained_gr0_cyclic_v1)
    (hModel : T_h_1_chosen_straightening_germ_model_v1) :
    T_h_1_actual_tau_germ_triple_v1 := by
  intro ι Lam O x I U W p hO hStd hL hp hCharts edge Φ hEdges hPhase3 hModule3 hWk
  let fibre (a : Fin 3) := H1SymbolFiber O x (I a) (U a) (W a) (p a)
  let germ (a : Fin 3) := H1RootGermV1 O x (I a) (p a)
  have hBi (a : Fin 3) : Function.Bijective (include_fibre (hL a) (hp a)) := by
    obtain ⟨A,S,s,hChosen,hU,hW⟩ := hCharts a
    exact chosen_fibre_bijective hCyc hModel hStd (hL a) (hp a) A S s hChosen hU hW
  let Q (a : Fin 3) : fibre a ≃ germ a :=
    Equiv.ofBijective (include_fibre (hL a) (hp a)) (hBi a)
  let F (a b : Fin 3) (hab : edge a b) : fibre b → fibre a :=
    let h := hEdges a b hab
    tau_fiber hO hStd (hL a) (hL b) h.1 h.2.1 h.2.2.1 (hp a) (hp b) h.2.2.2
  let E (a b : Fin 3) (hab : edge a b) : germ b → germ a :=
    fun v => Q a (F a b hab ((Q b).symm v))
  have hFRep (a b : Fin 3) (hab : edge a b) (v : H1SymbolSection (W b))
      (h : opModIsAnalytic 0 (W a) (O.tauMod x (I a) (I b) v.val)) :
      F a b hab (Quot.mk _ v) = Quot.mk _ ⟨O.tauMod x (I a) (I b) v.val,h⟩ :=
    rfl
  refine ⟨E,?_,?_⟩
  · intro a b hab hLb hp_b hLa hp_a v h
    change E a b hab (Q b (Quot.mk _ v)) =
      Q a (Quot.mk _ ⟨O.tauMod x (I a) (I b) v.val,h⟩)
    dsimp only [E]
    rw [(Q b).symm_apply_apply,hFRep a b hab v h]
  · let h₀₁ : edge 0 1 := by decide
    let h₁₂ : edge 1 2 := by decide
    let h₀₂ : edge 0 2 := by decide
    have hF (v : fibre 2) : F 0 1 h₀₁ (F 1 2 h₁₂ v) = F 0 2 h₀₂ v := by
      refine Quot.inductionOn v (fun a => ?_)
      have hτ := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let b : H1SymbolSection (W 1) :=
        ⟨O.tauMod x (I 1) (I 2) a.val,(hτ (I 1) (I 2) (W 2) (W 1) (hEdges 1 2 h₁₂).1).2.2.2 0 _ a.property⟩
      have hb := (hτ (I 0) (I 1) (W 1) (W 0) (hEdges 0 1 h₀₁).1).2.2.2 0 _ b.property
      have hc := (hτ (I 0) (I 2) (W 2) (W 0) (hEdges 0 2 h₀₂).1).2.2.2 0 _ a.property
      change F 0 1 h₀₁ (Quot.mk _ b) = F 0 2 h₀₂ (Quot.mk _ a)
      rw [hFRep 0 1 h₀₁ b hb,hFRep 0 2 h₀₂ a hc]
      exact tau_triple_in_fibre hO hStd (hL 0) (hp 0) hPhase3 hModule3
        (hL 2).2.2.2.1 (hL 2).2.2.2.2.1 hWk (hEdges 0 2 h₀₂).1.2.2.2.2.2.2 a hb hc
    intro v
    change E 0 1 h₀₁ (E 1 2 h₁₂ v) = E 0 2 h₀₂ v
    dsimp only [E]
    rw [(Q 1).symm_apply_apply,hF]

end ProjectiveTwistorEinsteinGerms.Cards

end
