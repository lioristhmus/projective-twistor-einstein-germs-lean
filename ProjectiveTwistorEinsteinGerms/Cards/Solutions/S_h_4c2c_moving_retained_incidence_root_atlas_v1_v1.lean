module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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

private lemma h4a_f1ContactToPhase_continuous :
    Continuous (fun yt : (Fin 5 → ℂ) × ℂ => f1ContactToPhase yt.1 yt.2) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun r => ?_; fin_cases r
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 0
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 1
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 4
      exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun r => ?_; fin_cases r
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2
      exact continuous_snd
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2 * yt.1 2
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2 * yt.1 3
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4a_p1p1_dom_isOpen (σ τ : P1P1Chart) :
    IsOpen {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  have h1 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} := by
    by_cases h : σ.1 = τ.1
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.1) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_fst.comp continuous_fst)
  have h2 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} := by
    by_cases h : σ.2 = τ.2
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.2) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_snd.comp continuous_fst)
  exact h1.inter h2

private lemma h4a_p1p1_continuousOn (σ τ : P1P1Chart) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2))
      {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.1) := continuous_fst.comp continuous_fst
    by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.1 h
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
    by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.2 h

private lemma h4a_p1p1_continuousAt (σ τ : P1P1Chart) {pt : (ℂ × ℂ) × ℂ}
    (h1 : σ.1 ≠ τ.1 → pt.1.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → pt.1.2 ≠ 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt :=
  (h4a_p1p1_continuousOn σ τ).continuousAt ((h4a_p1p1_dom_isOpen σ τ).mem_nhds ⟨h1, h2⟩)

/-! ### Part 3b: Unitary Cocycle Twisting `h4TwistOpTuple` -/

private theorem retained_incidence_overlap
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x) :
    (∀ i j, IsOpen (opModDomOv O x i j)) ∧
    (∀ i j, ∀ pt ∈ opModDomOv O x i j,
      pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c * pt.2) ∈ opModDomOv O x i j) ∧
    (∀ i j, ∀ pt ∈ opModDomOv O x i j,
      (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j i) ∧
    (∀ i j, ∀ pt ∈ opModDomOv O x i j,
      ∃ t : ℂ, t ≠ 0 ∧
        f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i pt) =
          h1SymbolSkyLift O x j (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1,t)) ∧
    (∀ i j k, IsOpen (opModDom3 O x i j k) ∧
      (∀ pt ∈ opModDom3 O x i j k,
        pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c * pt.2) ∈ opModDom3 O x i j k)) := by
  obtain ⟨W, hW, _, hxHol, hAt⟩ := hLocal
  have hx : x ∈ W := mem_of_mem_nhds hW
  obtain ⟨hxSky, hCov, hStd⟩ := hAt x hx
  have hSQ := hO.1
  obtain ⟨_,_,_,_,_,hOsub,_,_,_,_,_,_,hCalAff,_,_⟩ := hO
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCalAff.1.1
  have hCont : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCalAff.1.2.1
  have hD1 := hStd.1
  have hD2 := hStd.2.1
  have hP1P1 : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
      (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
      P1P1Same a.1 a.2 q b.1 b.2 (p1p1Coord a b q) := fun a b q h1 h2 => by
    refine ⟨?_, ?_⟩
    · by_cases he : a.1 = b.1
      · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · by_cases he : a.2 = b.2
      · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
  have hSame_in : ∀ (p1 p2 : ι × (Fin 5 → ℂ)) (k : ι),
      AtlasSame O.OY O.phiY p1 p2 → AtlasInChart O.OY p2 k →
      AtlasInChart O.OY p1 k ∧ atlasCoord O.phiY p1 k = atlasCoord O.phiY p2 k := fun p1 p2 k hs hi => by
    have h7 := hAtlas.2.2.2.2.2.2.1 p1.1 p2.1 k p1.2 hs.1 (by simpa [AtlasInChart, hs.2] using hi)
    exact ⟨h7.1, by simpa [atlasCoord, hs.2] using h7.2.symm⟩
  have hSame_symm : ∀ (p1 p2 : ι × (Fin 5 → ℂ)),
      AtlasSame O.OY O.phiY p1 p2 → AtlasSame O.OY O.phiY p2 p1 := fun p1 p2 hs =>
    ⟨by simpa [hs.2] using hAtlas.2.2.2.2.1 p1.1 p2.1 hs.1,
     by simpa [hs.2] using hAtlas.2.2.2.2.2.1 p1.1 p2.1 p1.2 hs.1⟩
  have hPhase_contact : ∀ (y : Fin 5 → ℂ) (t : ℂ), t ≠ 0 →
      f1PhaseToContact (f1ContactToPhase y t) = y := fun y t ht => by
    ext r; fin_cases r <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
  have hPhase_scale : ∀ (y : Fin 5 → ℂ) (s t : ℂ),
      f1ContactToPhase y (s * t) = ((f1ContactToPhase y t).1, s • (f1ContactToPhase y t).2) := fun y s t => by
    refine Prod.ext rfl ?_
    ext r; fin_cases r <;> simp [f1ContactToPhase, mul_assoc]
  have hSymp_ov_rev : ∀ (i j : ι) (y : Fin 5 → ℂ) (t : ℂ), t ≠ 0 →
      y ∈ O.OY i j → f1ContactToPhase y t ∈ O.OOp i j →
      f1ContactToPhase (O.phiY i j y) t ∈ O.OOp j i := fun i j y t ht hy hq => by
    have hmap := (hOsub i j).2 hq
    have hsymp : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y t) =
        f1ContactToPhase (O.phiY i j y) ((O.cY i j y)⁻¹ * t) := by
      rw [f1ContactSymplect, hPhase_contact y t ht]; rfl
    rw [hsymp] at hmap
    have hmul1 : O.cY j i (O.phiY i j y) * O.cY i j y = 1 :=
      (hCont.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)).trans
        (hCont.1.2.1 i y ((hAtlas.2.1 i j).2 hy))
    have hcne : O.cY i j y ≠ 0 := right_ne_zero_of_mul_eq_one hmul1
    have hscaled := (hSQ.2.1 j i).2.1 _ hmap (O.cY i j y) hcne
    rw [← hPhase_scale, mul_inv_cancel_left₀ hcne] at hscaled
    exact hscaled
  have hcoord_inv : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
      (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
      p1p1Coord b a (p1p1Coord a b q) = q := fun a b q _ _ => by
    refine Prod.ext ?_ ?_
    · by_cases he : a.1 = b.1
      · simp [p1p1Coord, p1FactorCoord, he]
      · simp [p1p1Coord, p1FactorCoord, he, Ne.symm he, inv_inv]
    · by_cases he : a.2 = b.2
      · simp [p1p1Coord, p1FactorCoord, he]
      · simp [p1p1Coord, p1FactorCoord, he, Ne.symm he, inv_inv]
  have hcoord_ne : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
      (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
      (b.1 ≠ a.1 → (p1p1Coord a b q).1 ≠ 0) ∧ (b.2 ≠ a.2 → (p1p1Coord a b q).2 ≠ 0) := fun a b q h1 h2 =>
    ⟨fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h1 (Ne.symm h))],
     fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h2 (Ne.symm h))]⟩
  have hov_flip : ∀ (i j : ι) (pt : (ℂ × ℂ) × ℂ), pt ∈ opModDomOv O x i j →
      (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j i := fun i j pt hpt => by
    let σ := O.modPatch i
    let τ := O.modPatch j
    have htne : pt.2 ≠ 0 := ((hD1 i).2 pt hpt.1).1
    have hsame : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (O.Q x τ.1 τ.2 (p1p1Coord σ τ pt.1)) :=
      hxSky.1 σ.1 σ.2 pt.1 τ.1 τ.2 (p1p1Coord σ τ pt.1) (hP1P1 σ τ pt.1 hpt.2.1 hpt.2.2.1)
    have hin_i := hSame_in _ _ i (hSame_symm _ _ hsame) hpt.2.2.2.1
    have hin_j := hSame_in _ _ j (hSame_symm _ _ hsame) hpt.2.2.2.2.1
    have hy_ov : atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i ∈ O.OY i j := by
      simpa [hPhase_contact _ pt.2 htne] using (hOsub i j).1 hpt.2.2.2.2.2.1
    have hphi_eq : O.phiY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) =
        atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord σ τ pt.1)) j := by
      have h7 := hAtlas.2.2.2.2.2.2.1 (O.Q x σ.1 σ.2 pt.1).1 i j (O.Q x σ.1 σ.2 pt.1).2
        hpt.2.2.2.1 hy_ov
      exact h7.2.trans hin_j.2.symm
    refine ⟨hpt.2.2.2.2.2.2, (hcoord_ne σ τ pt.1 hpt.2.1 hpt.2.2.1).1,
      (hcoord_ne σ τ pt.1 hpt.2.1 hpt.2.2.1).2, hin_j.1, hin_i.1, ?_, by
        show (p1p1Coord τ σ (p1p1Coord σ τ pt.1), pt.2) ∈ O.modDom x i
        rw [hcoord_inv σ τ pt.1 hpt.2.1 hpt.2.2.1]; exact hpt.1⟩
    rw [← hphi_eq]
    exact hSymp_ov_rev i j _ pt.2 htne hy_ov hpt.2.2.2.2.2.1
  have hContQ : ∀ (i : ι) (q0 : ℂ × ℂ), AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) i →
      ContinuousAt (fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') i) q0 := by
    intro i q0 hq0
    obtain ⟨k, hk_ev, hk_diff⟩ := hxHol (O.modPatch i).1 (O.modPatch i).2 (x, q0) ⟨hx, trivial⟩
    have hk0 : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) k := hk_ev.self_of_nhds
    have hki : atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) k ∈ O.OY k i := by
      have hsym := hAtlas.2.2.2.2.1 _ k hk0
      have hinv := hAtlas.2.2.2.2.2.1 _ k _ hk0
      have h7 := hAtlas.2.2.2.2.2.2.1 k (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0).1 i _ hsym
        (by simpa [AtlasInChart, hinv] using hq0)
      exact h7.1
    have hcont_k : ContinuousAt (fun q' : ℂ × ℂ =>
        atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k) q0 :=
      (hk_diff.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
    have hcont_phi : ContinuousAt (O.phiY k i)
        (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) k) :=
      ((hAtlas.2.2.2.1 k i).differentiableAt ((hAtlas.2.1 k i).1.mem_nhds hki)).continuousAt
    have hev_k : ∀ᶠ q' in 𝓝 q0, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k := by
      have hcomp : Filter.Tendsto (fun q' : ℂ × ℂ => (x, q')) (𝓝 q0) (𝓝 (x, q0)) :=
        continuousAt_const.prodMk continuousAt_id
      exact hcomp hk_ev
    have hev_ki : ∀ᶠ q' in 𝓝 q0, atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k ∈ O.OY k i :=
      hcont_k.eventually ((hAtlas.2.1 k i).1.mem_nhds hki)
    have hev_eq : (fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') i) =ᶠ[𝓝 q0]
        (fun q' : ℂ × ℂ => O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k)) := by
      filter_upwards [hev_k, hev_ki] with q' h1 h2
      exact (hAtlas.2.2.2.2.2.2.1 _ k i _ h1 h2).2.symm
    exact (hcont_phi.comp
      (f := fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k)
      hcont_k).congr hev_eq.symm
  have hOpenOv : ∀ i j, IsOpen (opModDomOv O x i j) := fun i j => by
    let σ := O.modPatch i
    let τ := O.modPatch j
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have h1 : O.modDom x i ∈ 𝓝 pt := (hD1 i).1.mem_nhds hpt.1
    have h2 : {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} ∈ 𝓝 pt :=
      (h4a_p1p1_dom_isOpen σ τ).mem_nhds ⟨hpt.2.1, hpt.2.2.1⟩
    have hp1_cont : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt :=
      h4a_p1p1_continuousAt σ τ hpt.2.1 hpt.2.2.1
    have h3 : (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) ⁻¹' (O.modDom x j) ∈ 𝓝 pt :=
      hp1_cont.preimage_mem_nhds ((hD1 j).1.mem_nhds hpt.2.2.2.2.2.2)
    have hphase_cont : ContinuousAt (fun p : (ℂ × ℂ) × ℂ =>
        f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 p.1) i) p.2) pt := by
      have hq_c : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => atlasCoord O.phiY (O.Q x σ.1 σ.2 p.1) i) pt :=
        (hContQ i pt.1 hpt.2.2.2.1).comp continuousAt_fst
      exact h4a_f1ContactToPhase_continuous.continuousAt.comp (hq_c.prodMk continuousAt_snd)
    have h4 : (fun p : (ℂ × ℂ) × ℂ => f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 p.1) i) p.2) ⁻¹'
        (O.OOp i j) ∈ 𝓝 pt :=
      hphase_cont.preimage_mem_nhds ((hSQ.2.1 i j).1.mem_nhds hpt.2.2.2.2.2.1)
    filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
    have hin_i : AtlasInChart O.OY (O.Q x σ.1 σ.2 p.1) i := ((hD2 i p.1 p.2).mp hp1).2
    have hin_j' : AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)) j := ((hD2 j _ p.2).mp hp3).2
    have hsame := hxSky.1 σ.1 σ.2 p.1 τ.1 τ.2 (p1p1Coord σ τ p.1) (hP1P1 σ τ p.1 hp2.1 hp2.2)
    exact ⟨hp1, hp2.1, hp2.2, hin_i, (hSame_in _ _ j hsame hin_j').1, hp4, hp3⟩

  have hConeOv : ∀ i j, ∀ pt ∈ opModDomOv O x i j,
      pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c * pt.2) ∈ opModDomOv O x i j := by
    intro i j pt hp
    refine ⟨((hD1 i).2 pt hp.1).1, ?_⟩
    intro c hc
    refine ⟨((hD1 i).2 pt hp.1).2 c hc, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_,
      ((hD1 j).2 _ hp.2.2.2.2.2.2).2 c hc⟩
    rw [hPhase_scale]
    exact (hSQ.2.1 i j).2.1 _ hp.2.2.2.2.2.1 c hc
  refine ⟨hOpenOv,hConeOv,hov_flip,?_,?_⟩
  · intro i j pt hp
    let y := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i
    have ht := ((hD1 i).2 pt hp.1).1
    have hy : y ∈ O.OY i j := by
      simpa [y, hPhase_contact _ pt.2 ht] using (hOsub i j).1 hp.2.2.2.2.2.1
    have hiv := hp.2.2.2.1
    have hmul1 : O.cY j i (O.phiY i j y) * O.cY i j y = 1 :=
      (hCont.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)).trans
        (hCont.1.2.1 i y ((hAtlas.2.1 i j).2 hy))
    have hcne := right_ne_zero_of_mul_eq_one hmul1
    refine ⟨(O.cY i j y)⁻¹ * pt.2,mul_ne_zero (inv_ne_zero hcne) ht,?_⟩
    have hs := hxSky.1 (O.modPatch i).1 (O.modPatch i).2 pt.1
      (O.modPatch j).1 (O.modPatch j).2 (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1)
      (hP1P1 _ _ pt.1 hp.2.1 hp.2.2.1)
    have heq := (hSame_in _ _ j (hSame_symm _ _ hs) hp.2.2.2.2.1).2
    have hxy := (hAtlas.2.2.2.2.2.2.1 _ i j _ hiv hy).2
    have hpEq : O.phiY i j y =
        atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2
          (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1)) j := hxy.trans heq.symm
    change f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y pt.2) =
      f1ContactToPhase _ ((O.cY i j y)⁻¹ * pt.2)
    rw [f1ContactSymplect, hPhase_contact y pt.2 ht, hpEq]
    rfl

  · intro i j k
    constructor
    · rw [isOpen_iff_mem_nhds]
      intro pt hp
      have ho1 := (hOpenOv i j).mem_nhds hp.1.1
      have ho2 := (hOpenOv i k).mem_nhds hp.1.2
      have hχ := h4a_p1p1_continuousAt (O.modPatch i) (O.modPatch j)
        hp.1.1.2.1 hp.1.1.2.2.1
      have ho3 := hχ.preimage_mem_nhds ((hOpenOv j k).mem_nhds hp.2.2.2.2.2.2.2)
      have hLift : ContinuousAt (h1SymbolSkyLift O x i) pt :=
        h4a_f1ContactToPhase_continuous.continuousAt.comp
          (((hContQ i pt.1 hp.1.1.2.2.2.1).comp continuousAt_fst).prodMk continuousAt_snd)
      have ho4 := hLift.preimage_mem_nhds ((hSQ.2.2.1 i j k).1.mem_nhds hp.2.2.2.2.2.2.1)
      filter_upwards [ho1,ho2,ho3,ho4] with p h1 h2 h3 h4
      exact ⟨⟨h1,h2⟩,h2.2.1,h2.2.2.1,h3.2.1,h3.2.2.1,h2.2.2.2.2.1,h4,h3⟩
    · intro pt hp
      refine ⟨(hConeOv i j pt hp.1.1).1,fun c hc => ?_⟩
      refine ⟨⟨(hConeOv i j pt hp.1.1).2 c hc,(hConeOv i k pt hp.1.2).2 c hc⟩,
        hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,?_,
        (hConeOv j k _ hp.2.2.2.2.2.2.2).2 c hc⟩
      rw [hPhase_scale]
      exact (hSQ.2.2.1 i j k).2.1 _ hp.2.2.2.2.2.2.1 c hc

private lemma h4a_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW1 : IsOpen W1) (hCW1 : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d W1 v :=
  ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
   hOW1.preimage (Continuous.prodMk
     (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
       ((continuous_apply 1).comp continuous_fst)) continuous_snd),
   fun _ hpt c hc => (hCW1 _ hpt).2 c hc,
   fun _ hpt => (hCW1 _ hpt).1,
   fun r => ⟨(hv.2.2.2.2.1 r).1.mono fun _ hpt => hsub hpt,
     fun pt hpt c hc => (hv.2.2.2.2.1 r).2 pt (hsub hpt) c hc⟩,
   fun K hK hKW => hv.2.2.2.2.2 K hK (hKW.trans fun _ hpt => hsub hpt)⟩

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private abbrev ModPoint := (ℂ × ℂ) × ℂ

private def angleChange {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι)
    (p : ModPoint) : ModPoint :=
  (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,p.2)

private def overlapPhase {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι)
    (U : Set F1PhasePt) : Set F1PhasePt :=
  O.OOp i j ∩ (f1ContactSymplect (O.phiY i j) (O.cY i j)) ⁻¹' U

private theorem overlapPhase_open_conic {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) {U : Set F1PhasePt}
    (hUo : IsOpen U) (hUc : f1IsConic U) :
    IsOpen (overlapPhase O i j U) ∧ f1IsConic (overlapPhase O i j U) := by
  rcases hO with ⟨hSQ,_,_,_,hUsub,hOsub,_,_,_,_,_,_,hCalAff,_,_⟩
  have hAtlas := hCalAff.1.1
  have hCont := hCalAff.1.2.1
  have ho := (hSQ.2.1 i j).1
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    have hd : y ∈ f1ConicSector := (hUsub i).1 ((hSQ.2.1 i j).2.2 hy.1)
    have hB : f1PhaseToContact y ∈ O.OY i j := (hOsub i j).1 hy.1
    have hpc : ContinuousAt f1PhaseToContact y :=
      h4c2_continuousOn_f1PhaseToContact.continuousAt
        ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hd)
    have hf : ContinuousAt (O.phiY i j) (f1PhaseToContact y) :=
      ((hAtlas.2.2.2.1 i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds hB)).continuousAt
    have hc : ContinuousAt (O.cY i j) (f1PhaseToContact y) :=
      ((hCont.1.1 i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds hB)).continuousAt
    have hn : O.cY i j (f1PhaseToContact y) ≠ 0 := by
      have hmul := (hCont.1.2.2 i j i _ hB (hAtlas.2.2.2.2.1 i j hB)).trans
        (hCont.1.2.1 i _ ((hAtlas.2.1 i j).2 hB))
      exact right_ne_zero_of_mul_eq_one hmul
    have ht := ((hc.comp hpc).inv₀ hn).mul (((continuous_apply 0).comp continuous_snd).continuousAt)
    have hΦ : ContinuousAt (f1ContactSymplect (O.phiY i j) (O.cY i j)) y :=
      h4a_f1ContactToPhase_continuous.continuousAt.comp ((hf.comp hpc).prodMk ht)
    exact Filter.inter_mem (ho.mem_nhds hy.1) (hΦ.preimage_mem_nhds (hUo.mem_nhds hy.2))
  · intro y hy c hc
    refine ⟨(hSQ.2.1 i j).2.1 y hy.1 c hc, ?_⟩
    change f1ContactSymplect (O.phiY i j) (O.cY i j) (y.1,c • y.2) ∈ U
    rw [h4c2_f1ContactSymplect_smul _ _ _ hc]
    exact hUc _ hy.2 c hc

private def overlapSource {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (i j : ι) (W : Set ModPoint) : Set ModPoint :=
  W ∩ opModDomOv O x j i

private def overlapTarget {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (i j : ι) (W : Set ModPoint) : Set ModPoint :=
  opModDomOv O x i j ∩ (angleChange O i j) ⁻¹' overlapSource O x i j W

private theorem overlap_restrict_pair {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {x : MPt} (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    (i j : ι) {U : Set F1PhasePt} {W : Set ModPoint}
    (L : OpModDomLiftsInto O x j U W) :
    let Wj := overlapSource O x i j W
    let Wi := overlapTarget O x i j W
    let Ui := overlapPhase O i j U
    OpModOvPair O x i j Wj Wi ∧
    OpModDomLiftsInto O x j U Wj ∧ OpModDomLiftsInto O x i Ui Wi := by
  intro Wj Wi Ui
  obtain ⟨hOpen,hCon,_hFlip,hPhase,_hThree⟩ := retained_incidence_overlap hO hLocal
  have hWjo : IsOpen Wj := L.2.2.2.1.inter (hOpen j i)
  have hWjc : ∀ pt ∈ Wj, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c * pt.2) ∈ Wj :=
    fun pt hp => ⟨(hCon j i pt hp.2).1,fun c hc =>
      ⟨(L.2.2.2.2.1 pt hp.1).2 c hc,(hCon j i pt hp.2).2 c hc⟩⟩
  have hWio : IsOpen Wi := by
    rw [isOpen_iff_mem_nhds]
    intro pt hp
    have hct := h4a_p1p1_continuousAt (O.modPatch i) (O.modPatch j) hp.1.2.1 hp.1.2.2.1
    exact Filter.inter_mem ((hOpen i j).mem_nhds hp.1)
      (hct.preimage_mem_nhds (hWjo.mem_nhds hp.2))
  have hWic : ∀ pt ∈ Wi, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c * pt.2) ∈ Wi :=
    fun pt hp => ⟨(hCon i j pt hp.1).1, fun c hc =>
      ⟨(hCon i j pt hp.1).2 c hc,(hWjc _ hp.2).2 c hc⟩⟩
  have hUi := overlapPhase_open_conic hO i j L.1 L.2.1
  refine ⟨⟨hWjo,hWjc,Set.inter_subset_right,hWio,hWic,Set.inter_subset_left,fun _ hp => hp.2⟩,
    ⟨L.1,L.2.1,L.2.2.1,hWjo,hWjc,fun _ hp => L.2.2.2.2.2.1 hp.1,
      fun pt hp => L.2.2.2.2.2.2 pt hp.1⟩, ?_⟩
  refine ⟨hUi.1,hUi.2,fun _ hp => (hO.1.2.1 i j).2.2 hp.1,
    hWio,hWic,fun _ hp => hp.1.1,fun pt hp => ⟨hp.1.2.2.2.1,hp.1.2.2.2.2.2.1,?_⟩⟩
  obtain ⟨t, ht, hEq⟩ := hPhase i j pt hp.1
  change f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i pt) ∈ U
  rw [hEq]
  have hRad := hWjc _ hp.2
  have hRad' := hRad.2 (t / pt.2) (div_ne_zero ht hRad.1)
  change ((angleChange O i j pt).1,t / pt.2 * pt.2) ∈ Wj at hRad'
  rw [div_mul_cancel₀ t (show pt.2 ≠ 0 from hRad.1)] at hRad'
  exact (L.2.2.2.2.2.2 _ hRad'.1).2

private def restrict_section {W Z : Set ModPoint}
    (ho : IsOpen Z) (hc : ∀ p ∈ Z, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Z)
    (hSub : Z ⊆ W) (v : H1SymbolSection W) : H1SymbolSection Z :=
  ⟨v.val,h4a_opModIsAnalytic_mono ho hc hSub v.property⟩

private def restrict_fibre {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W Z : Set ModPoint} {p : ModPoint}
    (ho : IsOpen Z) (hc : ∀ p ∈ Z, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Z)
    (hSub : Z ⊆ W) : H1SymbolFiber O x i U W p → H1SymbolFiber O x i U Z p :=
  Quot.lift (fun v => Quot.mk _ (restrict_section ho hc hSub v)) (by
    intro v w h
    apply Quot.sound
    cases h with
    | agree he => exact .agree (fun k z hz => he k z (hSub hz))
    | lower a ha he =>
      exact .lower (restrict_section ho hc hSub a) (h4a_opModIsAnalytic_mono ho hc hSub ha)
        (fun k z hz => he k z (hSub hz))
    | balance P hP a b ha hb =>
      exact .balance P hP (restrict_section ho hc hSub a) (restrict_section ho hc hSub b)
        (fun k z hz => ha k z (hSub hz)) (fun k z hz => hb k z (hSub hz)))

private def include_fibre
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {U : Set F1PhasePt}
    {W : Set ModPoint} {p : ModPoint}
    (hL : OpModDomLiftsInto O x i U W) (hp : p ∈ W) :
    H1SymbolFiber O x i U W p → H1RootGermV1 O x i p :=
  Quot.lift (fun v => Quot.mk _ ⟨U,W,hL,hp,v⟩) (fun v w h =>
    Quot.sound ⟨U,W,hL,hp,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,
      v,w,fun _ _ _ => rfl,fun _ _ _ => rfl,Quot.sound h⟩)

private theorem retained_local_module {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (h : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  obtain ⟨W, hx, _, _, hAt⟩ := h
  exact (hAt x (mem_of_mem_nhds hx)).2.2

private theorem overlap_target_point {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hStd : OpIsLocallyStandardModuleAtV2 O x) {i j : ι} {pi pj : ModPoint}
    {W : Set ModPoint} (hpi : pi ∈ opModDomOv O x i j) (hpj : pj ∈ opModDomOv O x j i)
    (hAngle : (angleChange O i j pi).1 = pj.1)
    (hWc : ∀ p ∈ overlapSource O x i j W,
      p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ overlapSource O x i j W)
    (hp : pj ∈ W) :
    pi ∈ overlapTarget O x i j W := by
  have ht := (hStd.1 i).2 pi hpi.1
  have hs := hWc pj ⟨hp,hpj⟩
  refine ⟨hpi,?_⟩
  have h := hs.2 (pi.2 / pj.2) (div_ne_zero ht.1 hs.1)
  rw [div_mul_cancel₀ pi.2 hs.1] at h
  change ((angleChange O i j pi).1,pi.2) ∈ overlapSource O x i j W
  rw [hAngle]
  exact h

private theorem overlap_lifts_inter {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {U U' : Set F1PhasePt} {W W' : Set ModPoint}
    (h : OpModDomLiftsInto O x i U W) (h' : OpModDomLiftsInto O x i U' W') :
    OpModDomLiftsInto O x i (U ∩ U') (W ∩ W') :=
  ⟨h.1.inter h'.1,fun p hp c hc => ⟨h.2.1 p hp.1 c hc,h'.2.1 p hp.2 c hc⟩,
    fun _ hp => h.2.2.1 hp.1,h.2.2.2.1.inter h'.2.2.2.1,
    fun p hp => ⟨(h.2.2.2.2.1 p hp.1).1, fun c hc =>
      ⟨(h.2.2.2.2.1 p hp.1).2 c hc,(h'.2.2.2.2.1 p hp.2).2 c hc⟩⟩,
    fun _ hp => h.2.2.2.2.2.1 hp.1,
    fun p hp => ⟨(h.2.2.2.2.2.2 p hp.1).1,
      (h.2.2.2.2.2.2 p hp.1).2,(h'.2.2.2.2.2.2 p hp.2).2⟩⟩

private theorem same_section_same_germ {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {p : ModPoint} (a b : H1RootGermRepV1 O x i p)
    (he : a.rep.val = b.rep.val) :
    (Quot.mk _ a : H1RootGermV1 O x i p) = Quot.mk _ b := by
  let L := overlap_lifts_inter a.lift b.lift
  let v := restrict_section L.2.2.2.1 L.2.2.2.2.1 Set.inter_subset_left a.rep
  exact Quot.sound ⟨a.U ∩ b.U,a.W ∩ b.W,L,⟨a.at_point,b.at_point⟩,
    Set.inter_subset_left,Set.inter_subset_right,Set.inter_subset_left,Set.inter_subset_right,
    v,v,fun _ _ _ => rfl,fun k q _ => congrFun (congrFun (congrFun he.symm k) q.1) q.2,rfl⟩

private def transport_germ_rep {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {pi pj : ModPoint}
    (hpi : pi ∈ opModDomOv O x i j) (hpj : pj ∈ opModDomOv O x j i)
    (hAngle : (angleChange O i j pi).1 = pj.1)
    (v : H1RootGermRepV1 O x j pj) : H1RootGermRepV1 O x i pi :=
  let hStd := retained_local_module hLocal
  let pair := overlap_restrict_pair hO hLocal i j v.lift
  let Wj := overlapSource O x i j v.W
  let Wi := overlapTarget O x i j v.W
  let vj := restrict_section pair.1.1 pair.1.2.1 Set.inter_subset_left v.rep
  let an := (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Wj Wi pair.1).2.2.2
  ⟨overlapPhase O i j v.U,Wi,pair.2.2,
    overlap_target_point hStd hpi hpj hAngle pair.1.2.1 v.at_point,
    ⟨O.tauMod x i j v.rep.val,an 0 _ vj.property⟩⟩

private def transport_germ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {pi pj : ModPoint}
    (hpi : pi ∈ opModDomOv O x i j) (hpj : pj ∈ opModDomOv O x j i)
    (hAngle : (angleChange O i j pi).1 = pj.1) :
    H1RootGermV1 O x j pj → H1RootGermV1 O x i pi :=
  Quot.lift (fun v => Quot.mk _ (transport_germ_rep hO hLocal hpi hpj hAngle v)) (by
    intro a b hab
    obtain ⟨U,W,L,hp,hUa,hUb,hWa,hWb,v,w,ha,hb,he⟩ := hab
    let hStd := retained_local_module hLocal
    let pp := overlap_restrict_pair hO hLocal i j L
    let Wj := overlapSource O x i j W
    let Wi := overlapTarget O x i j W
    let Ui := overlapPhase O i j U
    have hp' : pj ∈ Wj := ⟨hp,hpj⟩
    have hpi' : pi ∈ Wi := overlap_target_point hStd hpi hpj hAngle pp.1.2.1 hp
    let rm := restrict_fibre pp.1.1 pp.1.2.1
      (Set.inter_subset_left : Wj ⊆ W) (O := O) (x := x) (i := j) (U := U) (p := pj)
    have hPhase :
        ∃ t : ℂ, t ≠ 0 ∧
          f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i pi) =
            h1SymbolSkyLift O x j (pj.1,t) := by
      obtain ⟨t,hn,ht⟩ := (retained_incidence_overlap hO hLocal).2.2.2.1 i j pi hpi
      have hEq : p1p1Coord (O.modPatch i) (O.modPatch j) pi.1 = pj.1 := hAngle
      exact ⟨t,hn,ht.trans (congrArg (fun q => h1SymbolSkyLift O x j (q,t)) hEq)⟩
    let map := tau_fiber hO hStd pp.2.2 pp.2.1 pp.1 (fun _ h => h.1)
      (fun _ h => h.2) hpi' hp' hPhase
    let res := restrict_section pp.1.1 pp.1.2.1 (Set.inter_subset_left : Wj ⊆ W)
    have hEq := congrArg (fun z => map (rm z)) he
    let tau := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Wj Wi pp.1
    let v' : H1SymbolSection Wi := ⟨O.tauMod x i j v.val,tau.2.2.2 0 _ (res v).property⟩
    let w' : H1SymbolSection Wi := ⟨O.tauMod x i j w.val,tau.2.2.2 0 _ (res w).property⟩
    have he' : (Quot.mk _ v' : H1SymbolFiber O x i Ui Wi pi) = Quot.mk _ w' := hEq
    have hAa : opModIsAnalytic 0 Wj a.rep.val :=
      h4a_opModIsAnalytic_mono pp.1.1 pp.1.2.1 (fun _ h => hWa h.1) a.rep.property
    have hAb : opModIsAnalytic 0 Wj b.rep.val :=
      h4a_opModIsAnalytic_mono pp.1.1 pp.1.2.1 (fun _ h => hWb h.1) b.rep.property
    refine Quot.sound (r := H1RootGermRelV1) ?_
    refine ⟨Ui,Wi,pp.2.2,hpi',fun _ h => ⟨h.1,hUa h.2⟩,fun _ h => ⟨h.1,hUb h.2⟩,
      fun _ h => ⟨h.1,hWa h.2.1,h.2.2⟩,fun _ h => ⟨h.1,hWb h.2.1,h.2.2⟩,
      v',w',?_,?_,he'⟩
    · exact tau.1 0 _ _ hAa (res v).property (fun k p hp => ha k p hp.1)
    · exact tau.1 0 _ _ hAb (res w).property (fun k p hp => hb k p hp.1))

private theorem transport_germ_reads {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {pi pj : ModPoint}
    (hpi : pi ∈ opModDomOv O x i j) (hpj : pj ∈ opModDomOv O x j i)
    (hAngle : (angleChange O i j pi).1 = pj.1)
    (a : H1RootGermRepV1 O x j pj) (b : H1RootGermRepV1 O x i pi)
    (he : b.rep.val = O.tauMod x i j a.rep.val) :
    transport_germ hO hLocal hpi hpj hAngle (Quot.mk _ a) = Quot.mk _ b :=
  same_section_same_germ (transport_germ_rep hO hLocal hpi hpj hAngle a) b he.symm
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
private theorem angleChange_comp {ι : Type} (O : IndependentOperatorTuple ι) (i j k : ι) (p : ModPoint) :
    angleChange O j k (angleChange O i j p) = angleChange O i k p := by
  have h (a b c : Bool) (z : ℂ) :
      p1FactorCoord b c (p1FactorCoord a b z) = p1FactorCoord a c z := by
    cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
  exact Prod.ext (Prod.ext (h _ _ _ _) (h _ _ _ _)) rfl

private theorem support_inter_triple {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    (i j k : ι) {U : Set F1PhasePt} {W : Set ModPoint} (L : OpModDomLiftsInto O x i U W) :
    OpModDomLiftsInto O x i (U ∩ O.O3Op i j k) (W ∩ opModDom3 O x i j k) := by
  have h3 := hO.1.2.2.1 i j k
  have hm := (retained_incidence_overlap hO hLocal).2.2.2.2 i j k
  refine ⟨L.1.inter h3.1, fun p hp c hc => ⟨L.2.1 p hp.1 c hc,h3.2.1 p hp.2 c hc⟩,
    fun _ hp => L.2.2.1 hp.1,L.2.2.2.1.inter hm.1,fun p hp =>
      ⟨(L.2.2.2.2.1 p hp.1).1, fun c hc => ⟨(L.2.2.2.2.1 p hp.1).2 c hc,(hm.2 p hp.2).2 c hc⟩⟩,
    fun _ hp => L.2.2.2.2.2.1 hp.1, fun p hp =>
      ⟨(L.2.2.2.2.2.2 p hp.1).1,(L.2.2.2.2.2.2 p hp.1).2,hp.2.2.2.2.2.2.2.1⟩⟩

private theorem transport_germ_comp {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j k : ι} {p q r : ModPoint}
    (hpq : p ∈ opModDomOv O x i j) (hqp : q ∈ opModDomOv O x j i)
    (hqr : q ∈ opModDomOv O x j k) (hrq : r ∈ opModDomOv O x k j)
    (hpr : p ∈ opModDomOv O x i k) (hrp : r ∈ opModDomOv O x k i)
    (hpqr : p ∈ opModDom3 O x i j k)
    (hc₁ : (angleChange O i j p).1 = q.1)
    (hc₂ : (angleChange O j k q).1 = r.1)
    (hc₃ : (angleChange O i k p).1 = r.1)
    (v : H1RootGermV1 O x k r) :
    transport_germ hO hLocal hpq hqp hc₁ (transport_germ hO hLocal hqr hrq hc₂ v) =
      transport_germ hO hLocal hpr hrp hc₃ v := by
  refine Quot.inductionOn v (fun a => ?_)
  let b := transport_germ_rep hO hLocal hqr hrq hc₂ a
  let l := transport_germ_rep hO hLocal hpq hqp hc₁ b
  let d := transport_germ_rep hO hLocal hpr hrp hc₃ a
  let hLocal' := retained_local_module hLocal
  let L := support_inter_triple hO hLocal i j k (overlap_lifts_inter l.lift d.lift)
  let H := retained_incidence_overlap hO hLocal
  let W := a.W ∩ (opModDomOv O x k j ∩ opModDomOv O x k i)
  let V := (l.W ∩ d.W) ∩ opModDom3 O x i j k
  let U := (l.U ∩ d.U) ∩ O.O3Op i j k
  have ho : IsOpen W := a.lift.2.2.2.1.inter ((H.1 k j).inter (H.1 k i))
  have hc : ∀ z ∈ W, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1,c*z.2) ∈ W :=
    fun z hz => ⟨(a.lift.2.2.2.2.1 z hz.1).1,fun c hc =>
      ⟨(a.lift.2.2.2.2.1 z hz.1).2 c hc,(H.2.1 k j z hz.2.1).2 c hc,(H.2.1 k i z hz.2.2).2 c hc⟩⟩
  have hAng : ∀ z ∈ V, angleChange O i k z ∈ W := by
    intro z hz
    have hl : angleChange O i j z ∈ overlapSource O x i j b.W := hz.1.1.2
    have hb : angleChange O j k (angleChange O i j z) ∈ overlapSource O x j k a.W := hl.1.2
    rw [angleChange_comp] at hb
    have hd : angleChange O i k z ∈ overlapSource O x i k a.W := hz.1.2.2
    exact ⟨hd.1,hb.2,hd.2⟩
  have hp' : p ∈ V := ⟨⟨l.at_point,d.at_point⟩,hpqr⟩
  let vₖ := restrict_section ho hc (Set.inter_subset_left : W ⊆ a.W) a.rep
  let v₁ := restrict_section L.2.2.2.1 L.2.2.2.2.1 (fun _ h => h.1.1) l.rep
  let v₂ := restrict_section L.2.2.2.1 L.2.2.2.2.1 (fun _ h => h.1.2) d.rep
  have he : (Quot.mk _ v₁ : H1SymbolFiber O x i U V p) = Quot.mk _ v₂ :=
    tau_triple_in_fibre hO hLocal' L hp' Set.inter_subset_right Set.inter_subset_right
      ho hc Set.inter_subset_right hAng vₖ v₁.property v₂.property
  change (Quot.mk _ l : H1RootGermV1 O x i p) = Quot.mk _ d
  exact Quot.sound ⟨U,V,L,hp',fun _ h => h.1.1,fun _ h => h.1.2,fun _ h => h.1.1,fun _ h => h.1.2,
    v₁,v₂,fun _ _ _ => rfl,fun _ _ _ => rfl,he⟩
private theorem angleChange_self {ι : Type} (O : IndependentOperatorTuple ι) (i : ι) (p : ModPoint) :
    angleChange O i i p = p := by
  rcases p with ⟨⟨a,b⟩,t⟩
  simp [angleChange,p1p1Coord,p1FactorCoord]

private theorem incidence_repeat {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x) {i j : ι} {p : ModPoint}
    (hp : p ∈ opModDomOv O x i j) :
    p ∈ opModDomOv O x i i ∧ p ∈ opModDom3 O x i j i := by
  have hFlip := (retained_incidence_overlap hO hLocal).2.2.1 i j p hp
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  obtain ⟨_,hCov,hStd⟩ := hAt x (mem_of_mem_nhds hW)
  have hn := (hStd.1 i).2 p hp.1
  have hi := hp.2.2.2.1
  have hj := hp.2.2.2.2.1
  have hP := hCov (O.modPatch i).1 (O.modPatch i).2 p.1 p.2 hn.1
  have hself : p ∈ opModDomOv O x i i := by
    refine ⟨hp.1,fun he => False.elim (he rfl),fun he => False.elim (he rfl),hi,hi,
      hP.2.1 i i hi hi,?_⟩
    change angleChange O i i p ∈ O.modDom x i
    rw [angleChange_self]
    exact hp.1
  have h3 : p ∈ opModDom3 O x i j i := by
    refine ⟨⟨hp,hself⟩,fun he => False.elim (he rfl),fun he => False.elim (he rfl),
      hFlip.2.1,hFlip.2.2.1,hi,hP.2.2.1 i j i hi hj hi,hFlip⟩
  exact ⟨hself,h3⟩

private theorem transport_germ_diag {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i : ι} {p : ModPoint} (hp : p ∈ opModDomOv O x i i)
    (v : H1RootGermV1 O x i p) :
    transport_germ hO hLocal hp hp (congrArg Prod.fst (angleChange_self O i p)) v = v := by
  refine Quot.inductionOn v (fun a => ?_)
  let H := retained_incidence_overlap hO hLocal
  let W := overlapSource O x i i a.W
  have hWo : IsOpen W := a.lift.2.2.2.1.inter (H.1 i i)
  have hWc : ∀ z ∈ W, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1,c*z.2) ∈ W :=
    fun z hz => ⟨(H.2.1 i i z hz.2).1,fun c hc =>
      ⟨(a.lift.2.2.2.2.1 z hz.1).2 c hc,(H.2.1 i i z hz.2).2 c hc⟩⟩
  have hPair : OpModOvPair O x i i W W := by
    refine ⟨hWo,hWc,Set.inter_subset_right,hWo,hWc,Set.inter_subset_right,fun z hz => ?_⟩
    change angleChange O i i z ∈ W
    simpa only [angleChange_self] using hz
  have hL : OpModDomLiftsInto O x i a.U W :=
    ⟨a.lift.1,a.lift.2.1,a.lift.2.2.1,hWo,hWc,fun _ hz => a.lift.2.2.2.2.2.1 hz.1,
      fun z hz => a.lift.2.2.2.2.2.2 z hz.1⟩
  let hStd := retained_local_module hLocal
  let ar := restrict_section hWo hWc (Set.inter_subset_left : W ⊆ a.W) a.rep
  have han := (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i W W hPair).2.2.2 0 _ ar.property
  let b : H1RootGermRepV1 O x i p :=
    ⟨a.U,W,hL,⟨a.at_point,hp⟩,⟨O.tauMod x i i a.rep.val,han⟩⟩
  rw [transport_germ_reads hO hLocal hp hp _ a b rfl]
  have he := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i W 0 _ hPair ar.property
  exact Quot.sound ⟨a.U,W,hL,b.at_point,Subset.rfl,Subset.rfl,Subset.rfl,Set.inter_subset_left,
    ar,ar,he,fun _ _ _ => rfl,rfl⟩

private theorem angleChange_inv {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι) (p : ModPoint) :
    angleChange O j i (angleChange O i j p) = p :=
  (angleChange_comp O i j i p).trans (angleChange_self O i p)

private def transport_germ_equiv {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p q : ModPoint}
    (hp : p ∈ opModDomOv O x i j) (hq : q ∈ opModDomOv O x j i)
    (hχ : (angleChange O i j p).1 = q.1) :
    H1RootGermV1 O x j q ≃ H1RootGermV1 O x i p := by
  have hχ' : (angleChange O j i q).1 = p.1 := by
    have he := congrArg Prod.fst (angleChange_inv O i j p)
    change p1p1Coord (O.modPatch j) (O.modPatch i) _ = _ at he
    rw [hχ] at he
    exact he
  have hpp := incidence_repeat hO hLocal hp
  have hqq := incidence_repeat hO hLocal hq
  refine ⟨transport_germ hO hLocal hp hq hχ,transport_germ hO hLocal hq hp hχ',?_,?_⟩
  · intro v
    exact (transport_germ_comp hO hLocal hq hp hp hq hqq.1 hqq.1 hqq.2
      hχ' hχ (congrArg Prod.fst (angleChange_self O j q)) v).trans
        (transport_germ_diag hO hLocal hqq.1 v)
  · intro v
    exact (transport_germ_comp hO hLocal hp hq hq hp hpp.1 hpp.1 hpp.2
      hχ hχ' (congrArg Prod.fst (angleChange_self O i p)) v).trans
        (transport_germ_diag hO hLocal hpp.1 v)
private def pull_module_angle {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι)
    (v : OpModSec) : OpModSec :=
  fun d q t => v d (p1p1Coord (O.modPatch i) (O.modPatch j) q) t

private def angleChangeFin {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι)
    (q : H3ModQ) : H3ModQ :=
  h1ProjectiveAngleV1 (angleChange O i j ((q 0,q 1),1))

private theorem angular_analytic_at {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι}
    {q : H3ModQ}
    (h₀ : (O.modPatch i).1 ≠ (O.modPatch j).1 → q 0 ≠ 0)
    (h₁ : (O.modPatch i).2 ≠ (O.modPatch j).2 → q 1 ≠ 0) :
    AnalyticAt ℂ (angleChangeFin O i j) q := by
  rw [analyticAt_pi_iff]
  intro k
  fin_cases k
  · change AnalyticAt ℂ (fun w : H3ModQ => p1FactorCoord (O.modPatch i).1 (O.modPatch j).1 (w 0)) q
    have h : AnalyticAt ℂ (fun w : H3ModQ => w 0) q :=
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q
    by_cases he : (O.modPatch i).1 = (O.modPatch j).1
    · simpa only [p1FactorCoord,he,ite_true] using h
    · simp only [p1FactorCoord,he,ite_false]
      have hInv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (q 0) := analyticAt_inv (h₀ he)
      exact hInv.comp (f := fun w : H3ModQ => w 0) h
  · change AnalyticAt ℂ (fun w : H3ModQ => p1FactorCoord (O.modPatch i).2 (O.modPatch j).2 (w 1)) q
    have h : AnalyticAt ℂ (fun w : H3ModQ => w 1) q :=
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q
    by_cases he : (O.modPatch i).2 = (O.modPatch j).2
    · simpa only [p1FactorCoord,he,ite_true] using h
    · simp only [p1FactorCoord,he,ite_false]
      have hInv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (q 1) := analyticAt_inv (h₁ he)
      exact hInv.comp (f := fun w : H3ModQ => w 1) h

private theorem h1_symbol_cone_open {V : Set H3ModQ} (hV : IsOpen V) :
    IsOpen (h1SymbolCone V) :=
  (hV.preimage ((continuous_pi fun r => by
      fin_cases r
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst) : Continuous h1ProjectiveAngleV1)).inter
    (isOpen_ne.preimage continuous_snd)

private theorem h1_symbol_cone_conic (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2,fun _ hc => ⟨h.1,mul_ne_zero hc h.2⟩⟩

private theorem pull_module_analytic {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {V W : Set H3ModQ} {d : ℤ} {v : OpModSec}
    (hV : IsOpen V) (hSub : h1SymbolCone V ⊆ opModDomOv O x i j)
    (hMaps : Set.MapsTo (angleChangeFin O i j) V W)
    (hv : opModIsAnalytic d (h1SymbolCone W) v) :
    opModIsAnalytic d (h1SymbolCone V) (pull_module_angle O i j v) := by
  let B : H3ModPt → H3ModPt := fun z => (angleChangeFin O i j z.1,z.2)
  have hFin : ∀ q : H3ModQ, (![q 0,q 1] : H3ModQ) = q := by
    intro q; funext k; fin_cases k <;> rfl
  have hAn (z : H3ModPt) (hz : z ∈ opModToH3Set (h1SymbolCone V)) :
      AnalyticAt ℂ B z := by
    have hO := hSub hz
    have hA := angular_analytic_at (O := O) (i := i) (j := j) (q := z.1) hO.2.1 hO.2.2.1
    exact ((hA.comp analyticAt_fst).prod analyticAt_snd)
  have hB : Set.MapsTo B (opModToH3Set (h1SymbolCone V)) (opModToH3Set (h1SymbolCone W)) := by
    intro z hz
    have hV' : z.1 ∈ V := by simpa only [h1ProjectiveAngleV1,hFin] using hz.1
    change (![_,_] : H3ModQ) ∈ W ∧ z.2 ≠ 0
    rw [hFin]
    exact ⟨hMaps hV',hz.2⟩
  have ho := h1_symbol_cone_open hV
  have hc := h1_symbol_cone_conic V
  refine ⟨?_,ho.preimage (Continuous.prodMk
      (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
        ((continuous_apply 1).comp continuous_fst)) continuous_snd),
    fun _ hpt c hc' => (hc _ hpt).2 c hc',
    fun _ hpt => (hc _ hpt).1,?_,?_⟩
  · intro k hk p hp
    have hz : (h1ProjectiveAngleV1 p,p.2) ∈ opModToH3Set (h1SymbolCone V) := by
      rcases p with ⟨⟨u,w⟩,t⟩
      exact hp
    exact hv.1 k hk _ (hB hz)
  · intro r
    refine ⟨fun z hz => ((hv.2.2.2.2.1 r).1 (B z) (hB hz)).comp (hAn z hz),?_⟩
    intro z hz c hc'
    exact (hv.2.2.2.2.1 r).2 (B z) (hB hz) c hc'
  · intro K hK hKW
    have hBc : ContinuousOn B (opModToH3Set (h1SymbolCone V)) :=
      fun z hz => (hAn z hz).continuousAt.continuousWithinAt
    have hKc : IsCompact (B '' K) := hK.image_of_continuousOn (hBc.mono hKW)
    obtain ⟨M,A,hM,hA,hBd⟩ := hv.2.2.2.2.2 (B '' K) hKc (fun _ ⟨z,hz,he⟩ => he ▸ hB (hKW hz))
    exact ⟨M,A,hM,hA,fun r z hz => hBd r (B z) ⟨z,hz,rfl⟩⟩
private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma h4c1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩


private lemma h4c1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {u1 u2 u3 : Bool} {x1 x2 x3 : ℂ},
      P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := by
    intro u1 u2 u3 x1 x2 x3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hx1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hx1, rfl⟩
      · have heq : u1 = u3 := by cases u1 <;> cases u2 <;> cases u3 <;> simp_all
        exact Or.inl ⟨heq, (inv_inv x1).symm⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩


private lemma h4c1_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q' = p1p1Coord σ τ q := by
  have h1 : (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ q'.1 = (p1p1Coord σ τ q).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q'.2 = (p1p1Coord σ τ q).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩


private theorem retained_J_sq (σ υ : P1P1Chart) (p : ℂ × ℂ)
    (h₀ : σ.1 ≠ υ.1 → p.1 ≠ 0) (h₁ : σ.2 ≠ υ.2 → p.2 ≠ 0) :
    h4P1RootTrans σ υ p ^ 2 = h1RootRelJacV1 σ υ p := by
  let a := if σ.1 = υ.1 then (1 : ℂ) else -(p.1 ^ 2)⁻¹
  let b := if σ.2 = υ.2 then (1 : ℂ) else -(p.2 ^ 2)⁻¹
  have hDa : HasFDerivAt (fun z : ℂ × ℂ => p1FactorCoord σ.1 υ.1 z.1)
      (a • ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
    by_cases h : σ.1 = υ.1
    · simp only [p1FactorCoord, a, h, ite_true, one_smul]
      exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    · simp only [p1FactorCoord, a, h, ite_false]
      exact (hasDerivAt_inv (h₀ h)).comp_hasFDerivAt p (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hDb : HasFDerivAt (fun z : ℂ × ℂ => p1FactorCoord σ.2 υ.2 z.2)
      (b • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
    by_cases h : σ.2 = υ.2
    · simp only [p1FactorCoord, b, h, ite_true, one_smul]
      exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    · simp only [p1FactorCoord, b, h, ite_false]
      exact (hasDerivAt_inv (h₁ h)).comp_hasFDerivAt p (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  have hD : fderiv ℂ (p1p1Coord σ υ) p =
      (a • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℂ ℂ ℂ) :=
    (hDa.prodMk hDb).fderiv
  have hJac : h1RootRelJacV1 σ υ p = a * b := by
    unfold h1RootRelJacV1
    rw [hD]
    simp
  have hSq (u v : Bool) (z : ℂ) (hn : u ≠ v → z ≠ 0) :
      (if u = v then (1 : ℂ) else (h4P1Phase u / h4P1Phase v) * z⁻¹) ^ 2 =
        if u = v then 1 else -(z ^ 2)⁻¹ := by
    cases u <;> cases v <;> simp [h4P1Phase]
    · rw [mul_pow, Complex.I_sq]
      ring
    · field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
  rw [hJac]
  change h4P1RootTrans σ υ p ^ 2 =
    (if σ.1 = υ.1 then 1 else -(p.1 ^ 2)⁻¹) * (if σ.2 = υ.2 then 1 else -(p.2 ^ 2)⁻¹)
  rw [h4P1RootTrans, mul_pow, hSq _ _ _ h₀, hSq _ _ _ h₁]

private lemma h4c2c_exact_cal_rootTrans_cocycle (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0)
    (h1' : σ.1 ≠ γ.1 → q.1 ≠ 0) (h2' : σ.2 ≠ γ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q * h4P1RootTrans τ γ (p1p1Coord σ τ q) = h4P1RootTrans σ γ q := by
  have h1d : ∀ (a b c : Bool) (z : ℂ), (a ≠ b → z ≠ 0) → (a ≠ c → z ≠ 0) →
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) *
      (if b = c then (1 : ℂ) else (h4P1Phase b / h4P1Phase c) * (if a = b then z else z⁻¹)⁻¹) =
      (if a = c then (1 : ℂ) else (h4P1Phase a / h4P1Phase c) * z⁻¹) := by
    intro a b c z hab hac
    cases a <;> cases b <;> cases c <;> simp [h4P1Phase, inv_inv]
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  unfold h4P1RootTrans p1p1Coord p1FactorCoord
  have e1 := h1d σ.1 τ.1 γ.1 q.1 h1 h1'
  have e2 := h1d σ.2 τ.2 γ.2 q.2 h2 h2'
  calc _ = ((if σ.1 = τ.1 then (1 : ℂ) else (h4P1Phase σ.1 / h4P1Phase τ.1) * q.1⁻¹) *
            (if τ.1 = γ.1 then (1 : ℂ) else (h4P1Phase τ.1 / h4P1Phase γ.1) * (if σ.1 = τ.1 then q.1 else q.1⁻¹)⁻¹)) *
           ((if σ.2 = τ.2 then (1 : ℂ) else (h4P1Phase σ.2 / h4P1Phase τ.2) * q.2⁻¹) *
            (if τ.2 = γ.2 then (1 : ℂ) else (h4P1Phase τ.2 / h4P1Phase γ.2) * (if σ.2 = τ.2 then q.2 else q.2⁻¹)⁻¹)) := by ring
    _ = _ := by rw [e1, e2]


private def SameSkyAngle {ι : Type} (O : IndependentOperatorTuple ι)
    (i j : ι) (p q : ModPoint) : Prop :=
  P1P1Same (O.modPatch i).1 (O.modPatch i).2 p.1 (O.modPatch j).1 (O.modPatch j).2 q.1

private theorem sameSkyAngle_trans {ι : Type} {O : IndependentOperatorTuple ι}
    {i j k : ι} {p q r : ModPoint} (a : SameSkyAngle O i j p q) (b : SameSkyAngle O j k q r) :
    SameSkyAngle O i k p r := h4c1_p1p1Same_trans a b

private theorem sameSkyAngle_symm {ι : Type} {O : IndependentOperatorTuple ι}
    {i j : ι} {p q : ModPoint} (h : SameSkyAngle O i j p q) : SameSkyAngle O j i q p :=
  h4c1_p1p1Same_symm h

private theorem sameSkyAngle_change {ι : Type} {O : IndependentOperatorTuple ι}
    {i j : ι} {p q : ModPoint} (h : SameSkyAngle O i j p q) :
    (angleChange O i j p).1 = q.1 :=
  (h4c1_p1p1Same_eq_coord (σ := O.modPatch i) (τ := O.modPatch j) h).2.2.symm

private theorem sameSkyAngle_of_ov {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i j : ι} {p q : ModPoint} (hp : p ∈ opModDomOv O x i j)
    (hEq : (angleChange O i j p).1 = q.1) : SameSkyAngle O i j p q := by
  unfold SameSkyAngle
  rw [← hEq]
  exact h4c1_p1p1Same_coord _ _ p.1 hp.2.1 hp.2.2.1

private theorem sameSkyAngle_actual {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {x : MPt} (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p q : ModPoint}
    (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (h : SameSkyAngle O i j p q) :
    p ∈ opModDomOv O x i j := by
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  obtain ⟨hSky,hCov,hStd⟩ := hAt x (mem_of_mem_nhds hW)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal,_,_⟩ := hO
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hp' := (hStd.2.1 i p.1 p.2).mp hp
  have hq' := (hStd.2.1 j q.1 q.2).mp hq
  obtain ⟨h₀,h₁,hχ⟩ := h4c1_p1p1Same_eq_coord (σ := O.modPatch i) (τ := O.modPatch j) h
  have hSame := hSky.1 (O.modPatch i).1 (O.modPatch i).2 p.1
    (O.modPatch j).1 (O.modPatch j).2 q.1 h
  have hj := (hAtlas.2.2.2.2.2.2.1 _ _ j _ hSame.1
    (by simpa only [AtlasInChart,hSame.2] using hq'.2)).1
  refine ⟨hp,h₀,h₁,hp'.2,hj,
    (hCov (O.modPatch i).1 (O.modPatch i).2 p.1 p.2 hp'.1).2.1 i j hp'.2 hj,?_⟩
  rw [← hχ]
  exact (hStd.2.1 j q.1 p.2).mpr ⟨hp'.1,hq'.2⟩

private theorem sameSkyAngle_three {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {x : MPt} (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j k : ι} {p q r : ModPoint}
    (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (hr : r ∈ O.modDom x k)
    (h₁ : SameSkyAngle O i j p q) (h₂ : SameSkyAngle O j k q r) :
    p ∈ opModDom3 O x i j k := by
  let hpr := sameSkyAngle_actual hO hLocal hp hr (sameSkyAngle_trans h₁ h₂)
  let hpq := sameSkyAngle_actual hO hLocal hp hq h₁
  let hqr := sameSkyAngle_actual hO hLocal hq hr h₂
  have hχ := sameSkyAngle_change h₁
  have hCon := (retained_incidence_overlap hO hLocal).2.1
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  have hSky := hAt x (mem_of_mem_nhds hW)
  have ht := ((hSky.2.2.1 i).2 p hp).1
  have htq := (hCon j k q hqr).1
  have harr := (hCon j k q hqr).2 (p.2 / q.2) (div_ne_zero ht htq)
  rw [div_mul_cancel₀ p.2 htq] at harr
  refine ⟨⟨hpq,hpr⟩,hpr.2.1,hpr.2.2.1,?_,?_,hpr.2.2.2.2.1,
    (hSky.2.1 _ _ p.1 p.2 ht).2.2.1 i j k hpq.2.2.2.1 hpq.2.2.2.2.1 hpr.2.2.2.2.1,?_⟩
  · intro hn
    change (angleChange O i j p).1.1 ≠ 0
    rw [hχ]
    exact hqr.2.1 hn
  · intro hn
    change (angleChange O i j p).1.2 ≠ 0
    rw [hχ]
    exact hqr.2.2.1 hn
  · change angleChange O i j p ∈ _
    change ((angleChange O i j p).1,p.2) ∈ opModDomOv O x j k
    rw [hχ]
    exact harr
private theorem frame_transition_at {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {x : MPt} (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p q : ModPoint} (hp : p ∈ opModDomOv O x i j)
    (hq : q ∈ O.modDom x j) (h : SameSkyAngle O i j p q) :
    let Yi := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) i
    let Yj := atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2 q.1) j
    let r := O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 p.1
    Yi ∈ O.OY i j ∧ O.phiY i j Yi = Yj ∧ r ≠ 0 ∧
      r = O.cY i j Yi * O.skyFrame x i p.1 / O.skyFrame x j q.1 := by
  intro Yi Yj r
  have hStd := retained_local_module hLocal
  have hn := (hStd.1 i).2 p hp.1
  have hχ := sameSkyAngle_change h
  have hOsub := hO.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal,_,_⟩ := hO
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCont : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  have hS : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x := (hAt x (mem_of_mem_nhds hW)).1
  have hEq : f1PhaseToContact (h1SymbolSkyLift O x i p) = Yi := by
    funext k
    fin_cases k <;> simp [h1SymbolSkyLift,f1PhaseToContact,f1ContactToPhase,hn.1,Yi]
  have hy : Yi ∈ O.OY i j := by
    have hh := (hOsub i j).1 hp.2.2.2.2.2.1
    change f1PhaseToContact (h1SymbolSkyLift O x i p) ∈ O.OY i j at hh
    rwa [hEq] at hh
  have hs := hS.1 _ _ p.1 _ _ q.1 h
  have hj := (hStd.2.1 j q.1 q.2).mp hq
  have hl := hAtlas.2.2.2.2.2.2.1 _ _ j _ hs.1 (by simpa [AtlasInChart,hs.2] using hj.2)
  have hSameY : atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) j = Yj :=
    (by simpa [atlasCoord,hs.2,Yj] using hl.2.symm)
  have hyj : O.phiY i j Yi = Yj :=
    (hAtlas.2.2.2.2.2.2.1 _ i j _ hp.2.2.2.1 hy).2.trans hSameY
  have hmul := (hCont.1.2.2 i j i Yi hy (hAtlas.2.2.2.2.1 i j hy)).trans
    (hCont.1.2.1 i Yi ((hAtlas.2.1 i j).2 hy))
  have hc := right_ne_zero_of_mul_eq_one hmul
  rcases hStd with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFrame,hTrans⟩
  have hn_i := (hFrame i p hp.1).2
  have hn_j := (hFrame j q hq).2
  have he := hTrans i j p hp
  change O.cY i j Yi * O.skyFrame x i p.1 =
    r * O.skyFrame x j (angleChange O i j p).1 at he
  rw [hχ] at he
  have hr := (eq_div_iff hn_j).2 he.symm
  exact ⟨hy,hyj,by rw [hr]; exact div_ne_zero (mul_ne_zero hc hn_i) hn_j,hr⟩

private theorem retained_root_mixed_cocycle {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {x : MPt} (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLocal : h4HasLocalSkyModuleDataV1 O x)
    {i j k : ι} {p q r : ModPoint}
    (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (hr : r ∈ O.modDom x k)
    (hij : SameSkyAngle O i j p q) (hjk : SameSkyAngle O j k q r) :
    (O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 p.1 *
      O.rootTrans j k x (O.modPatch j).1 (O.modPatch j).2 q.1 =
        O.rootTrans i k x (O.modPatch i).1 (O.modPatch i).2 p.1) ∧
    (h1RootRelJacV1 (O.modPatch i) (O.modPatch j) p.1 *
      h1RootRelJacV1 (O.modPatch j) (O.modPatch k) q.1 =
        h1RootRelJacV1 (O.modPatch i) (O.modPatch k) p.1) := by
  let hik := sameSkyAngle_trans hij hjk
  let hpq := sameSkyAngle_actual hO hLocal hp hq hij
  let hqr := sameSkyAngle_actual hO hLocal hq hr hjk
  let hpr := sameSkyAngle_actual hO hLocal hp hr hik
  obtain ⟨hab,hab',_,eab⟩ := frame_transition_at hO hLocal hpq hq hij
  obtain ⟨hbc,_,_,ebc⟩ := frame_transition_at hO hLocal hqr hr hjk
  obtain ⟨_,_,_,eac⟩ := frame_transition_at hO hLocal hpr hr hik
  have hStd := retained_local_module hLocal
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := hStd
  have hqne := (hF j q hq).2
  have hrne := (hF k r hr).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal,_,_⟩ := hO
  have hCont : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hc := hCont.1.2.2 i j k _ hab (by rw [hab']; exact hbc)
  rw [hab'] at hc
  constructor
  · rw [eab,ebc,eac,← hc]
    field_simp [hqne,hrne]
  · rw [← retained_J_sq _ _ _ hpq.2.1 hpq.2.2.1,← retained_J_sq _ _ _ hqr.2.1 hqr.2.2.1,
      ← retained_J_sq _ _ _ hpr.2.1 hpr.2.2.1, ← mul_pow]
    rw [← sameSkyAngle_change hij]
    exact congrArg (fun z : ℂ => z ^ 2)
      (h4c2c_exact_cal_rootTrans_cocycle _ _ _ _ hpq.2.1 hpq.2.2.1 hpr.2.1 hpr.2.2.1)
private theorem lifts_inter_angle {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {U : Set F1PhasePt} {W : Set ModPoint} {V : Set H3ModQ}
    (L : OpModDomLiftsInto O x i U W) (hV : IsOpen V) :
    OpModDomLiftsInto O x i U (W ∩ h1SymbolCone V) := by
  refine ⟨L.1,L.2.1,L.2.2.1,L.2.2.2.1.inter (h1_symbol_cone_open hV),?_,
    fun _ h => L.2.2.2.2.2.1 h.1,fun p h => L.2.2.2.2.2.2 p h.1⟩
  intro p hp
  exact ⟨(L.2.2.2.2.1 p hp.1).1,fun c hc =>
    ⟨(L.2.2.2.2.1 p hp.1).2 c hc,(h1_symbol_cone_conic V p hp.2).2 c hc⟩⟩

private theorem slice_old_angular_all {ι α : Type} [Fintype α] {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {x₀ : MPt → MPt} {rs : MPt → ι → H3ModQ → Prop}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O (x₀ 0))
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x₀ rs)
    (a b : α) (ha : (0 : MPt) ∈ C.X a) (hb : (0 : MPt) ∈ C.X b)
    {p q : ModPoint} (rp : p ∈ h1SymbolCone (C.V a)) (rq : q ∈ h1SymbolCone (C.V b))
    (hpq : p ∈ opModDomOv O (x₀ 0) (C.index a) (C.index b))
    (hqp : q ∈ opModDomOv O (x₀ 0) (C.index b) (C.index a))
    (hχ : (angleChange O (C.index a) (C.index b) p).1 = q.1)
    (v : H1RootGermV1 O (x₀ 0) (C.index b) q) :
    h1GermAngularReadV1 (C.line a) 0 ha p rp (transport_germ hO hLocal hpq hqp hχ v) =
      O.rootTrans (C.index a) (C.index b) (x₀ 0)
        (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 p.1 *
        h1GermAngularReadV1 (C.line b) 0 hb q rq v := by
  refine Quot.inductionOn v (fun v₀ => ?_)
  let x := x₀ 0
  let i := C.index a
  let j := C.index b
  let L₀ := lifts_inter_angle v₀.lift (C.open_angle b)
  let W₀ := v₀.W ∩ h1SymbolCone (C.V b)
  let v₁ := restrict_section L₀.2.2.2.1 L₀.2.2.2.2.1
    (Set.inter_subset_left : W₀ ⊆ v₀.W) v₀.rep
  let pp := overlap_restrict_pair hO hLocal i j L₀
  let Wb := overlapSource O x i j W₀
  let Wa := overlapTarget O x i j W₀ ∩ h1SymbolCone (C.V a)
  let Ua := overlapPhase O i j v₀.U
  let La := lifts_inter_angle pp.2.2 (C.open_angle a)
  let hStd := retained_local_module hLocal
  have hv_b : q ∈ Wb := ⟨⟨v₀.at_point,rq⟩,hqp⟩
  have hv_a : p ∈ Wa := ⟨overlap_target_point hStd hpq hqp hχ pp.1.2.1 ⟨v₀.at_point,rq⟩,rp⟩
  have hPair : OpModOvPair O x i j Wb Wa :=
    ⟨pp.1.1,pp.1.2.1,pp.1.2.2.1,La.2.2.2.1,La.2.2.2.2.1,
      fun _ z => z.1.1,fun _ z => z.1.2⟩
  let v' := restrict_section pp.1.1 pp.1.2.1 (Set.inter_subset_left : Wb ⊆ W₀) v₁
  have hv := (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Wb Wa hPair).2.2.2 0 _ v'.property
  let a' : H1RootGermRepV1 O x i p := ⟨Ua,Wa,La,hv_a,⟨O.tauMod x i j v'.val,hv⟩⟩
  let b' : H1RootGermRepV1 O x j q := ⟨v₀.U,Wb,pp.2.1,hv_b,v'⟩
  have h₁ : (Quot.mk _ b' : H1RootGermV1 O x j q) = Quot.mk _ v₀ :=
    same_section_same_germ b' v₀ rfl
  have h₂ := transport_germ_reads hO hLocal hpq hqp hχ v₀ a' rfl
  rw [h₂,← h₁]
  exact C.angular a b 0 ha hb Ua v₀.U Wa Wb hPair La pp.2.1
    Set.inter_subset_right (fun _ ht => ht.1.2) p q hχ hv_a hv_b rp rq v' hv

private def same_root_mul (c : ℂ) (hc : c ≠ 0) : ℂ ≃ₗ[ℂ] ℂ :=
  { toFun := fun z => c * z
    invFun := fun z => c⁻¹ * z
    left_inv := fun z => by
      change c⁻¹ * (c * z) = z
      rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    right_inv := fun z => by
      change c * (c⁻¹ * z) = z
      rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
    map_add' := fun u v => mul_add c u v
    map_smul' := fun u v => by change c * (u*v) = u*(c*v); ring }

private theorem line_at_one (e : ℂ ≃ₗ[ℂ] ℂ) (z : ℂ) :
    e z = e 1 * z := by
  calc
    e z = e (z • (1 : ℂ)) := by simp
    _ = z * e 1 := by rw [map_smul]; rfl
    _ = e 1 * z := mul_comm _ _

private theorem root_angle_eta (q : H3ModQ) (t : ℂ) :
    h1ProjectiveAngleV1 ((q 0,q 1),t) = q := by
  funext k
  fin_cases k <;> rfl

private theorem jacobian_analytic_at {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {V : Set H3ModQ} (hV : IsOpen V) (hSub : h1SymbolCone V ⊆ opModDomOv O x i j)
    (q : H3ModQ) (hq : q ∈ V) :
    AnalyticAt ℂ (fun z : H3ModQ => h1RootRelJacV1 (O.modPatch i) (O.modPatch j) (z 0,z 1)) q ∧
      h1RootRelJacV1 (O.modPatch i) (O.modPatch j) (q 0,q 1) ≠ 0 := by
  let J := fun z : H3ModQ => h4P1RootTrans (O.modPatch i) (O.modPatch j) (z 0,z 1)
  have h0 := (hSub (show ((q 0,q 1),1) ∈ h1SymbolCone V from ⟨by rw [show (![q 0,q 1] : H3ModQ) = q from root_angle_eta q 1]; exact hq,one_ne_zero⟩))
  have hA (u v : Bool) (n : Fin 2) (h : u ≠ v → q n ≠ 0) :
      AnalyticAt ℂ (fun z : H3ModQ =>
        if u = v then (1 : ℂ) else (h4P1Phase u / h4P1Phase v) * (z n)⁻¹) q ∧
        (if u = v then (1 : ℂ) else (h4P1Phase u / h4P1Phase v) * (q n)⁻¹) ≠ 0 := by
    by_cases he : u = v
    · simp only [he,ite_true]
      exact ⟨analyticAt_const,one_ne_zero⟩
    · simp only [he,ite_false]
      have hP (u : Bool) : h4P1Phase u ≠ 0 := by cases u <;> simp [h4P1Phase,Complex.I_ne_zero]
      have hn : AnalyticAt ℂ (fun z : H3ModQ => z n) q :=
        (ContinuousLinearMap.proj (R := ℂ) n).analyticAt q
      exact ⟨analyticAt_const.mul (hn.inv (h he)),mul_ne_zero (div_ne_zero (hP _) (hP _)) (inv_ne_zero (h he))⟩
  obtain ⟨hA₀,hN₀⟩ := hA (O.modPatch i).1 (O.modPatch j).1 0 h0.2.1
  obtain ⟨hA₁,hN₁⟩ := hA (O.modPatch i).2 (O.modPatch j).2 1 h0.2.2.1
  have hJ : AnalyticAt ℂ J q := hA₀.mul hA₁
  have hNe : J q ≠ 0 := mul_ne_zero hN₀ hN₁
  have hSq : ∀ z ∈ V, J z ^ 2 = h1RootRelJacV1 (O.modPatch i) (O.modPatch j) (z 0,z 1) := by
    intro z hz
    have hp := hSub (show ((z 0,z 1),1) ∈ h1SymbolCone V from ⟨by rw [show (![z 0,z 1] : H3ModQ) = z from root_angle_eta z 1]; exact hz,one_ne_zero⟩)
    exact retained_J_sq _ _ _ hp.2.1 hp.2.2.1
  have he : (fun z => J z ^ 2) =ᶠ[𝓝 q]
      (fun z : H3ModQ => h1RootRelJacV1 (O.modPatch i) (O.modPatch j) (z 0,z 1)) :=
    Filter.Eventually.mono (hV.mem_nhds hq) (fun z hz => hSq z hz)
  exact ⟨(hJ.pow 2).congr he,(hSq q hq) ▸ pow_ne_zero 2 hNe⟩
private def germAt {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p q : ModPoint}
    (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (h : SameSkyAngle O i j p q) :
    H1RootGermV1 O x j q → H1RootGermV1 O x i p :=
  transport_germ hO hLoc (sameSkyAngle_actual hO hLoc hp hq h)
    (sameSkyAngle_actual hO hLoc hq hp (sameSkyAngle_symm h)) (sameSkyAngle_change h)

private theorem germAt_comp {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    {i j k : ι} {p q r : ModPoint}
    (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (hr : r ∈ O.modDom x k)
    (h₁ : SameSkyAngle O i j p q) (h₂ : SameSkyAngle O j k q r)
    (v : H1RootGermV1 O x k r) :
    germAt hO hLoc hp hq h₁ (germAt hO hLoc hq hr h₂ v) =
      germAt hO hLoc hp hr (sameSkyAngle_trans h₁ h₂) v :=
  transport_germ_comp hO hLoc _ _ _ _ _ _ (sameSkyAngle_three hO hLoc hp hq hr h₁ h₂)
    (sameSkyAngle_change h₁) (sameSkyAngle_change h₂) (sameSkyAngle_change (sameSkyAngle_trans h₁ h₂)) v

private theorem germAt_reads {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p q : ModPoint}
    (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (h : SameSkyAngle O i j p q)
    (v : H1RootGermRepV1 O x j q) (w : H1RootGermRepV1 O x i p)
    (he : w.rep.val = O.tauMod x i j v.rep.val) :
    germAt hO hLoc hp hq h (Quot.mk _ v) = Quot.mk _ w :=
  transport_germ_reads hO hLoc _ _ (sameSkyAngle_change h) v w he

theorem S_h_4c2c_moving_retained_incidence_root_atlas_v1_v1 :
    T_h_4c2c_moving_retained_incidence_root_atlas_v1 := by
  classical
  intro ι α ν fα fν Lam O x ref x₀ retain C hx hO hLocal hOld
  subst x
  intro χ r r₂ b J Ov hr hRB hb hCover retain'
  let x := x₀ 0
  let A := ν × α
  let i (u : A) := ref u.1
  let a (u : A) := u.2
  let j (u : A) := C.index (a u)
  let V (u : A) := {q ∈ Ov (i u) (j u) | χ (i u) (j u) q ∈ C.V (a u)}
  let X (u : A) : Set MPt := {s | 0 ∈ C.X (a u) ∧ (V u).Nonempty}
  let standard (u : A) (_ : MPt) (v : OpModSec) :=
    pull_module_angle O (i u) (j u) (C.standard (a u) 0 (O.tauMod x (j u) (i u) v))
  let H := retained_incidence_overlap hO hLocal
  let hStd := retained_local_module hLocal
  have etaQ (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
    funext k
    fin_cases k <;> rfl
  have etaCoord (p : ModPoint) :
      (h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1) = p.1 := by
    rcases p with ⟨⟨u,v⟩,t⟩
    rfl
  have unScale (k l : ι) (p : ModPoint) (ht : p.2 ≠ 0) :
      p ∈ opModDomOv O x k l ↔ (p.1,(1 : ℂ)) ∈ opModDomOv O x k l := by
    constructor
    · intro hp
      have hh := (H.2.1 k l p hp).2 p.2⁻¹ (inv_ne_zero ht)
      simpa only [inv_mul_cancel₀ ht] using hh
    · intro hp
      have hh := (H.2.1 k l (p.1,1) hp).2 p.2 ht
      simpa only [mul_one] using hh
  have vo (u : A) : IsOpen (V u) := by
    let g : H3ModQ → ModPoint := fun q => ((q 0,q 1),1)
    have hg : Continuous g := (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    have hoo : IsOpen (Ov (i u) (j u)) := (H.1 (i u) (j u)).preimage hg
    have hc : ContinuousOn (χ (i u) (j u)) (Ov (i u) (j u)) := by
      intro q hq
      exact (angular_analytic_at (O := O) (i := i u) (j := j u) hq.2.1 hq.2.2.1).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hoo (C.open_angle (a u))
  have xo (u : A) : IsOpen (X u) := by
    by_cases h : (0 : MPt) ∈ C.X (a u) ∧ (V u).Nonempty
    · convert (isOpen_univ : IsOpen (Set.univ : Set MPt))
      ext s; simp [X,h]
    · convert (isOpen_empty : IsOpen (∅ : Set MPt))
      ext s; simp [X,h]
  have vsub (u : A) {p : ModPoint} (hp : p ∈ h1SymbolCone (V u)) :
      p ∈ opModDomOv O x (i u) (j u) := by
    apply (unScale (i u) (j u) p hp.2).mpr
    have hv := hp.1.1
    change ((h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1),(1 : ℂ)) ∈
      opModDomOv O x (i u) (j u) at hv
    rwa [etaCoord] at hv
  have hAngle (u : A) {p : ModPoint} :
      χ (i u) (j u) (h1ProjectiveAngleV1 p) =
        h1ProjectiveAngleV1 (angleChange O (i u) (j u) p) := by
    change h1ProjectiveAngleV1 (p1p1Coord (O.modPatch (i u)) (O.modPatch (j u))
      (h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1),1) = _
    rw [etaCoord]
    rfl
  have fact (u : A) {p : ModPoint} (hp : p ∈ h1SymbolCone (V u)) :
      angleChange O (i u) (j u) p ∈ h1SymbolCone (C.V (a u)) := by
    refine ⟨?_,hp.2⟩
    change h1ProjectiveAngleV1 (angleChange O (i u) (j u) p) ∈ C.V (a u)
    rw [← hAngle u]
    exact hp.1.2
  have lift (u : A) : OpModDomLiftsInto O x (i u) (O.UOp (i u)) (h1SymbolCone (V u)) := by
    refine ⟨(hO.1.1 (i u)).1,(hO.1.1 (i u)).2,Subset.rfl,h1_symbol_cone_open (vo u),
      h1_symbol_cone_conic _,fun _ hp => (vsub u hp).1,fun p hp =>
        ⟨(vsub u hp).2.2.2.1,hStd.2.2.1 (i u) p (vsub u hp).1⟩⟩
  have anchors (u : A) {p : ModPoint} (hp : p ∈ h1SymbolCone (V u)) :
      let q := angleChange O (i u) (j u) p
      p ∈ opModDomOv O x (i u) (j u) ∧ q ∈ opModDomOv O x (j u) (i u) ∧
      SameSkyAngle O (i u) (j u) p q :=
    ⟨vsub u hp,H.2.2.1 _ _ p (vsub u hp),sameSkyAngle_of_ov (vsub u hp) rfl⟩
  let coeff (u : A) (q : H3ModQ) :=
    r (i u) (j u) q * (C.line (a u)).frame.line (0,χ (i u) (j u) q) 1
  let sq (u : A) (q : H3ModQ) :=
    J (i u) (j u) q * (C.line (a u)).frame.relativeSquare (0,χ (i u) (j u) q) /
      r₂ (i u) (j u) q
  have rn (u : A) (q : H3ModQ) (hq : q ∈ V u) : r (i u) (j u) q ≠ 0 := by
    have hp : ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x (i u) (j u) := hq.1
    let w := angleChange O (i u) (j u) ((q 0,q 1),1)
    exact (frame_transition_at hO hLocal hp (H.2.2.1 _ _ _ hp).1
      (q := w) (sameSkyAngle_of_ov hp rfl)).2.2.1
  have cn (u : A) (q : H3ModQ) (hq : q ∈ V u) : coeff u q ≠ 0 :=
    mul_ne_zero (rn u q hq) (fun he => one_ne_zero (((C.line (a u)).frame.line
      (0,χ (i u) (j u) q)).injective (he.trans (map_zero _).symm)))
  have hParamComp (u : A) (q : H3ModQ) (hq : q ∈ V u) :
      AnalyticAt ℂ (fun w : H3ModQ => ((0 : MPt),χ (i u) (j u) w)) q := by
    exact analyticAt_const.prod
      (angular_analytic_at (O := O) (i := i u) (j := j u) hq.1.2.1 hq.1.2.2.1)
  let frame (u : A) : H1RelativeProjectiveFrameV1 (X u) (V u) :=
    { line := fun p =>
        if h : coeff u p.2 ≠ 0 then same_root_mul (coeff u p.2) h else LinearEquiv.refl ℂ ℂ
      line_analytic := by
        intro p hp
        have hNear : ∀ᶠ p' : MPt × H3ModQ in 𝓝 p, p'.2 ∈ V u :=
          continuous_snd.continuousAt.tendsto.eventually ((vo u).mem_nhds hp.2)
        have hc : AnalyticAt ℂ (coeff u) p.2 :=
          (hr (i u) (j u) p.2 hp.2.1).mul
            (((C.line (a u)).frame.line_analytic _ ⟨hp.1.1,hp.2.2⟩).comp (hParamComp u p.2 hp.2))
        refine (hc.comp analyticAt_snd).congr (hNear.mono fun p' hp' => ?_)
        simp [cn u p'.2 hp',same_root_mul]
      relativeSquare := fun p => sq u p.2
      relativeSquare_analytic := by
        intro p hp
        have hj := jacobian_analytic_at (vo u) (fun _ z => vsub u z) p.2 hp.2
        have hc := ((C.line (a u)).frame.relativeSquare_analytic _ ⟨hp.1.1,hp.2.2⟩).comp
          (hParamComp u p.2 hp.2)
        have hrq := hr (i u) (j u) p.2 hp.2.1
        have hAn : AnalyticAt ℂ
            (fun q => J (i u) (j u) q * (C.line (a u)).frame.relativeSquare (0,χ (i u) (j u) q) /
              (r (i u) (j u) q ^ 2)) p.2 :=
          (hj.1.mul hc).div (hrq.pow 2) (pow_ne_zero 2 (rn u p.2 hp.2))
        have hsq : AnalyticAt ℂ (sq u) p.2 := hAn.congr (Filter.Eventually.mono ((vo u).mem_nhds hp.2) (fun q hq => by
          change J (i u) (j u) q * (C.line (a u)).frame.relativeSquare (0,χ (i u) (j u) q) /
              (r (i u) (j u) q ^ 2) =
            J (i u) (j u) q * (C.line (a u)).frame.relativeSquare (0,χ (i u) (j u) q) / r₂ (i u) (j u) q
          rw [(hRB (i u) (j u) q hq.1).1]))
        exact hsq.comp (f := Prod.snd) analyticAt_snd
      relativeSquare_ne := fun p hp =>
        div_ne_zero (mul_ne_zero (jacobian_analytic_at (vo u) (fun _ z => vsub u z) p.2 hp.2).2
          ((C.line (a u)).frame.relativeSquare_ne _ ⟨hp.1.1,hp.2.2⟩))
          ((hRB (i u) (j u) p.2 hp.2.1).1 ▸ pow_ne_zero 2 (rn u p.2 hp.2))
      baseFrame := fun _ => (C.line (a u)).frame.baseFrame 0 / b (i u) (j u)
      baseFrame_analytic := analyticOnNhd_const
      baseFrame_ne := fun s hs =>
        div_ne_zero ((C.line (a u)).frame.baseFrame_ne 0 hs.1)
          ((hRB (i u) (j u) (Classical.choose hs.2) (Classical.choose_spec hs.2).1).2.1) }
  let model (u : A) (s : MPt) (hs : s ∈ X u) (p : ModPoint) (hp : p ∈ h1SymbolCone (V u)) :=
    let h := anchors u hp
    (transport_germ_equiv hO hLocal h.2.1 h.1 (sameSkyAngle_change (sameSkyAngle_symm h.2.2))).trans
      ((C.line (a u)).model 0 hs.1 (angleChange O (i u) (j u) p) (fact u hp))
  let line (u : A) : H1SlitProjectiveGermLineV1 (fun _ => O) (fun _ => x)
      (i u) (X u) (V u) (standard u) :=
    { frame := frame u
      model := model u
      model_reads := by
        intro s hs p hp w hW
        let p' := angleChange O (i u) (j u) p
        let h := anchors u hp
        let w' := transport_germ_rep hO hLocal h.2.1 h.1
          (sameSkyAngle_change (sameSkyAngle_symm h.2.2)) w
        have hSub : w'.W ⊆ h1SymbolCone (C.V (a u)) := by
          intro z hz
          have hz' : angleChange O (j u) (i u) z ∈ h1SymbolCone (V u) := hW hz.2.1
          have he := fact u hz'
          rw [angleChange_inv] at he
          exact he
        change (C.line (a u)).model 0 hs.1 p' (fact u hp) (Quot.mk _ w') = _
        exact (C.line (a u)).model_reads 0 hs.1 p' (fact u hp) w' hSub }
  have frameOne (u : A) (s : MPt) (q : H3ModQ) (hq : q ∈ V u) :
      (line u).frame.line (s,q) 1 = coeff u q := by
    change (if h : coeff u q ≠ 0 then same_root_mul (coeff u q) h else LinearEquiv.refl ℂ ℂ) 1 = _
    simp [cn u q hq,same_root_mul]
  have readAnchor (u : A) (s : MPt) (hs : s ∈ X u) (p : ModPoint)
      (hp : p ∈ h1SymbolCone (V u)) (v : H1RootGermV1 O x (i u) p) :
      h1GermAngularReadV1 (line u) s hs p hp v =
      r (i u) (j u) (h1ProjectiveAngleV1 p) *
        h1GermAngularReadV1 (C.line (a u)) 0 hs.1 (angleChange O (i u) (j u) p) (fact u hp)
          (transport_germ hO hLocal (anchors u hp).2.1 (anchors u hp).1
            (sameSkyAngle_change (sameSkyAngle_symm (anchors u hp).2.2)) v) := by
    unfold h1GermAngularReadV1
    rw [line_at_one ((line u).frame.line (s,h1ProjectiveAngleV1 p))]
    have hOne : (line u).frame.line (s,h1ProjectiveAngleV1 p) 1 = coeff u (h1ProjectiveAngleV1 p) :=
      frameOne u s (h1ProjectiveAngleV1 p) hp.1
    rw [hOne]
    rw [line_at_one ((C.line (a u)).frame.line (0,h1ProjectiveAngleV1 (angleChange O (i u) (j u) p)))]
    rw [← hAngle u]
    exact mul_assoc _ _ _
  have readAt (u : A) (s : MPt) (hs : s ∈ X u) (p : ModPoint)
      (hp : p ∈ h1SymbolCone (V u)) (v : H1RootGermV1 O x (i u) p) :
      h1GermAngularReadV1 (line u) s hs p hp v =
      r (i u) (j u) (h1ProjectiveAngleV1 p) *
        h1GermAngularReadV1 (C.line (a u)) 0 hs.1 (angleChange O (i u) (j u) p) (fact u hp)
          (germAt hO hLocal (anchors u hp).2.1.1 (anchors u hp).1.1
            (sameSkyAngle_symm (anchors u hp).2.2) v) :=
    readAnchor u s hs p hp v
  have oldRead (u v : A) (su : (0 : MPt) ∈ C.X (a u)) (sv : (0 : MPt) ∈ C.X (a v))
      {p q : ModPoint} (hp : p ∈ h1SymbolCone (C.V (a u))) (hq : q ∈ h1SymbolCone (C.V (a v)))
      (mp : p ∈ O.modDom x (j u)) (mq : q ∈ O.modDom x (j v))
      (h : SameSkyAngle O (j u) (j v) p q) (z : H1RootGermV1 O x (j v) q) :
      h1GermAngularReadV1 (C.line (a u)) 0 su p hp (germAt hO hLocal mp mq h z) =
        r (j u) (j v) (h1ProjectiveAngleV1 p) *
          h1GermAngularReadV1 (C.line (a v)) 0 sv q hq z := by
    rw [show r (j u) (j v) (h1ProjectiveAngleV1 p) =
      O.rootTrans (j u) (j v) x (O.modPatch (j u)).1 (O.modPatch (j u)).2 p.1 by
      change O.rootTrans (j u) (j v) x (O.modPatch (j u)).1 (O.modPatch (j u)).2 _ = _
      rw [etaCoord]]
    exact slice_old_angular_all hO hLocal C (a u) (a v) su sv hp hq _ _ (sameSkyAngle_change h) z
  have scalarMixed (i j k : ι) {p q z : ModPoint}
      (hp : p ∈ O.modDom x i) (hq : q ∈ O.modDom x j) (hz : z ∈ O.modDom x k)
      (h₁ : SameSkyAngle O i j p q) (h₂ : SameSkyAngle O j k q z) :
      r i j (h1ProjectiveAngleV1 p) * r j k (h1ProjectiveAngleV1 q) = r i k (h1ProjectiveAngleV1 p) ∧
      J i j (h1ProjectiveAngleV1 p) * J j k (h1ProjectiveAngleV1 q) = J i k (h1ProjectiveAngleV1 p) := by
    simpa only [r,J,etaCoord] using retained_root_mixed_cocycle hO hLocal hp hq hz h₁ h₂
  have newRead (u v : A) (s : MPt) (hu : s ∈ X u) (hv : s ∈ X v)
      {p q : ModPoint} (hp : p ∈ h1SymbolCone (V u)) (hq : q ∈ h1SymbolCone (V v))
      (h : SameSkyAngle O (i u) (i v) p q) (z : H1RootGermV1 O x (i v) q) :
      h1GermAngularReadV1 (line u) s hu p hp
        (germAt hO hLocal (vsub u hp).1 (vsub v hq).1 h z) =
      r (i u) (i v) (h1ProjectiveAngleV1 p) * h1GermAngularReadV1 (line v) s hv q hq z := by
    let p' := angleChange O (i u) (j u) p
    let q' := angleChange O (i v) (j v) q
    let m := (anchors u hp).2.1.1
    let n := (anchors v hq).2.1.1
    let ha := (anchors u hp).2.2
    let hb := (anchors v hq).2.2
    let hm := sameSkyAngle_trans (sameSkyAngle_symm ha) h
    let hc := sameSkyAngle_trans hm hb
    let z' := germAt hO hLocal n (vsub v hq).1 (sameSkyAngle_symm hb) z
    have hComp : germAt hO hLocal m (vsub u hp).1 (sameSkyAngle_symm ha)
        (germAt hO hLocal (vsub u hp).1 (vsub v hq).1 h z) =
        germAt hO hLocal m n hc z' := by
      rw [germAt_comp,germAt_comp]
    have hr₁ := (scalarMixed (i u) (j u) (j v) (vsub u hp).1 m n ha hc).1
    have hr₂ := (scalarMixed (i u) (i v) (j v) (vsub u hp).1 (vsub v hq).1 n h hb).1
    rw [readAt u s hu p hp,readAt v s hv q hq,hComp,
      oldRead u v hu.1 hv.1 (fact u hp) (fact v hq) m n hc]
    rw [← mul_assoc,← mul_assoc,hr₁,hr₂]
  have hCover' : ∀ s k q, retain' s k q → ∃ u : A, i u = k ∧ s ∈ X u ∧ q ∈ V u := by
    intro s k q h
    obtain ⟨⟨n,rfl⟩,hq⟩ := h
    obtain ⟨a,z,hX,hV,hP⟩ := hCover n q hq
    obtain ⟨U,L⟩ := C.lift a 0 hX
    have hz : ((z 0,z 1),(1 : ℂ)) ∈ h1SymbolCone (C.V a) :=
      ⟨by simpa only [h1ProjectiveAngleV1,etaQ] using hV,one_ne_zero⟩
    have hqj := L.2.2.2.2.2.1 hz
    have hP' : SameSkyAngle O (ref n) (C.index a) ((q 0,q 1),1) ((z 0,z 1),1) := hP
    have hp := sameSkyAngle_actual hO hLocal hq hqj hP'
    have hAngleEq := sameSkyAngle_change hP'
    have hv : q ∈ V (n,a) := by
      refine ⟨hp,?_⟩
      change h1ProjectiveAngleV1 (angleChange O (ref n) (C.index a) ((q 0,q 1),1)) ∈ C.V a
      change (![_,_] : H3ModQ) ∈ C.V a
      rw [hAngleEq]
      simpa only [etaQ] using hV
    exact ⟨(n,a),rfl,⟨hX,⟨q,hv⟩⟩,hv⟩
  have baseMixed (k l m : ι) {p q z : ModPoint}
      (hp : p ∈ O.modDom x k) (hq : q ∈ O.modDom x l) (hz : z ∈ O.modDom x m)
      (h₁ : SameSkyAngle O k l p q) (h₂ : SameSkyAngle O l m q z) :
      b k l * b l m = b k m := by
    have h := sameSkyAngle_three hO hLocal hp hq hz h₁ h₂
    have hn := (H.2.2.2.2 k l m).2 p h
    have h := hn.2 p.2⁻¹ (inv_ne_zero hn.1)
    apply hb k l m (h1ProjectiveAngleV1 p)
    simpa only [etaCoord,inv_mul_cancel₀ hn.1] using h
  have shownOv (k l : ι) {p : ModPoint} (h : p ∈ opModDomOv O x k l) :
      h1ProjectiveAngleV1 p ∈ Ov k l := by
    change ((h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1),(1 : ℂ)) ∈ opModDomOv O x k l
    rw [etaCoord]
    exact (unScale k l p (H.2.1 _ _ p h).1).mp h
  have frameSquare (u v : A) : h1HasActualRootSquareTransitionV1 (line u) (line v) := by
    unfold h1HasActualRootSquareTransitionV1
    intro s hs p pOv
    dsimp only
    intro hp hq
    let q := angleChange O (i u) (i v) p
    have hp₁ : p ∈ h1SymbolCone (V u) := ⟨hp,(H.2.1 _ _ p pOv).1⟩
    have hq₁ : q ∈ h1SymbolCone (V v) := ⟨hq,hp₁.2⟩
    let pu := angleChange O (i u) (j u) p
    let qv := angleChange O (i v) (j v) q
    let p' := h1ProjectiveAngleV1 p
    let q' := h1ProjectiveAngleV1 q
    let pa := h1ProjectiveAngleV1 pu
    let qb := h1ProjectiveAngleV1 qv
    let hA := (anchors u hp₁).2.2
    let hB := (anchors v hq₁).2.2
    let huv := sameSkyAngle_of_ov pOv (by rfl : (angleChange O (i u) (i v) p).1 = q.1)
    let hab := sameSkyAngle_trans (sameSkyAngle_trans (sameSkyAngle_symm hA) huv) hB
    let pM := (vsub u hp₁).1
    let qM := (vsub v hq₁).1
    let aM := (anchors u hp₁).2.1.1
    let bM := (anchors v hq₁).2.1.1
    let abOv := sameSkyAngle_actual hO hLocal aM bM hab
    have hOld₀ := C.square (a u) (a v) 0 ⟨hs.1.1,hs.2.1⟩ pu abOv
    have hOldSq := hOld₀ (fact u hp₁).1 (by
      change h1ProjectiveAngleV1 (angleChange O (j u) (j v) pu) ∈ C.V (a v)
      have hE := sameSkyAngle_change hab
      change (![_,_] : H3ModQ) ∈ C.V (a v)
      rw [hE]
      exact (fact v hq₁).1)
    have hEq := sameSkyAngle_change hab
    have hSqOld : r₂ (j u) (j v) pa * (C.line (a u)).frame.relativeSquare (0,pa) =
        J (j u) (j v) pa * (C.line (a v)).frame.relativeSquare (0,qb) := by
      have he := hOldSq.2.1
      change _ = h1RootRelJacV1 (O.modPatch (j u)) (O.modPatch (j v)) pu.1 *
        (C.line (a v)).frame.relativeSquare
          (0,h1ProjectiveAngleV1 (angleChange O (j u) (j v) pu)) at he
      have hh : h1ProjectiveAngleV1 (angleChange O (j u) (j v) pu) = qb :=
        congrArg (fun y : ℂ × ℂ => (![y.1,y.2] : H3ModQ)) hEq
      rw [hh] at he
      change O.rootSquareId (j u) (j v) x (O.modPatch (j u)).1 (O.modPatch (j u)).2 pu.1 *
        (C.line (a u)).frame.relativeSquare (0,pa) = h1RootRelJacV1 (O.modPatch (j u))
          (O.modPatch (j v)) pu.1 * (C.line (a v)).frame.relativeSquare (0,qb) at he
      simpa only [r₂,J,pa,etaCoord] using he
    have hRelA := hRB (i u) (j u) p' hp.1
    have hRelB := hRB (i v) (j v) q' hq.1
    have hRelC := hRB (j u) (j v) pa (shownOv _ _ abOv)
    have hRel := hRB (i u) (i v) p' (shownOv _ _ pOv)
    have rMix₁ := scalarMixed (i u) (j u) (j v) pM aM bM hA hab
    have rMix₂ := scalarMixed (i u) (i v) (j v) pM qM bM huv hB
    have hR : r₂ (i u) (i v) p' * r₂ (i v) (j v) q' =
        r₂ (i u) (j u) p' * r₂ (j u) (j v) pa := by
      rw [← hRel.1,← hRelB.1,← hRelA.1,← hRelC.1,← mul_pow,← mul_pow,
        rMix₁.1,rMix₂.1]
    have hJ := rMix₁.2.trans rMix₂.2.symm
    have hBbase := (baseMixed _ _ _ pM qM bM huv hB).trans (baseMixed _ _ _ pM aM bM hA hab).symm
    have hnA : r₂ (i u) (j u) p' ≠ 0 := hRelA.1 ▸ pow_ne_zero 2 (rn u p' hp)
    have hnB : r₂ (i v) (j v) q' ≠ 0 := hRelB.1 ▸ pow_ne_zero 2 (rn v q' hq)
    change _ ∧ _ ∧ b (i u) (i v) * ((C.line (a u)).frame.baseFrame 0 / b (i u) (j u)) =
      (C.line (a v)).frame.baseFrame 0 / b (i v) (j v) ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [r,r₂,etaCoord,p'] using hRel.1
    · change r₂ (i u) (i v) p' * sq u p' = J (i u) (i v) p' * sq v q'
      change r₂ (i u) (i v) p' *
          (J (i u) (j u) p' * (C.line (a u)).frame.relativeSquare (0,χ (i u) (j u) p') /
            r₂ (i u) (j u) p') =
        J (i u) (i v) p' *
          (J (i v) (j v) q' * (C.line (a v)).frame.relativeSquare (0,χ (i v) (j v) q') /
            r₂ (i v) (j v) q')
      rw [hAngle u,hAngle v]
      field_simp [hnA,hnB]
      calc
        _ = J (i u) (j u) p' * (C.line (a u)).frame.relativeSquare (0,pa) *
              (r₂ (i u) (i v) p' * r₂ (i v) (j v) q') := by ring
        _ = (J (i u) (j u) p' * J (j u) (j v) pa) *
              (C.line (a v)).frame.relativeSquare (0,qb) * r₂ (i u) (j u) p' := by
              rw [hR]
              calc _ = J (i u) (j u) p' * (r₂ (j u) (j v) pa *
                         (C.line (a u)).frame.relativeSquare (0,pa)) *
                         r₂ (i u) (j u) p' := by ring
                   _ = _ := by rw [hSqOld]; ring
        _ = _ := by rw [hJ]; ring
    · field_simp [hRelA.2.1,hRelB.2.1]
      calc
        _ = (b (i u) (i v) * b (i v) (j v)) * (C.line (a u)).frame.baseFrame 0 := by ring
        _ = b (i u) (j u) * (C.line (a v)).frame.baseFrame 0 := by
          rw [hBbase,mul_assoc,hOldSq.2.2.1]
        _ = _ := by ring
    · simpa only [r₂,b,etaCoord,p'] using hRel.2.2
  let N : H1SlitProjectiveCalibrationAtlasV1 (α := A) (fun _ => O) (fun _ => x) retain' :=
    { index := i
      X := X
      V := V
      open_base := xo
      open_angle := vo
      standard := standard
      line := line
      lift := fun u _ _ => ⟨O.UOp (i u),lift u⟩
      cover := hCover'
      flat := fun _ => C.flat 0
      flat_iso := fun _ ⟨u,hu⟩ => C.flat_iso 0 ⟨a u,hu.1⟩
      square := frameSquare
      angular := by
        intro u v s hu hv Ua Ub Wa Wb hPair La Lb _ _ p q hAng hp hq rp rq sec han
        have hSame := sameSkyAngle_of_ov (hPair.2.2.2.2.2.1 hp) hAng
        let av : H1RootGermRepV1 O x (i v) q := ⟨Ub,Wb,Lb,hq,sec⟩
        let au : H1RootGermRepV1 O x (i u) p := ⟨Ua,Wa,La,hp,⟨O.tauMod x (i u) (i v) sec.val,han⟩⟩
        have he := germAt_reads hO hLocal (vsub u rp).1 (vsub v rq).1 hSame av au rfl
        rw [← he,newRead u v s hu hv rp rq hSame]
        change r (i u) (i v) (h1ProjectiveAngleV1 p) * _ = _
        simp only [r,etaCoord]
        rfl }
  refine ⟨N,fun n a => rfl,fun n a => rfl,fun n a s => Iff.rfl,fun s => rfl,?_,fun _ _ _ _ _ _ _ => rfl,?_,?_⟩
  · intro n a s hs q hq
    let u : A := (n,a)
    have hre := hRB (i u) (j u) q hq.1
    have hn : r₂ (i u) (j u) q ≠ 0 := hre.1 ▸ pow_ne_zero 2 (rn u q hq)
    refine ⟨frameOne u s q hq,?_,?_⟩
    · change r₂ (i u) (j u) q * sq u q = _
      rw [show sq u q = _ from rfl, mul_div_cancel₀ _ hn]
    · change b (i u) (j u) * ((C.line a).frame.baseFrame 0 / b (i u) (j u)) = _
      field_simp [hre.2.1]
  · intro n a s hs p q hp hq hX hχ v w he
    let u : A := (n,a)
    let p' := angleChange O (i u) (j u) p
    have hA := (anchors u hp).2.2
    have h := sameSkyAngle_of_ov (vsub u hp) hχ
    have hOld := sameSkyAngle_trans (sameSkyAngle_symm hA) h
    have hq' := v.lift.2.2.2.2.2.1 v.at_point
    have hEq := germAt_reads hO hLocal (vsub u hp).1 hq' h v w he
    change h1GermAngularReadV1 (line u) s hs p hp (Quot.mk _ w) = _
    rw [← hEq,readAt u s hs p hp,germAt_comp,oldRead u u hs.1 hX (fact u hp) hq
      (anchors u hp).2.1.1 hq' hOld]
    have hm := (anchors u hp).2.1.1
    have hSelf : SameSkyAngle O (j u) (j u) p' p' :=
      sameSkyAngle_trans (sameSkyAngle_symm hA) hA
    have hR := (scalarMixed (j u) (j u) (j u) hm hm hm hSelf hSelf).1
    have hrn := (frame_transition_at hO hLocal
      (sameSkyAngle_actual hO hLocal hm hm hSelf) hm hSelf).2.2.1
    have hn : r (j u) (j u) (h1ProjectiveAngleV1 p') ≠ 0 := by
      simpa only [r,etaCoord] using hrn
    have hOne := mul_left_cancel₀ hn (hR.trans (mul_one _).symm)
    rw [hOne,one_mul]
  · intro n a s hs S hSo hSV
    let u : A := (n,a)
    let W := h1SymbolCone S
    have hL : OpModDomLiftsInto O x (i u) (O.UOp (i u)) W := by
      have L := lift u
      have hSub : W ⊆ h1SymbolCone (V u) := fun _ h => ⟨hSV h.1,h.2⟩
      exact ⟨L.1,L.2.1,L.2.2.1,h1_symbol_cone_open hSo,h1_symbol_cone_conic S,
        fun _ h => L.2.2.2.2.2.1 (hSub h),fun _ h => L.2.2.2.2.2.2 _ (hSub h)⟩
    let pp := overlap_restrict_pair hO hLocal (j u) (i u) hL
    let Wₐ := overlapTarget O x (j u) (i u) W
    let Sₐ : Set H3ModQ := {q | ((q 0,q 1),(1 : ℂ)) ∈ Wₐ}
    have hSₐo : IsOpen Sₐ := pp.2.2.2.2.2.1.preimage
      (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    have hCone : h1SymbolCone Sₐ = Wₐ := by
      ext p
      constructor
      · intro hp
        have ht := hp.1
        change ((h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1),(1 : ℂ)) ∈ Wₐ at ht
        rw [etaCoord] at ht
        have h := (pp.2.2.2.2.2.2.1 _ ht).2 p.2 hp.2
        simpa only [mul_one] using h
      · intro hp
        have hh := pp.2.2.2.2.2.2.1 _ hp
        refine ⟨?_,hh.1⟩
        change ((h1ProjectiveAngleV1 p 0,h1ProjectiveAngleV1 p 1),(1 : ℂ)) ∈ Wₐ
        rw [etaCoord]
        simpa only [inv_mul_cancel₀ hh.1] using hh.2 p.2⁻¹ (inv_ne_zero hh.1)
    have hSaSub : Sₐ ⊆ C.V a := by
      intro q hq
      have hu : angleChange O (j u) (i u) ((q 0,q 1),1) ∈ h1SymbolCone (V u) :=
        ⟨hSV hq.2.1.1,hq.2.1.2⟩
      have he := fact u hu
      rw [angleChange_inv] at he
      exact (etaQ q) ▸ he.1
    have hMap : Set.MapsTo (angleChangeFin O (i u) (j u)) S Sₐ := by
      intro q hq
      have hp : ((q 0,q 1),(1 : ℂ)) ∈ W := ⟨by simpa only [h1ProjectiveAngleV1,etaQ] using hq,one_ne_zero⟩
      have hov := vsub u ⟨hSV hp.1,hp.2⟩
      change angleChange O (i u) (j u) ((q 0,q 1),1) ∈ Wₐ
      refine ⟨H.2.2.1 _ _ _ hov,?_⟩
      change angleChange O (j u) (i u) (angleChange O (i u) (j u) ((q 0,q 1),1)) ∈
        overlapSource O x (j u) (i u) W
      rw [angleChange_inv]
      exact ⟨hp,hov⟩
    let old := hOld a hs.1 Sₐ hSₐo hSaSub
    have hEq : overlapSource O x (j u) (i u) W = W := by
      apply Set.inter_eq_left.mpr
      intro p hp
      exact vsub u ⟨hSV hp.1,hp.2⟩
    have hPair := pp.1
    change OpModOvPair O x (j u) (i u) (overlapSource O x (j u) (i u) W) Wₐ at hPair
    rw [hEq,← hCone] at hPair
    let tMono := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (j u) (i u) W (h1SymbolCone Sₐ) hPair
    have hWSub : W ⊆ opModDomOv O x (i u) (j u) := fun _ h => vsub u ⟨hSV h.1,h.2⟩
    refine ⟨?_,?_⟩
    · intro z hz
      exact pull_module_analytic hSo hWSub hMap (old.1 _ (tMono.2.2.2 0 _ hz))
    · intro c z hz d p hp
      have hz' := tMono.2.2.2 0 z hz
      have hl := tMono.2.2.1 0 c z hz
      have heq := old.2.2 _ _ (tMono.2.2.2 0 _ (analytic_smul c hz)) (analytic_smul c hz') hl
      have hpp : angleChange O (i u) (j u) p ∈ h1SymbolCone Sₐ := ⟨hMap hp.1,hp.2⟩
      exact (heq d _ hpp).trans (old.2.1 c _ hz' d _ hpp)

end ProjectiveTwistorEinsteinGerms.Cards

end
