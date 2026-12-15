module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_family_triple_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology Matrix

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma tubeOpen {V : Set H3ModQ} (hV : IsOpen V) (z t : ℝ) :
    IsOpen (h3Tube V z t) := by
  have h1 : IsOpen {p : F1PhasePt | p.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {p : F1PhasePt | h3BaseQ p ∈ V} :=
    hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {p : F1PhasePt | ‖p.1 0‖ < z} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hr (a : Fin 3) : IsOpen {p : F1PhasePt | p.2 0 ≠ 0 ∧ ‖p.2 a / p.2 0‖ < t} :=
    ((((continuous_apply a).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V z t = ({p | p.2 0 ≠ 0} ∩ {p | h3BaseQ p ∈ V}) ∩
      ({p | ‖p.1 0‖ < z} ∩ ({p | p.2 0 ≠ 0 ∧ ‖p.2 1 / p.2 0‖ < t} ∩
        {p | p.2 0 ≠ 0 ∧ ‖p.2 2 / p.2 0‖ < t})) := by
    ext p; simp [h3Tube]; tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter ((hr 1).inter (hr 2)))

private lemma tubeConic (V : Set H3ModQ) (z t : ℝ) : f1IsConic (h3Tube V z t) :=
  fun _ hp c hc =>
    ⟨mul_ne_zero hc hp.1, hp.2.1, hp.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.2⟩

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]

private lemma vecEta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun j => by fin_cases j <;> rfl

private lemma toCone (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext p
  change ((![p.1 0, p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ (p.1 ∈ V ∧ p.2 ≠ 0)
  rw [vecEta]

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)

private lemma moduleZero {V : Set H3ModQ} (hV : IsOpen V) (d : ℤ) :
    opModIsAnalytic d (h1SymbolCone V) (fun _ _ _ => 0) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  rw [toCone]
  exact ⟨(hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
    fun _ hp _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩

private lemma semiZero {V : Set H3ModQ} {W : Set ((ℂ × ℂ) × ℂ)} {U : Set F1PhasePt}
    {ψ : F1ZSym → F1ZSym} {τ : OpModSec → OpModSec}
    (hV : IsOpen V)
    (hτ : h4IsOpModSemiOn U (h1SymbolCone V) W h4GermStdModAct h4GermStdModAct ψ τ) :
    opModEqOn W (τ (fun _ _ _ => 0)) (fun _ _ _ => 0) := by
  intro k p hp
  have h := hτ.2.2.1 0 0 _ (moduleZero hV 0) k p hp
  have hz : opModSmul 0 (fun _ _ _ => 0) = (fun _ _ _ => 0) := by
    funext a b c; simp [opModSmul]
  rw [hz] at h
  simpa [opModSmul] using h

private lemma genForm : opModToH3Form 0 opModGen0 = g1ModGen := by
  funext r q t
  simp [opModToH3Form, opModGen0, g1ModGen]

/-- G.1 division in integer-indexed section coordinates, keeping the same operator
on the entire source tube. -/
private lemma cyclic (hB : T_h_4b2a_linear_and_sheaf_mod_v1) (hG : T_g_1_local_model_v1)
    {V : Set H3ModQ} {z t : ℝ} (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    let P := g1FormToSym d (opModToH3Form d v)
    f1ZIsAnalytic d (h3Tube V z t) P ∧
    opModEqOn (h1SymbolCone V) (h4GermStdModAct P opModGen0) v := by
  have hv' : g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
    change h3ModIsAnalytic d (h3ConeDom V) _
    rw [← toCone]; exact hv.2
  have h0 : f1ZIsAnalytic d (g1Tube V z t) f1ZZero :=
    ⟨fun _ _ _ _ => rfl, tubeOpen hV _ _, tubeConic _ _ _,
      fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
      fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
  have hdiv := (hG.2.2.1 V z t d f1ZZero hV hz ht h0).2.2.2.2.2.2.1 _ hv'
  refine ⟨hdiv.1, ?_⟩
  intro k p hp
  rw [hB.1.2.2 V z t _ d 0 _ opModGen0 hV hz ht (coneOpen hV)
    (fun _ hx => ⟨hx.2, hx.1⟩) hdiv.1 (moduleGen hB hV) k p hp]
  simp only [opStdModAct, opModOfH3Form, genForm, add_zero]
  split_ifs with hkd
  · have he := hdiv.2 (d - k).toNat (![p.1.1, p.1.2], p.2) ⟨hp.1, hp.2⟩
    have hsub : d - ((d - k).toNat : ℤ) = k := by omega
    simp only [opModToH3Form, hsub, Matrix.cons_val_zero, Matrix.cons_val_one] at he
    exact he
  · exact (hv.1 k (lt_of_not_ge hkd) p hp).symm

/-- The comparison of two generator images can be made after a reverse edge
on a smaller angular window. The three global annihilators still test the
entire kernel on that window. -/
private lemma reverseScalar (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG : T_g_1_local_model_v1) (hSchur : T_g_3_moving_modules_and_framing_v1)
    {V₀ V : Set H3ModQ} {z₀ t₀ z t : ℝ} (hV₀ : IsOpen V₀) (hconn : IsPreconnected V₀)
    (hne : V₀.Nonempty) (hV : IsOpen V) (hz₀ : 0 < z₀) (ht₀ : 0 < t₀)
    (hz : 0 < z) (ht : 0 < t) {w : OpModSec} (hw : opModIsAnalytic 0 (h1SymbolCone V₀) w)
    (hann : ∀ P, f1ZIsAnalytic 1 (h3Tube V z t) P →
      opModEqOn (h1SymbolCone V) (h4GermStdModAct P opModGen0) (fun _ _ _ => 0) →
      opModEqOn (h1SymbolCone V₀) (h4GermStdModAct P w) (fun _ _ _ => 0)) :
    ∃ c : ℂ, opModEqOn (h1SymbolCone V₀) w (opModSmul c opModGen0) := by
  obtain ⟨_, _, _, _, _, _, hMono, _⟩ := hB.2.2.2.2
  have test (P : F1ZSym) (hP : f1ZIsAnalytic 1 f1ConicSector P)
      (hkill : g1ModEqOn (g1ConeDom V) (g1Act 1 P g1ModGen) g1ModZero) :
      g1ModEqOn (g1ConeDom V₀) (g1Act 1 P (opModToH3Form 0 w)) g1ModZero := by
    have hPV := hMono 1 _ _ P (tubeOpen hV z t) (tubeConic _ _ _) (fun _ hp => hp.1) hP
    have hPV₀ := hMono 1 _ _ P (tubeOpen hV₀ z₀ t₀) (tubeConic _ _ _) (fun _ hp => hp.1) hP
    have hkill' : opModEqOn (h1SymbolCone V) (h4GermStdModAct P opModGen0) (fun _ _ _ => 0) := by
      intro k p hp
      rw [hB.1.2.2 V z t _ 1 0 P opModGen0 hV hz ht (coneOpen hV)
        (fun _ hx => ⟨hx.2, hx.1⟩) hPV (moduleGen hB hV) k p hp]
      simp only [opStdModAct, opModOfH3Form, genForm]
      split_ifs
      · exact hkill _ (![p.1.1, p.1.2], p.2) ⟨hp.1, hp.2⟩
      · rfl
    intro r p hp
    have hp' : ((p.1 0, p.1 1), p.2) ∈ h1SymbolCone V₀ :=
      ⟨by rw [vecEta]; exact hp.1, hp.2⟩
    have he := (hB.1.2.2 V₀ z₀ t₀ _ 1 0 P w hV₀ hz₀ ht₀ (coneOpen hV₀)
      (fun _ hx => ⟨hx.2, hx.1⟩) hPV₀ hw (1 - (r : ℤ)) _ hp').symm.trans
        (hann P hPV hkill' _ _ hp')
    have hle : (1 : ℤ) - (r : ℤ) ≤ 1 + 0 := by omega
    have hnat : (1 + 0 - (1 - (r : ℤ))).toNat = r := by omega
    simp only [opStdModAct, opModOfH3Form, hle, hnat, vecEta, ↓reduceIte] at he
    exact he
  have hw' : g1ModIsAnalytic 0 (g1ConeDom V₀) (opModToH3Form 0 w) := by
    change h3ModIsAnalytic 0 (h3ConeDom V₀) _
    rw [← toCone]; exact hw.2
  obtain ⟨c, hc⟩ := hSchur.2.2.1.2.2.2.1 V₀ _ hV₀ hconn hne hw'
    (test g1OpP0 hG.1.2.2.1 (hG.1.2.1 V hV).2.1)
    (fun i => test (g1OpDq i) (hG.1.2.2.2.1 i) ((hG.1.2.1 V hV).2.2.1 i))
  refine ⟨c, ?_⟩
  intro k p hp
  by_cases hk : k ≤ 0
  · let r := (0 - k).toNat
    have hr : (0 : ℤ) - (r : ℤ) = k := by omega
    have he := hc r (![p.1.1, p.1.2], p.2) ⟨hp.1, hp.2⟩
    have heq : r = 0 ↔ k = 0 := by omega
    simpa only [opModToH3Form, g1ModSmul, g1ModGen, hr, heq, opModSmul, opModGen0,
      Matrix.cons_val_zero, Matrix.cons_val_one] using he
  · have hc' := lt_of_not_ge hk
    rw [hw.1 k hc' p hp]
    simp [opModSmul, opModGen0, ne_of_gt hc']

private lemma secTrans {W : Set ((ℂ × ℂ) × ℂ)} {v w u : OpModSec}
    (h : opModEqOn W v w) (h' : opModEqOn W w u) : opModEqOn W v u :=
  fun k p hp => (h k p hp).trans (h' k p hp)

private lemma secSymm {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (h : opModEqOn W v w) : opModEqOn W w v :=
  fun k p hp => (h k p hp).symm

private lemma secRefl (W : Set ((ℂ × ℂ) × ℂ)) (v : OpModSec) : opModEqOn W v v :=
  fun _ _ _ => rfl

private lemma genAction (hB : T_h_4b2a_linear_and_sheaf_mod_v1) {V : Set H3ModQ} {z t : ℝ}
    (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t) {d : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic d (h3Tube V z t) P) :
    opModIsAnalytic d (h1SymbolCone V) (h4GermStdModAct P opModGen0) := by
  have h := hB.2.2.1 _ _ hP.2.1 hP.2.2.1 (coneOpen hV) (coneStable V) (coneLift hz ht)
  simpa only [add_zero] using h.2.1 d 0 P opModGen0 hP (moduleGen hB hV)

private lemma semiCyclic (hB : T_h_4b2a_linear_and_sheaf_mod_v1) {V : Set H3ModQ} {z t : ℝ}
    {W : Set ((ℂ × ℂ) × ℂ)} {ψ : F1ZSym → F1ZSym} {τ : OpModSec → OpModSec}
    (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t)
    (hτ : h4IsOpModSemiOn (h3Tube V z t) (h1SymbolCone V) W h4GermStdModAct h4GermStdModAct ψ τ)
    {d : ℤ} {P : F1ZSym} {v : OpModSec} (hP : f1ZIsAnalytic d (h3Tube V z t) P)
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (he : opModEqOn (h1SymbolCone V) (h4GermStdModAct P opModGen0) v) :
    opModEqOn W (τ v) (h4GermStdModAct (ψ P) (τ opModGen0)) :=
  secTrans (secSymm (hτ.1 d _ _ (genAction hB hV hz ht hP) hv he))
    (hτ.2.2.2.2 d 0 P opModGen0 hP (moduleGen hB hV))

/-- Apply the reverse edge to a cyclic image, and use the operator inverse
on the inner tube. This step does not use any inverse of a composite. -/
private lemma returnCyclic (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Vi Vk₀ : Set H3ModQ} {zi ti zk₀ tk₀ : ℝ}
    {τki : OpModSec → OpModSec} {ψki : F1ZSym → F1ZSym}
    (hi : IsOpen Vi) (hk₀ : IsOpen Vk₀)
    (hzi : 0 < zi) (hti : 0 < ti) (hzk₀ : 0 < zk₀) (htk₀ : 0 < tk₀)
    (hki : h4IsOpModSemiOn (h3Tube Vi zi ti) (h1SymbolCone Vi) (h1SymbolCone Vk₀)
      h4GermStdModAct h4GermStdModAct ψki τki)
    {d : ℤ} {Q P : F1ZSym} {w u : OpModSec}
    (hQ : f1ZIsAnalytic d (h3Tube Vi zi ti) Q)
    (hrev : f1ZIsAnalytic d (h3Tube Vk₀ zk₀ tk₀) (ψki Q))
    (hP : f1ZIsAnalytic d (h3Tube Vk₀ zk₀ tk₀) P)
    (he : f1ZEqOn (h3Tube Vk₀ zk₀ tk₀) (ψki Q) P)
    (hw : opModIsAnalytic d (h1SymbolCone Vi) w)
    (hu : opModIsAnalytic 0 (h1SymbolCone Vi) u)
    (hwu : opModEqOn (h1SymbolCone Vi) w (h4GermStdModAct Q u)) :
    opModEqOn (h1SymbolCone Vk₀) (τki w) (h4GermStdModAct P (τki u)) := by
  have hiAct := hB.2.2.1 _ _ hQ.2.1 hQ.2.2.1 (coneOpen hi) (coneStable Vi) (coneLift hzi hti)
  have hkAct := hB.2.2.1 _ _ hP.2.1 hP.2.2.1 (coneOpen hk₀) (coneStable Vk₀) (coneLift hzk₀ htk₀)
  have hQu : opModIsAnalytic d (h1SymbolCone Vi) (h4GermStdModAct Q u) := by
    simpa only [add_zero] using hiAct.2.1 d 0 Q u hQ hu
  have hv := hki.2.2.2.1 0 u hu
  exact secTrans (hki.1 d _ _ hw hQu hwu) (secTrans (hki.2.2.2.2 d 0 Q u hQ hu)
    (hkAct.1 d 0 _ _ _ _ hrev hP hv hv he (secRefl _ _)))

/-- Untwist a conjugated operator on the left, using the two actual
associativity relations on sections and cancellation by the adjoint. -/
private lemma untwist (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {z t : ℝ} (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t)
    {C P Q : F1ZSym} {d : ℤ} {v : OpModSec}
    (hC : g5IsNormalizedUnitary (h3Tube V z t) C)
    (hP : f1ZIsAnalytic d (h3Tube V z t) P) (hQ : f1ZIsAnalytic d (h3Tube V z t) Q)
    (he : f1ZEqOn (h3Tube V z t) P (g5Ad C d Q)) (hv : opModIsAnalytic 0 (h1SymbolCone V) v) :
    opModEqOn (h1SymbolCone V)
      (h4GermStdModAct (f1ZAdjoint 0 C) (h4GermStdModAct P v))
      (h4GermStdModAct Q (h4GermStdModAct (f1ZAdjoint 0 C) v)) := by
  let U := h3Tube V z t
  let W := h1SymbolCone V
  let D := f1ZAdjoint 0 C
  let w := h4GermStdModAct D v
  let a := h4GermStdModAct Q w
  obtain ⟨_, _, _, _, _, _, _, _, oneAn, prodAn, adjAn, _⟩ := hB.2.2.2.2
  obtain ⟨congr, act, unit, assoc, _⟩ :=
    hB.2.2.1 U W hP.2.1 hP.2.2.1 (coneOpen hV) (coneStable V) (coneLift hz ht)
  have hD := adjAn 0 U C hC.1
  have hw : opModIsAnalytic 0 W w := act 0 0 _ _ hD hv
  have ha : opModIsAnalytic d W a := by simpa only [add_zero] using act d 0 _ _ hQ hw
  have hCQ : f1ZIsAnalytic d U (f1ZProd 0 d C Q) := by
    simpa only [zero_add] using prodAn 0 d U _ _ hC.1 hQ
  have hAd : f1ZIsAnalytic d U (g5Ad C d Q) := by
    simpa only [g5Ad, add_zero] using prodAn d 0 U _ _ hCQ hD
  have hCa : opModIsAnalytic d W (h4GermStdModAct C a) := by
    simpa only [zero_add] using act 0 d _ _ hC.1 ha
  have hPv : opModIsAnalytic d W (h4GermStdModAct P v) := by
    simpa only [add_zero] using act d 0 _ _ hP hv
  have hstep : opModEqOn W (h4GermStdModAct P v) (h4GermStdModAct C a) :=
    secTrans (congr d 0 _ _ _ _ hP hAd hv hv he (secRefl _ _))
      (secTrans (assoc d 0 _ _ _ _ hCQ hD hv) (assoc 0 d 0 C Q w hC.1 hQ hw))
  exact secTrans (congr 0 d _ _ _ _ hD hD hPv hCa (fun _ _ _ => rfl) hstep)
    (secTrans (secSymm (assoc 0 0 d D C a hD hC.1 ha))
      (secTrans (congr 0 d _ _ _ _ (prodAn 0 0 U _ _ hD hC.1)
        (oneAn U hP.2.1 hP.2.2.1).1 ha ha hC.2.2.1 (secRefl _ _)) (unit d a ha)))

/-- On the target window, cancelling the unit restores the actual composite
and its degree-zero value. -/
private lemma restore (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {z t : ℝ} (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t)
    {C : F1ZSym} (hC : g5IsNormalizedUnitary (h3Tube V z t) C)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModEqOn (h1SymbolCone V)
      (h4GermStdModAct C (h4GermStdModAct (f1ZAdjoint 0 C) v)) v := by
  obtain ⟨_, _, _, _, _, _, _, _, oneAn, prodAn, adjAn, _⟩ := hB.2.2.2.2
  obtain ⟨congr, _, unit, assoc, _⟩ :=
    hB.2.2.1 _ _ hC.1.2.1 hC.1.2.2.1 (coneOpen hV) (coneStable V) (coneLift hz ht)
  have hD := adjAn 0 _ _ hC.1
  exact secTrans (secSymm (assoc 0 0 d _ _ _ hC.1 hD hv))
    (secTrans (congr 0 d _ _ _ _ (prodAn 0 0 _ _ _ hC.1 hD)
      (oneAn _ hC.1.2.1 hC.1.2.2.1).1 hv hv hC.2.2.2 (secRefl _ _)) (unit d v hv))

private lemma restrictSection {V₀ V : Set H3ModQ} (hV₀ : IsOpen V₀) (hs : V₀ ⊆ V)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModIsAnalytic d (h1SymbolCone V₀) v := by
  have hsub : h3ConeDom V₀ ⊆ h3ConeDom V := fun _ hp => ⟨hs hp.1, hp.2⟩
  have ha := hv.2
  rw [toCone] at ha
  refine ⟨fun a h p hp => hv.1 a h p ⟨hs hp.1, hp.2⟩, ?_⟩
  rw [toCone]
  exact ⟨(hV₀.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
    fun _ hp _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(ha.2.2.2.1 r).1.mono hsub, fun p hp => (ha.2.2.2.1 r).2 p (hsub hp)⟩,
    fun K hK hKV => ha.2.2.2.2 K hK (hKV.trans hsub)⟩

/-- First pull back a competing generator by the inverse of the direct
edge. G.3 makes it scalar, and the nonzero marked coefficient fixes that
scalar. Then apply G.1 division to arbitrary analytic sections. For the
triple comparison the competing image is the adjoint times the composite. -/
theorem S_h_3_local_family_triple_v5_v1 (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG : T_g_1_local_model_v1) (hSchur : T_g_3_moving_modules_and_framing_v1) :
    T_h_3_local_family_triple_v5 := by
  intro Vi₀ Vi Vk₀ Vk zi ti zk₀ tk₀ zk tk Φik Φki ψik ψki τik τki q Jik
  dsimp only
  intro hi₀ hsi hi hk₀ hconn hne hsk hk hzi hti hzk₀ htk₀ hlz hlt
    hmik hmki hik hki hrev hF hR hsmall hreturn hq hneJ hJ
  let Ui := h3Tube Vi zi ti
  let Uk₀ := h3Tube Vk₀ zk₀ tk₀
  let Uk := h3Tube Vk zk tk
  let Wi₀ := h1SymbolCone Vi₀
  let Wi := h1SymbolCone Vi
  let Wk₀ := h1SymbolCone Vk₀
  let Wk := h1SymbolCone Vk
  let p : (ℂ × ℂ) × ℂ := ((q 0, q 1), 1)
  have hp₀ : p ∈ Wi₀ := ⟨by change (![q 0, q 1] : H3ModQ) ∈ Vi₀; rwa [vecEta], one_ne_zero⟩
  have hp : p ∈ Wi := ⟨hsi hp₀.1, hp₀.2⟩
  have hzk := lt_of_lt_of_le hzk₀ hlz
  have htk := lt_of_lt_of_le htk₀ hlt
  have hoi := tubeOpen hi zi ti
  have hci := tubeConic Vi zi ti
  have hok := tubeOpen hk zk tk
  have hck := tubeConic Vk zk tk
  have hok₀ := tubeOpen hk₀ zk₀ tk₀
  have hck₀ := tubeConic Vk₀ zk₀ tk₀
  have hus : Uk₀ ⊆ Uk := fun _ hx => ⟨hx.1, hsk hx.2.1, lt_of_lt_of_le hx.2.2.1 hlz,
    lt_of_lt_of_le hx.2.2.2.1 hlt, lt_of_lt_of_le hx.2.2.2.2 hlt⟩
  have hfor := (hik Uk Ui hok hck (Subset.refl _) hoi hci (Subset.refl _) hmik).2.2.2.2.1
  have hback := (hki Ui Uk₀ hoi hci (Subset.refl _) hok₀ hck₀ (Subset.refl _) hmki).2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, monoOp, _, _, _, adjAn, _, _, _, scalarGen, _⟩ := hB.2.2.2.2
  have hgk := moduleGen hB hk
  have hgi := hF.2.2.2.1 0 _ hgk
  have compare (w : OpModSec) (hw : opModIsAnalytic 0 Wi w)
      (hval : opModPrincipal 0 w p.1 p.2 = Jik q)
      (hann : ∀ P, f1ZIsAnalytic 1 Uk P →
        opModEqOn Wk (h4GermStdModAct P opModGen0) (fun _ _ _ => 0) →
        opModEqOn Wi (h4GermStdModAct (ψik P) w) (fun _ _ _ => 0)) :
      opModEqOn Wi₀ w (τik opModGen0) := by
    have hrw := hR.2.2.2.1 0 _ hw
    have htest (P : F1ZSym) (hP : f1ZIsAnalytic 1 Uk P)
        (hz : opModEqOn Wk (h4GermStdModAct P opModGen0) (fun _ _ _ => 0)) :
        opModEqOn Wk₀ (h4GermStdModAct P (τki w)) (fun _ _ _ => 0) := by
      have hQ := (hfor 1 P hP).1
      have hstep := returnCyclic hB hi hk₀ hzi hti hzk₀ htk₀ hR hQ (hback 1 _ hQ).1
        (monoOp 1 Uk Uk₀ P hok₀ hck₀ hus hP) (hrev 1 P hP)
        (moduleZero hi 1) hw (secSymm (hann P hP hz))
      exact secTrans (secSymm hstep) (semiZero hi hR)
    obtain ⟨c, hc⟩ := reverseScalar hB hG hSchur hk₀ hconn hne hk hzk₀ htk₀ hzk htk hrw htest
    have hcg : opModIsAnalytic 0 Wk₀ (opModSmul c opModGen0) := by
      have he : opModSmul c opModGen0 = (fun d _ _ => if d = 0 then c else 0) := by
        funext d x s
        by_cases hd : d = 0 <;> simp [opModGen0, opModSmul, hd]
      rw [he]
      exact scalarGen Wk₀ (fun _ => c) (coneOpen hk₀) (coneStable Vk₀) (fun _ _ => analyticAt_const)
    have he : opModEqOn Wi₀ w (opModSmul c (τik opModGen0)) :=
      secTrans (secSymm (hreturn 0 w hw)) (secTrans (hsmall 0 _ _ hrw hcg hc)
        (fun k x hx => hF.2.2.1 0 c _ hgk k x ⟨hsi hx.1, hx.2⟩))
    have hc1 : c = 1 := by
      have hcp : opModPrincipal 0 w p.1 p.2 =
          c * opModPrincipal 0 (τik opModGen0) (q 0, q 1) 1 := he 0 p hp₀
      rw [hval, hJ] at hcp
      exact mul_right_cancel₀ hneJ (by simpa only [one_mul] using hcp.symm)
    intro k x hx
    simpa [hc1, opModSmul] using he k x hx
  have compareAll (F : OpModSec → OpModSec)
      (hw : opModIsAnalytic 0 Wi (F opModGen0))
      (hval : opModPrincipal 0 (F opModGen0) p.1 p.2 = Jik q)
      (hz : opModEqOn Wi (F (fun _ _ _ => 0)) (fun _ _ _ => 0))
      (hcyc : ∀ d P v, f1ZIsAnalytic d Uk P → opModIsAnalytic d Wk v →
        opModEqOn Wk (h4GermStdModAct P opModGen0) v →
        opModEqOn Wi (F v) (h4GermStdModAct (ψik P) (F opModGen0))) :
      ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) (τik v) := by
    have he := compare (F opModGen0) hw hval
      (fun P hP he => secTrans (secSymm (hcyc 1 P _ hP (moduleZero hk 1) he)) hz)
    intro d v hv
    obtain ⟨hP, hPv⟩ := cyclic hB hG hk hzk htk hv
    have hQ := (hfor d _ hP).1
    have hg := hB.2.2.1 Ui Wi₀ hoi hci (coneOpen hi₀) (coneStable Vi₀)
      (fun x hx => coneLift hzi hti x ⟨hsi hx.1, hx.2⟩)
    have hstep := hg.1 d 0 _ _ _ _ hQ hQ (restrictSection hi₀ hsi hw)
      (restrictSection hi₀ hsi hgi) (fun _ _ _ => rfl) he
    intro k x hx
    have hx' : x ∈ Wi := ⟨hsi hx.1, hx.2⟩
    exact (hcyc d _ v hP hv hPv k x hx').trans ((hstep k x hx).trans
      (semiCyclic hB hk hzk htk hF hP hv hPv k x hx').symm)
  constructor
  · intro F hs hval
    exact compareAll F (hs.2.2.2.1 0 _ hgk) hval (semiZero hk hs)
      (fun _ _ _ hP hv he => semiCyclic hB hk hzk htk hs hP hv he)
  · intro Vj zj tj Φij Φjk ψij ψjk τij τjk C χij lam Jij Jjk
      hj hzj htj hmij hmjk hij hjk hC hAd hA hD hphase hJij hJjk hroot
    let Uj := h3Tube Vj zj tj
    let Wj := h1SymbolCone Vj
    let B := fun v => τij (τjk v)
    let D := f1ZAdjoint 0 C
    let F := fun v => h4GermStdModAct D (B v)
    have hoj := tubeOpen hj zj tj
    have hcj := tubeConic Vj zj tj
    have hab := (hij Uj Ui hoj hcj (Subset.refl _) hoi hci (Subset.refl _) hmij).2.2.2.2.1
    have hbc := (hjk Uk Uj hok hck (Subset.refl _) hoj hcj (Subset.refl _) hmjk).2.2.2.2.1
    obtain ⟨congr, act, _, _, _, _, _, smul, principal⟩ :=
      hB.2.2.1 Ui Wi hoi hci (coneOpen hi) (coneStable Vi) (coneLift hzi hti)
    have hgenj := hD.2.2.2.1 0 _ hgk
    have hgeni := hA.2.2.2.1 0 _ (moduleGen hB hj)
    have hDop : f1ZIsAnalytic 0 Ui D := adjAn 0 Ui C hC.1
    have hBv {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d Wk v) :
        opModIsAnalytic d Wi (B v) := hA.2.2.2.1 d _ (hD.2.2.2.1 d _ hv)
    have hFv {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d Wk v) :
        opModIsAnalytic d Wi (F v) := by
      simpa only [F, zero_add] using act 0 d D (B v) hDop (hBv hv)
    -- Compute the composite symbol using the lift of the actual middle section.
    have hmark : opModPrincipal 0 (B opModGen0) (q 0, q 1) 1 = Jik q := by
      let P := g1FormToSym 0 (opModToH3Form 0 (τjk opModGen0))
      obtain ⟨hP, hPv⟩ := cyclic hB hG hj hzj htj hgenj
      have hPg := hab 0 P hP
      have he := semiCyclic hB hj hzj htj hA hP hgenj hPv 0 p hp
      have hpr := principal (ψij P) _ hPg.1 hgeni p hp
      have hsym := hPg.2 _ (coneLift hzi hti p hp)
      change f1Principal 0 (ψij P) (![0, q 0, q 1], ![1, 0, 0]) =
        f1Principal 0 P (Φij (![0, q 0, q 1], ![1, 0, 0])) at hsym
      rw [hphase] at hsym
      have hpt : f1Principal 0 P (![0, χij q 0, χij q 1], ![lam, 0, 0]) = Jjk (χij q) := by
        simpa [P, f1Principal, g1FormToSym, f1OfDrop, opModToH3Form, opModPrincipal] using hJjk
      calc
        _ = opModPrincipal 0 (h4GermStdModAct (ψij P) (τij opModGen0)) p.1 p.2 := he
        _ = f1Principal 0 (ψij P) (![0, q 0, q 1], ![1, 0, 0]) *
            opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 := hpr
        _ = _ := by rw [hsym, hpt, hJij, hroot, mul_comm]
    refine ⟨hmark, ?_⟩
    have hFmark : opModPrincipal 0 (F opModGen0) p.1 p.2 = Jik q := by
      have hres := restore hB hi hzi hti hC (hBv hgk) 0 p hp
      have hpr := principal C (F opModGen0) hC.1 (hFv hgk) p hp
      have hpc : f1Principal 0 C (![0,p.1.1,p.1.2],![p.2,0,0]) = 1 :=
        hC.2.1.2 _ (coneLift hzi hti p hp)
      rw [hpc, one_mul] at hpr
      exact hpr.symm.trans (hres.trans hmark)
    have hFzero : opModEqOn Wi (F (fun _ _ _ => 0)) (fun _ _ _ => 0) := by
      have hz := moduleZero hk 0
      have hzi' := moduleZero hi 0
      have hBzero := secTrans (hA.1 0 _ _ (hD.2.2.2.1 0 _ hz)
        (moduleZero hj 0) (semiZero hk hD)) (semiZero hj hA)
      have he := congr 0 0 D D _ _ hDop hDop (hBv hz) hzi' (fun _ _ _ => rfl) hBzero
      have hzero : opModSmul 0 (fun _ _ _ => 0) = (fun _ _ _ => 0) := by
        funext a b c; simp [opModSmul]
      intro k x hx
      have hh := smul 0 0 0 D _ hDop hzi' k x hx
      rw [hzero] at hh
      exact (he k x hx).trans (by simpa [opModSmul] using hh)
    have hFcyc (d : ℤ) (P : F1ZSym) (v : OpModSec)
        (hP : f1ZIsAnalytic d Uk P) (hv : opModIsAnalytic d Wk v)
        (he : opModEqOn Wk (h4GermStdModAct P opModGen0) v) :
        opModEqOn Wi (F v) (h4GermStdModAct (ψik P) (F opModGen0)) := by
      have hPj := (hbc d P hP).1
      have hPi := (hab d _ hPj).1
      have hAj := hB.2.2.1 Uj Wj hoj hcj (coneOpen hj) (coneStable Vj) (coneLift hzj htj)
      have hmid : opModIsAnalytic d Wj (h4GermStdModAct (ψjk P) (τjk opModGen0)) := by
        simpa only [add_zero] using hAj.2.1 d 0 _ _ hPj hgenj
      have hout : opModIsAnalytic d Wi (h4GermStdModAct (ψij (ψjk P)) (B opModGen0)) := by
        simpa only [add_zero] using act d 0 _ _ hPi (hBv hgk)
      have hstep := secTrans (hA.1 d _ _ (hD.2.2.2.1 d v hv) hmid
        (semiCyclic hB hk hzk htk hD hP hv he)) (hA.2.2.2.2 d 0 _ _ hPj hgenj)
      exact secTrans (congr 0 d D D _ _ hDop hDop (hBv hv) hout (fun _ _ _ => rfl) hstep)
        (untwist hB hi hzi hti hC hPi (hfor d _ hP).1 (hAd d P hP) (hBv hgk))
    intro d v hv
    have he := compareAll F (hFv hgk) hFmark hFzero hFcyc d v hv
    have hg := hB.2.2.1 Ui Wi₀ hoi hci (coneOpen hi₀) (coneStable Vi₀)
      (fun x hx => coneLift hzi hti x ⟨hsi hx.1, hx.2⟩)
    have hundo : opModEqOn Wi₀ (B v) (h4GermStdModAct C (F v)) :=
      fun k x hx => (restore hB hi hzi hti hC (hBv hv) k x ⟨hsi hx.1, hx.2⟩).symm
    exact secTrans hundo
      (hg.1 0 d C C _ _ hC.1 hC.1 (restrictSection hi₀ hsi (hFv hv))
        (restrictSection hi₀ hsi (hF.2.2.2.1 d v hv)) (fun _ _ _ => rfl) he)

end ProjectiveTwistorEinsteinGerms.Cards

end
