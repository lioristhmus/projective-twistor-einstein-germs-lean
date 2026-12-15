module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_slit_angular_four_window_v1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private theorem fourWindow_analytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem fourWindow_frame
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hStd : OpIsLocallyStandardModuleAtV2 O x) (i j : ι) (p : (ℂ × ℂ) × ℂ)
    (hp : p ∈ opModDomOv O x i j) :
    let y := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) i
    O.cY i j y * O.skyFrame x i p.1 =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 p.1 *
        O.skyFrame x j (p1p1Coord (O.modPatch i) (O.modPatch j) p.1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hStd
  exact h i j p hp

private theorem fourWindow_frame_ne
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hStd : OpIsLocallyStandardModuleAtV2 O x) (i : ι) (p : (ℂ × ℂ) × ℂ)
    (hp : p ∈ O.modDom x i) : O.skyFrame x i p.1 ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hStd
  exact (h i p hp).2

private theorem angular_read_eq_fibre
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {X : Set MPt} {V : Set H3ModQ} {iso : MPt → OpModSec → OpModSec}
    (P : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V iso) (hx : x ∈ X)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (hw : p ∈ W)
    {v w : H1SymbolSection W}
    (he : (Quot.mk _ v : H1SymbolFiber O x i U W p) = Quot.mk _ w) :
    h1GermAngularReadV1 P x hx p hp (Quot.mk _ ⟨U,W,L,hw,v⟩) =
      h1GermAngularReadV1 P x hx p hp (Quot.mk _ ⟨U,W,L,hw,w⟩) := by
  apply congrArg
  exact Quot.sound ⟨U, W, L, hw, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    v, w, fun _ _ _ => rfl, fun _ _ _ => rfl, he⟩

private theorem angular_read_unit
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {X : Set MPt} {V : Set H3ModQ} {iso : MPt → OpModSec → OpModSec}
    (A : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V iso) (hx : x ∈ X)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (ha : p ∈ W)
    (P : F1ZSym) {v : OpModSec}
    (hP : f1ZIsAnalytic 0 U P)
    (hUnit : f1Principal 0 P (h1SymbolSkyLift O x i p) = 1)
    (hv : opModIsAnalytic 0 W v)
    (hw : opModIsAnalytic 0 W (O.modAct x i P v)) :
    h1GermAngularReadV1 A x hx p hp (Quot.mk _ ⟨U,W,L,ha,⟨O.modAct x i P v,hw⟩⟩) =
      h1GermAngularReadV1 A x hx p hp (Quot.mk _ ⟨U,W,L,ha,⟨v,hv⟩⟩) := by
  let u : H1SymbolSection W := ⟨v, hv⟩
  let w : H1SymbolSection W := ⟨opModSmul 0 v, fourWindow_analytic_smul 0 hv⟩
  apply angular_read_eq_fibre
  refine Quot.sound (H1SymbolFiberRel.balance P hP u w ?_ ?_)
  · intro k q _
    simp [u, w, opModAdd, opModSmul]
  · intro k q _
    simp [u, w, opModAdd, opModSmul, hUnit]

private theorem angular_read_smul
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {X : Set MPt} {V : Set H3ModQ} {iso : MPt → OpModSec → OpModSec}
    (P : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V iso) (hx : x ∈ X)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (hw : p ∈ W) (hW : W ⊆ h1SymbolCone V)
    (a : ℂ) (v : H1SymbolSection W)
    (ha : opModPrincipal 0 (iso x (opModSmul a v.val)) p.1 p.2 =
      a * opModPrincipal 0 (iso x v.val) p.1 p.2) :
    h1GermAngularReadV1 P x hx p hp
      (Quot.mk _ ⟨U,W,L,hw,⟨opModSmul a v.val, fourWindow_analytic_smul a v.property⟩⟩) =
      a * h1GermAngularReadV1 P x hx p hp (Quot.mk _ ⟨U,W,L,hw,v⟩) := by
  unfold h1GermAngularReadV1
  rw [P.model_reads x hx p hp _ hW, P.model_reads x hx p hp _ hW, ha]
  rw [← smul_eq_mul a _, map_smul, smul_eq_mul]

theorem S_h_4c2b_slit_angular_four_window_v1_v1 : T_h_4c2b_slit_angular_four_window_v1 := by
  intro ι κ O1 O2 h i1 i2 j1 j2 x Xs Xt Vs1 Vs2 Vt1 Vt2 As1 As2 At1 At2
    S1 S2 T1 T2 hxs hxt F1 F2 T c γ1 γ2 hAngS hAngT hStdS hStdT hc hg1 hg2 hcfS hcfT
    Bs1 Bs2 Bt1 Bt2 hBs1 hBsubS1 hBs2 hBsubS2 hBt1 hBsubT1 hBt2 hBsubT2
    Ws1 Ws2 Wt1 Wt2 Us1 Us2 Ut1 Ut2 Ls1 Ls2 Lt1 Lt2 hOvS hOvT
    ps1 ps2 pt1 pt2 hs1 hs2 ht1 ht2 hps1 hps2 hpt1 hpt2 hCoordS hCoordT
    y1 y2 y1' u1 u2 cs ct hu1 hu2 hcs hct hContact ks1 ks2 kt1 kt2 τs τt
    hTA hT0 hGain1 hGain2 hFan1 hFan2 hRatio hIsoS2 hIsoT1 hIsoT2 e hGen η1 η2 ρ
  let rs := O1.rootTrans i1 i2 x (O1.modPatch i1).1 (O1.modPatch i1).2 ps1.1
  let rt := O2.rootTrans j1 j2 (h.base x) (O2.modPatch j1).1 (O2.modPatch j1).2 pt1.1
  have hWs1 : Ws1 ⊆ h1SymbolCone Vs1 := fun _ hq => ⟨hBsubS1 hq.1,hq.2⟩
  have hWs2 : Ws2 ⊆ h1SymbolCone Vs2 := fun _ hq => ⟨hBsubS2 hq.1,hq.2⟩
  have hWt1 : Wt1 ⊆ h1SymbolCone Vt1 := fun _ hq => ⟨hBsubT1 hq.1,hq.2⟩
  have hWt2 : Wt2 ⊆ h1SymbolCone Vt2 := fun _ hq => ⟨hBsubT2 hq.1,hq.2⟩
  have hks1 : ks1 ≠ 0 := fourWindow_frame_ne hStdS i1 ps1 (Ls1.2.2.2.2.2.1 hs1)
  have hks2 : ks2 ≠ 0 := fourWindow_frame_ne hStdS i2 ps2 (Ls2.2.2.2.2.2.1 hs2)
  have hkt1 : kt1 ≠ 0 := fourWindow_frame_ne hStdT j1 pt1 (Lt1.2.2.2.2.2.1 ht1)
  have hkt2 : kt2 ≠ 0 := fourWindow_frame_ne hStdT j2 pt2 (Lt2.2.2.2.2.2.1 ht2)
  have hFS := fourWindow_frame hStdS i1 i2 ps1 (hOvS.2.2.2.2.2.1 hs1)
  have hFT := fourWindow_frame hStdT j1 j2 pt1 (hOvT.2.2.2.2.2.1 ht1)
  change cs * ks1 = rs * O1.skyFrame x i2
    (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) ps1.1) at hFS
  change ct * kt1 = rt * O2.skyFrame (h.base x) j2
    (p1p1Coord (O2.modPatch j1) (O2.modPatch j2) pt1.1) at hFT
  rw [hCoordS] at hFS
  rw [hCoordT] at hFT
  have hrS : rs = cs * ks1 / ks2 := (eq_div_iff hks2).mpr hFS.symm
  have hrT : rt = ct * kt1 / kt2 := (eq_div_iff hkt2).mpr hFT.symm
  have hrs : rs ≠ 0 := hrS.symm ▸ div_ne_zero (mul_ne_zero hcs hks1) hks2
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hτS, _⟩ := hStdS
  obtain ⟨_, _, _, _, hActEq, hActAn, _, _, _, _, _, hActSmul, _, _, hτ, _, _, _, _, _, _, _⟩ := hStdT
  have hτs := (hτS i1 i2 Ws2 Ws1 hOvS).2.2.2 0 e.val e.property
  have hF1 := hFan1 0 (τs e.val) hτs
  have hF2 := hFan2 0 e.val e.property
  have hτt := (hτ j1 j2 Wt2 Wt1 hOvT).2.2.2 0 (F2 e.val) hF2
  have hReadS := hAngS x hxs Us1 Us2 Ws1 Ws2 hOvS Ls1 Ls2 hWs1 hWs2 ps1 ps2 hCoordS hs1 hs2 hps1 hps2 e hτs
  have hReadT := hAngT (h.base x) hxt Ut1 Ut2 Wt1 Wt2 hOvT Lt1 Lt2 hWt1 hWt2 pt1 pt2 hCoordT ht1 ht2 hpt1 hpt2
    ⟨F2 e.val,hF2⟩ hτt
  have hS := hGain1 ⟨τs e.val,hτs⟩ hF1
  have hT := hGain2 e hF2
  let sourceRead := fun w : H1SymbolSection Ws2 =>
    h1GermAngularReadV1 S2 x hxs ps2 hps2 (Quot.mk _ ⟨Us2,Ws2,Ls2,hs2,w⟩)
  let ds := sourceRead e
  have hds : ds ≠ 0 := by
    change S2.frame.line (x,h1ProjectiveAngleV1 ps2)
      (S2.model x hxs ps2 hps2 (Quot.mk _ ⟨Us2,Ws2,Ls2,hs2,e⟩)) ≠ 0
    rw [S2.model_reads x hxs ps2 hps2 _ hWs2, hGen]
    intro he
    exact one_ne_zero ((S2.frame.line (x,h1ProjectiveAngleV1 ps2)).injective (he.trans (map_zero _).symm))
  let vT := O2.modAct (h.base x) j1 T (τt (F2 e.val))
  have hvT : opModIsAnalytic 0 Wt1 vT := by
    simpa only [add_zero] using hActAn j1 Ut1 Wt1 0 0 T (τt (F2 e.val)) Lt1 hTA hτt
  have hScaleRead := angular_read_smul T1 hxt pt1 hpt1 Lt1 ht1 hWt1 c ⟨vT,hvT⟩ (hIsoT1 c ⟨vT,hvT⟩)
  have hRead := angular_read_eq_fibre T1 hxt pt1 hpt1 Lt1 ht1
    (v := ⟨F1 (τs e.val),hF1⟩) (w := ⟨opModSmul c vT, fourWindow_analytic_smul c hvT⟩)
    (Quot.sound (H1SymbolFiberRel.agree (hRatio 0 e.val e.property)))
  rw [hScaleRead, angular_read_unit T1 hxt pt1 hpt1 Lt1 ht1 T hTA hT0 hτt hvT] at hRead
  let dsτ := h1GermAngularReadV1 S1 x hxs ps1 hps1
    (Quot.mk _ ⟨Us1,Ws1,Ls1,hs1,⟨τs e.val,hτs⟩⟩)
  let dtF := h1GermAngularReadV1 T1 (h.base x) hxt pt1 hpt1
    (Quot.mk _ ⟨Ut1,Wt1,Lt1,ht1,⟨F1 (τs e.val),hF1⟩⟩)
  let dtτ := h1GermAngularReadV1 T1 (h.base x) hxt pt1 hpt1
    (Quot.mk _ ⟨Ut1,Wt1,Lt1,ht1,⟨τt (F2 e.val),hτt⟩⟩)
  let dt := h1GermAngularReadV1 T2 (h.base x) hxt pt2 hpt2
    (Quot.mk _ ⟨Ut2,Wt2,Lt2,ht2,⟨F2 e.val,hF2⟩⟩)
  have hsτ : dsτ = rs * ds := hReadS
  have htτ : dtτ = rt * dt := hReadT
  have ht : dt = γ2 * ds := hT
  have hGamma : γ1 * rs = c * rt * γ2 := by
    apply mul_right_cancel₀ hds
    calc
      (γ1 * rs) * ds = γ1 * dsτ := by rw [hsτ, mul_assoc]
      _ = dtF := hS.symm
      _ = c * dtτ := hRead
      _ = (c * rt * γ2) * ds := by rw [htτ, ht]; ring
  let b1 := u1⁻¹ * kt1 / ks1
  let b2 := u2⁻¹ * kt2 / ks2
  have hb1 : b1 ≠ 0 := div_ne_zero (mul_ne_zero (inv_ne_zero hu1) hkt1) hks1
  have hb2 : b2 ≠ 0 := div_ne_zero (mul_ne_zero (inv_ne_zero hu2) hkt2) hks2
  have hContactRatio : cs / u1 = ct / u2 := (div_eq_div_iff hu1 hu2).mpr (by simpa [mul_comm] using hContact)
  have hb : b1 * rs = rt * b2 := by
    calc
      b1 * rs = (cs / u1) * (kt1 / ks2) := by
        dsimp only [b1]
        rw [hrS]
        field_simp [hu1, hks1, hks2]
      _ = (ct / u2) * (kt1 / ks2) := by rw [hContactRatio]
      _ = rt * b2 := by
        dsimp only [b2]
        rw [hrT]
        field_simp [hu2, hkt2, hks2]
  have hη1 : η1 ≠ 0 := div_ne_zero hg1 hb1
  have hη2 : η2 ≠ 0 := div_ne_zero hg2 hb2
  have hη : η1 = c * η2 := by
    apply mul_right_cancel₀ (mul_ne_zero hb1 hrs)
    change (γ1 / b1) * (b1 * rs) = (c * (γ2 / b2)) * (b1 * rs)
    calc
      (γ1 / b1) * (b1 * rs) = γ1 * rs := by field_simp [hb1]
      _ = c * rt * γ2 := hGamma
      _ = (c * (γ2 / b2)) * (b1 * rs) := by rw [hb]; field_simp [hb2]
  refine ⟨div_ne_zero hcfT hcfS, hη1, hη2, hη, ?_, ?_⟩
  · intro d v hv
    have hScale : (ρ / η1) * c = ρ / η2 := by
      rw [hη]
      field_simp [hc, hη2]
    let a := ρ / η2
    have hτ' := hτ j1 j2 Wt2 Wt1 hOvT
    have hFv := hFan2 d v hv
    have hτv := hτ'.2.2.2 d (F2 v) hFv
    have hScaled := fourWindow_analytic_smul a hFv
    have hRight := hActEq j1 Ut1 Wt1 0 d T T (τt (opModSmul a (F2 v)))
      (opModSmul a (τt (F2 v))) Lt1 hTA hTA
      (hτ'.2.2.2 d _ hScaled) (fourWindow_analytic_smul a hτv) (fun _ _ _ => rfl)
      (hτ'.2.2.1 d a _ hFv)
    have hRight' := hActSmul j1 Ut1 Wt1 0 d a T (τt (F2 v)) Lt1 hTA hτv
    intro k p hp
    change opModSmul (ρ / η1) (F1 (τs v)) k p.1 p.2 =
      O2.modAct (h.base x) j1 T (τt (opModSmul a (F2 v))) k p.1 p.2
    rw [hRight k p hp, hRight' k p hp]
    change (ρ / η1) * F1 (τs v) k p.1 p.2 = a * O2.modAct (h.base x) j1 T (τt (F2 v)) k p.1 p.2
    rw [hRatio d v hv k p hp]
    change (ρ / η1) * (c * _) = a * _
    rw [← mul_assoc, hScale]

  · let m := ks2 * O1.coneFrame x / ds
    let eM : H1SymbolSection Ws2 := ⟨opModSmul m e.val, fourWindow_analytic_smul m e.property⟩
    have hm := angular_read_smul S2 hxs ps2 hps2 Ls2 hs2 hWs2 m e (hIsoS2 m e)
    have hm' : sourceRead eM = ks2 * O1.coneFrame x := by
      rw [show sourceRead eM = m * ds from hm]
      exact div_mul_cancel₀ _ hds
    have hf := hFan2 0 eM.val eM.property
    refine ⟨eM, hm', fourWindow_analytic_smul (ρ / η2) hf, ?_⟩
    rw [angular_read_smul T2 hxt pt2 hpt2 Lt2 ht2 hWt2 (ρ / η2) ⟨F2 eM.val,hf⟩
      (hIsoT2 (ρ / η2) ⟨F2 eM.val,hf⟩), hGain2 eM hf]
    change (ρ / η2) * (γ2 * sourceRead eM) = _
    rw [hm']
    change ((O2.coneFrame (h.base x) / O1.coneFrame x) / (γ2 / (u2⁻¹ * kt2 / ks2))) *
        (γ2 * (ks2 * O1.coneFrame x)) =
      u2⁻¹ * (kt2 * O2.coneFrame (h.base x))
    field_simp [hg2, hcfS, hu2, hks2, hkt2]

end ProjectiveTwistorEinsteinGerms.Cards

end
