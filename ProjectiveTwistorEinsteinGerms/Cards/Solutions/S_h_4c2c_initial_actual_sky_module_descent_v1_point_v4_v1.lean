module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set FixedTangent PlaneWaves CoordinateFields

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)


private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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


private theorem h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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


private theorem compose_module_semi
    {Us Ut : Set F1PhasePt} {Ws Wt Wv : Set ((ℂ × ℂ) × ℂ)}
    {A B C : F1ZSym → OpModSec → OpModSec}
    {k l : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (hk : ∀ m Q, f1ZIsAnalytic m Us Q → f1ZIsAnalytic m Ut (k Q))
    (hA : ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
      opModIsAnalytic (m+d) Ws (A P v))
    (hB : ∀ m d P v, f1ZIsAnalytic m Ut P → opModIsAnalytic d Wt v →
      opModIsAnalytic (m+d) Wt (B P v))
    (hPlusS : ∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w →
      opModIsAnalytic d Ws (opModAdd v w))
    (hPlusT : ∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
      opModIsAnalytic d Wt (opModAdd v w))
    (hF : h4IsOpModSemiOn Us Ws Wt A B k F)
    (hG : h4IsOpModSemiOn Ut Wt Wv B C l G) :
    h4IsOpModSemiOn Us Ws Wv A C (l ∘ k) (G ∘ F) := by
  obtain ⟨hFcon,hFadd,hFsmul,hFan,hFact⟩ := hF
  obtain ⟨hGcon,hGadd,hGsmul,hGan,hGact⟩ := hG
  refine ⟨fun d v w hv hw he =>
    hGcon d (F v) (F w) (hFan d v hv) (hFan d w hw) (hFcon d v w hv hw he),
    ?_,?_,fun d v hv => hGan d (F v) (hFan d v hv),?_⟩
  · intro d v w hv hw
    have hv' := hFan d v hv
    have hw' := hFan d w hw
    have he := hGcon d _ _ (hFan d _ (hPlusS d v w hv hw)) (hPlusT d _ _ hv' hw') (hFadd d v w hv hw)
    have hR := hGadd d (F v) (F w) hv' hw'
    exact fun n p hp => (he n p hp).trans (hR n p hp)
  · intro d a v hv
    have hv' := hFan d v hv
    have he := hGcon d _ _ (hFan d _ (h4c2_opModIsAnalytic_smul a hv))
      (h4c2_opModIsAnalytic_smul a hv') (hFsmul d a v hv)
    have hR := hGsmul d a (F v) hv'
    exact fun n p hp => (he n p hp).trans (hR n p hp)
  · intro m d P v hP hv
    have hP' := hk m P hP
    have hv' := hFan d v hv
    have he := hGcon (m+d) _ _ (hFan (m+d) _ (hA m d P v hP hv))
      (hB m d (k P) (F v) hP' hv') (hFact m d P v hP hv)
    have hR := hGact m d (k P) (F v) hP' hv'
    exact fun n p hp => (he n p hp).trans (hR n p hp)

private theorem eqMod_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn W a b) (h' : opModEqOn W b c) : opModEqOn W a c :=
  fun n p hp => (h n p hp).trans (h' n p hp)

private theorem congr_triple_inverse
    {A B C D : Set ((ℂ × ℂ) × ℂ)}
    {F FInv G GInv H HInv : OpModSec → OpModSec}
    (hF : ∀ d u, opModIsAnalytic d A u → opModIsAnalytic d B (F u))
    (hG : ∀ d u, opModIsAnalytic d B u → opModIsAnalytic d C (G u))
    (hH : ∀ d u, opModIsAnalytic d C u → opModIsAnalytic d D (H u))
    (hHi : ∀ d u, opModIsAnalytic d D u → opModIsAnalytic d C (HInv u))
    (hGi : ∀ d u, opModIsAnalytic d C u → opModIsAnalytic d B (GInv u))
    (hGcon : ∀ d u v, opModIsAnalytic d C u → opModIsAnalytic d C v →
      opModEqOn C u v → opModEqOn B (GInv u) (GInv v))
    (hFcon : ∀ d u v, opModIsAnalytic d B u → opModIsAnalytic d B v →
      opModEqOn B u v → opModEqOn A (FInv u) (FInv v))
    (hFL : ∀ d u, opModIsAnalytic d A u → opModEqOn A (FInv (F u)) u)
    (hGL : ∀ d u, opModIsAnalytic d B u → opModEqOn B (GInv (G u)) u)
    (hHL : ∀ d u, opModIsAnalytic d C u → opModEqOn C (HInv (H u)) u) :
    ∀ d u, opModIsAnalytic d A u → opModEqOn A (FInv (GInv (HInv (H (G (F u)))))) u := by
  intro d u hu
  have hfu := hF d u hu
  have hgfu := hG d (F u) hfu
  have hhgfu := hH d (G (F u)) hgfu
  have hret := hGcon d _ _ (hHi d _ hhgfu) hgfu (hHL d _ hgfu)
  have hlast := hFcon d _ _ (hGi d _ (hHi d _ hhgfu)) hfu (eqMod_trans hret (hGL d _ hfu))
  exact eqMod_trans hlast (hFL d _ hu)

set_option maxHeartbeats 900000 in
theorem S_h_4c2c_initial_actual_sky_module_descent_v1_point_v4_v1
    (hStdAct : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4 := by
  intro ι O Lam x hO hStd i j Ji Jj Ii Ij di dj Ui Uj Xi Xj Qi Qj Ci Cj Di Dj Ai Aj Si Sj
    Fi FiInv Fj FjInv ai ajInv g ψ₀ Wci Wcj Wi Wj
    hCio hCic hCiU hCjo hCjc hCjU hDiX hDjX hDiover hDici hg hDjCj hAi hAj hAxI hAxJ
    hPair hPairRev hLi hLj hFi hFiInv hFj hFjInv hFiL hFiR hFjL hFjR M
  obtain ⟨_,_,_,_,_,hAct,_,_,_,_,_,_,_,_,hTau,hTauInv,hTauOp,_⟩ := hStd
  have hDio := hLi.1
  have hDic := hLi.2.1
  have hDjo := hLj.1
  have hDjc := hLj.2.1
  have hDjUj := hLj.2.2.1
  have hOpInvJ := Qj.inverse Cj Dj hCjo hCjc hCjU hDjo hDjc hDjX hDjCj
  have hG := hO.2.1 i j Dj Di hDjo hDjc hDjUj hDio hDic hDiover hg
  have old : h4IsOpModSemiOn Dj Wj Wi (O.modAct x j) (O.modAct x i) (O.phiOp i j) (O.tauMod x i j) :=
    ⟨(hTau i j Wj Wi hPair).1,(hTau i j Wj Wi hPair).2.1,(hTau i j Wj Wi hPair).2.2.1,
      (hTau i j Wj Wi hPair).2.2.2,hTauOp i j Dj Di Wj Wi hPair hLj hLi hDiover hg⟩
  have stdj := hStdAct.2.2.1 Cj Wcj hCjo hCjc (h4c2_isOpen_opCone hAj)
    (fun _ hp => ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩) hAxJ
  have hActJ := hAct j Dj Wj
  have hActI := hAct i Di Wi
  have hCompJ := compose_module_semi
    (fun m P hP => (hOpInvJ.2.2.2.2.1 m P hP).1)
    stdj.2.1 (fun m d P v => hActJ m d P v hLj)
    (fun _ _ _ => h4c2_opModIsAnalytic_add) (fun _ _ _ => h4c2_opModIsAnalytic_add)
    hFjInv old
  have hCompI := compose_module_semi
    (fun m P hP => (hG.2.2.2.2.1 m _
      (hOpInvJ.2.2.2.2.1 m P hP).1).1)
    stdj.2.1 (fun m d P v => hActI m d P v hLi)
    (fun _ _ _ => h4c2_opModIsAnalytic_add) (fun _ _ _ => h4c2_opModIsAnalytic_add)
    hCompJ hFi
  obtain ⟨inv,hinv⟩ := hTauInv i j
  obtain ⟨hInvCong,_,_,hInvAn,hInvL,hInvR⟩ := hinv Wj Wi hPair hPairRev
  refine ⟨hCompI,⟨inv, ?_, ?_, ?_⟩,?_⟩
  · exact fun d w hw => hFj.2.2.2.1 d _ (hInvAn d _ (hFiInv.2.2.2.1 d _ hw))
  · exact congr_triple_inverse (F := FjInv) (FInv := Fj) (G := O.tauMod x i j)
      (GInv := inv) (H := Fi) (HInv := FiInv) hFjInv.2.2.2.1 old.2.2.2.1 hFi.2.2.2.1 hFiInv.2.2.2.1
      hInvAn hInvCong hFj.1 hFjR hInvL hFiL
  · exact congr_triple_inverse (F := FiInv) (FInv := Fi) (G := inv)
      (GInv := O.tauMod x i j) (H := Fj) (HInv := FjInv) hFiInv.2.2.2.1 hInvAn hFj.2.2.2.1 hFjInv.2.2.2.1
      old.2.2.2.1 old.1 hFi.1 hFiR hInvR hFjL
  · intro R hx I J z hI hJ hz hi hj w hw
    let v := FjInv w
    have hv : opModIsAnalytic 0 Wj v := hFjInv.2.2.2.1 0 w hw
    have hτv := old.2.2.2.1 0 v hv
    have hu : opModIsAnalytic 0 Wi (FiInv (M w)) :=
      hFiInv.2.2.2.1 0 _ (hCompI.2.2.2.1 0 w hw)
    refine ⟨hu,hv,?_⟩
    have he : opModEqOn Wi (FiInv (M w)) (O.tauMod x i j v) := hFiL 0 _ hτv
    have hq : (Quot.mk (H1SymbolFiberRel O x i Di Wi (h1RootOpMarkV1 I z)) ⟨FiInv (M w),hu⟩) =
        (Quot.mk (H1SymbolFiberRel O x i Di Wi (h1RootOpMarkV1 I z)) ⟨O.tauMod x i j v,hτv⟩) :=
      Quot.sound (H1SymbolFiberRel.agree he)
    rw [hq]
    exact R.overlap_read x hx i j I J z Di Dj Wi Wj hI hJ hz hPair hLi hLj hi hj ⟨v,hv⟩ hτv

end ProjectiveTwistorEinsteinGerms.Cards

end
