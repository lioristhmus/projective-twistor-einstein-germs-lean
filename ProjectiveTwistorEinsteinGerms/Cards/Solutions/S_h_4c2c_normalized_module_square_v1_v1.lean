module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_normalized_module_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology Matrix

private lemma h4c2cSquare_opModEqOn_refl (W : Set ((ℂ × ℂ) × ℂ)) (m : OpModSec) :
    opModEqOn W m m := fun _ _ _ => rfl

private lemma h4c2cSquare_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 :=
  fun d pt hpt => (h d pt hpt).symm

private lemma h4c2cSquare_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h12 : opModEqOn W m1 m2) (h23 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d pt hpt => (h12 d pt hpt).trans (h23 d pt hpt)

private lemma h4c2cSquare_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4c2cSquare_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private lemma h4c2cSquare_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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

theorem S_h_4c2c_normalized_module_square_v1_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) : T_h_4c2c_normalized_module_square_v1 := by
  intro Vs Vt rZ rTheta Ut ψA ψB P FA FB Ms Mt BInv root hVs hVsconn hVsne hVt hrZ hrTheta hUt hUtc
  dsimp only
  intro hLift hP hPfirst hPinv hΨ hA hB hBinvl hBinvr hBinvloc hBinvsmul hroot hrootne hrootEq
  let Us := h3Tube Vs rZ rTheta
  let Ws : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vs ∧ pt.2 ≠ 0}
  let Wt : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vt ∧ pt.2 ≠ 0}
  let A := fun v => Mt (FA v)
  let B := fun v => FB (Ms v)
  let PA := fun v => h4GermStdModAct P (A v)
  let adjP := f1ZAdjoint 0 P
  obtain ⟨_, hRigidity, hMod, _, hOp⟩ := hB2a
  obtain ⟨_, _, _, _, _, _, _, _, hOne, hProd, hAdj, _, _, _, _, hGen⟩ := hOp
  have hCone (V : Set H3ModQ) (pt : (ℂ × ℂ) × ℂ)
      (hpt : (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0) :
      pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ c * pt.2 ≠ 0 :=
    ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  obtain ⟨hCongr, hAn, hUnit, hAssoc, _, _, hAdd, hSmul, hPrincipal⟩ :=
    hMod Ut Wt hUt hUtc (h4c2cSquare_isOpen_opCone hVt) (hCone Vt) hLift
  obtain ⟨hAloc, hAadd, hAsmul, hAan, hAact⟩ := hA
  have hAdjP : f1ZIsAnalytic 0 Ut adjP := hAdj 0 Ut P hP
  have hOneAn := (hOne Ut hUt hUtc).1
  have hInvAn : f1ZIsAnalytic 0 Ut (f1ZProd 0 0 adjP P) := hProd 0 0 Ut adjP P hAdjP hP
  have hPact {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d Wt v) :
      opModIsAnalytic d Wt (h4GermStdModAct P v) := by
    simpa only [zero_add] using hAn 0 d P v hP hv
  have hPAdjCancel {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d Wt v) :
      opModEqOn Wt (h4GermStdModAct adjP (h4GermStdModAct P v)) v :=
    h4c2cSquare_opModEqOn_trans (h4c2cSquare_opModEqOn_symm (hAssoc 0 0 d adjP P v hAdjP hP hv))
      (h4c2cSquare_opModEqOn_trans (hCongr 0 d _ _ _ _ hInvAn hOneAn hv hv hPinv
        (h4c2cSquare_opModEqOn_refl Wt v)) (hUnit d v hv))
  have hTwist : h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct ψB PA := by
    refine ⟨?_, ?_, ?_, fun d v hv => hPact (hAan d v hv), ?_⟩
    · intro d u v hu hv huv
      exact hCongr 0 d P P _ _ hP hP (hAan d u hu) (hAan d v hv)
        (fun _ _ _ => rfl) (hAloc d u v hu hv huv)
    · intro d u v hu hv
      have hu' := hAan d u hu
      have hv' := hAan d v hv
      exact h4c2cSquare_opModEqOn_trans
        (hCongr 0 d P P _ _ hP hP (hAan d _ (h4c2cSquare_opModIsAnalytic_add hu hv))
          (h4c2cSquare_opModIsAnalytic_add hu' hv') (fun _ _ _ => rfl) (hAadd d u v hu hv))
        (hAdd 0 d P _ _ hP hu' hv')
    · intro d c v hv
      have hv' := hAan d v hv
      exact h4c2cSquare_opModEqOn_trans
        (hCongr 0 d P P _ _ hP hP (hAan d _ (h4c2cSquare_opModIsAnalytic_smul c hv))
          (h4c2cSquare_opModIsAnalytic_smul c hv') (fun _ _ _ => rfl) (hAsmul d c v hv))
        (hSmul 0 d c P _ hP hv')
    · intro m d Q v hQ hv
      obtain ⟨hψA, hψB, hCross⟩ := hΨ m Q hQ
      have hv' := hAan d v hv
      have hActSrc : opModIsAnalytic (m + d) Ws (h4GermStdModAct Q v) := by
        obtain ⟨_, hAnSrc, _⟩ := hMod Us Ws hQ.2.1 hQ.2.2.1 (h4c2cSquare_isOpen_opCone hVs) (hCone Vs)
          (fun pt hpt => by
            refine ⟨hpt.2, ?_, ?_, ?_, ?_⟩
            · change (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vs
              exact hpt.1
            all_goals simp [hrZ, hrTheta])
        exact hAnSrc m d Q v hQ hv
      have hPψA : f1ZIsAnalytic m Ut (f1ZProd 0 m P (ψA Q)) := by
        simpa only [zero_add] using hProd 0 m Ut P (ψA Q) hP hψA
      have hConjAn : f1ZIsAnalytic m Ut (f1ZProd m 0 (f1ZProd 0 m P (ψA Q)) adjP) := by
        simpa only [add_zero] using hProd m 0 Ut _ adjP hPψA hAdjP
      have hAdjAn : opModIsAnalytic d Wt (h4GermStdModAct adjP (PA v)) := by
        simpa only [zero_add] using hAn 0 d adjP (PA v) hAdjP (hPact hv')
      exact h4c2cSquare_opModEqOn_trans
        (hCongr 0 (m + d) P P _ _ hP hP (hAan _ _ hActSrc) (hAn m d _ _ hψA hv')
          (fun _ _ _ => rfl) (hAact m d Q v hQ hv))
        (h4c2cSquare_opModEqOn_trans
          (h4c2cSquare_opModEqOn_symm (hAssoc 0 m d P (ψA Q) (A v) hP hψA hv'))
          (h4c2cSquare_opModEqOn_trans
            (hCongr m d _ _ _ _ hPψA hPψA hv' hAdjAn (fun _ _ _ => rfl)
              (h4c2cSquare_opModEqOn_symm (hPAdjCancel hv')))
            (h4c2cSquare_opModEqOn_trans
              (h4c2cSquare_opModEqOn_symm (hAssoc m 0 d _ adjP (PA v) hPψA hAdjP (hPact hv')))
              (hCongr m d _ _ _ _ hConjAn hψB (hPact hv') (hPact hv')
                (fun k q hq => (hCross k q hq).symm) (h4c2cSquare_opModEqOn_refl Wt (PA v))))))
  have hGenA := hAan 0 opModGen0 (hGen Ws (h4c2cSquare_isOpen_opCone hVs) (hCone Vs))
  have hPAtRoot : opModPrincipal 0 (PA opModGen0) root.1 root.2 =
      opModPrincipal 0 (B opModGen0) root.1 root.2 := by
    change opModPrincipal 0 (h4GermStdModAct P (A opModGen0)) root.1 root.2 = _
    rw [hPrincipal P (A opModGen0) hP hGenA root hroot]
    change P 0 (![0, root.1.1, root.1.2]) (![root.2, 0, 0]) * _ = _
    rw [hPfirst.2 _ (hLift root hroot), one_mul]
    exact hrootEq
  intro d v hv
  exact h4c2cSquare_opModEqOn_symm
    (hRigidity Vs Vt rZ rTheta ψB B PA BInv hVs hVsconn hVsne hVt hrZ hrTheta
      hB hTwist hBinvl hBinvr hBinvloc hBinvsmul ⟨root, hroot, hrootne, hPAtRoot⟩ d v hv)

end ProjectiveTwistorEinsteinGerms.Cards

end
