module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_slit_original_frame_physical_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_projective_chosen_standard_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private theorem retained_root_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext k
  fin_cases k <;> rfl

private theorem chosen_mod_principal_scale {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic 0 W v) {p : (ℂ × ℂ) × ℂ} (hp : p ∈ W) (ht : p.2 ≠ 0)
    {s : ℂ} (hs : s ≠ 0) :
    opModPrincipal 0 v p.1 s = opModPrincipal 0 v p.1 p.2 := by
  have he := (hv.2.2.2.2.1 0).2 (![p.1.1, p.1.2], p.2) hp (s / p.2) (div_ne_zero hs ht)
  simpa [opModPrincipal, h3ModPiece, opModToH3Form, div_mul_cancel₀ s ht] using he

theorem S_h_4c2b_slit_original_frame_physical_v1_v1
    (hCal : T_h_1_slit_projective_chosen_standard_v1) : T_h_4c2b_slit_original_frame_physical_v1 := by
  intro ι κ O1 O2 h kOp x i j q0 hStd1 hStd2 hRetained x2
  obtain ⟨r, Vs, F, FI, χ, χI, lam, J, phi1, phi1I, phi2, phi2I, Φ, iso1, iso1I, iso2, iso2I, τ, τI,
    hr, hVso, hVsc, hWs, hWt, hχa, hχIa, hχ, hχI, heqVs, hΦ, hF, hFI, hJa, hJ, hPhase,
    hIsoS, hIsoT, hGenerator, hForward, hReverse, hInverse, ⟨S⟩, ⟨T⟩⟩ :=
    hRetained
  refine ⟨r, Vs, F, FI, χ, χI, lam, J, phi1, phi1I, phi2, phi2I, Φ, iso1, iso1I, iso2, iso2I, τ, τI,
    hr, hVso, hVsc, hWs, hWt, hχa, hχIa, hχ, hχI, heqVs, hΦ, hF, hFI, hJa, hJ, hPhase,
    hIsoS, hIsoT, hGenerator, hForward, hReverse, hInverse, ⟨S⟩, ⟨T⟩, ?_⟩
  intro Xs Xt Qs Qt As At Cs Ct hs ht hQso hQto hOldS hOldT a_s a_t γ C_s C_t D_s D_t B
  have hChosenS : H1ChosenStraighteningV1 O1 x i S.center S.angular S.rZ S.rTheta
      phi1 S.straight iso1 iso1I := by
    simpa only [H1ChosenStraighteningV1, h4RecenterPointV1, h4ReindexPointV1,
      Function.comp_apply, add_zero] using S.chosen
  have hLiftS : OpModDomLiftsInto O1 x i S.phasePair.U (h1SymbolCone S.angular) := by
    simpa only [OpModDomLiftsInto, h4RecenterPointV1, h4ReindexPointV1,
      Function.comp_apply, add_zero] using S.lift
  obtain ⟨hAs, hAsn, hReadS⟩ := hCal Cs hs S.center S.angular S.rZ S.rTheta
    phi1 S.straight iso1 iso1I hQso hStd1 hOldS hChosenS S.phasePair S.operatorPair hLiftS
  obtain ⟨hAt, hAtn, hReadT⟩ := hCal Ct ht T.center T.angular T.rZ T.rTheta
    phi2 T.straight iso2 iso2I hQto hStd2 hOldT T.chosen T.phasePair T.operatorPair T.lift
  have hIncS : Vs ∩ Qs ⊆ S.angular ∩ Qs := fun _ hp => ⟨S.contains hp.1,hp.2⟩
  have hIncT : Metric.ball ![q0.1,q0.2] r ∩ Qt ⊆ T.angular ∩ Qt :=
    fun _ hp => ⟨T.contains hp.1,hp.2⟩
  have hS (q : H3ModQ) (hq : q ∈ B) : χ q ∈ Vs ∩ Qs := ⟨(hχ q hq.1.1).1,hq.2⟩
  refine ⟨?_, ?_⟩
  · intro q hq
    exact ((hAt q (hIncT hq.1)).mul (hJa q hq.1.1)).div
      ((hAs (χ q) (hIncS (hS q hq))).comp (hχa q hq.1.1)) (hAsn (χ q) (hIncS (hS q hq)))
  intro q hq
  have hsn : a_s (χ q) ≠ 0 := hAsn _ (hIncS (hS q hq))
  have htn : a_t q ≠ 0 := hAtn _ (hIncT hq.1)
  have hJn : J q ≠ 0 := (hJ q hq.1.1).2.1
  have hLn : lam q ≠ 0 := (hJ q hq.1.1).1
  have hSquareS : C_s (χ q) ≠ 0 :=
    mul_ne_zero (Cs.frame.relativeSquare_ne (x,χ q) ⟨hs,hq.2⟩) (Cs.frame.baseFrame_ne x hs)
  have hSquareT : C_t q ≠ 0 :=
    mul_ne_zero (Ct.frame.relativeSquare_ne (x2,q) ⟨ht,hq.1.2⟩) (Ct.frame.baseFrame_ne x2 ht)
  refine ⟨div_ne_zero (mul_ne_zero htn hJn) hsn, ?_, ?_⟩
  · change (a_t q * J q / a_s (χ q)) ^ 2 =
      (a_t q ^ 2 * C_t q / (a_s (χ q) ^ 2 * C_s (χ q))) * (J q ^ 2 * C_s (χ q) / C_t q)
    field_simp [hsn, hSquareS, hSquareT]
  intro u hu p_s p_t hps hpt ha hb Va Vb hVao hVa hVbo hVb hMap Wa Wb U_s U_t Ls Lt hs' ht' v hv
  have hsQ : h1ProjectiveAngleV1 p_s = χ q := by
    change (![p_s.1.1,p_s.1.2] : H3ModQ) = χ q
    rw [hps]
    exact retained_root_eta _
  have htQ : h1ProjectiveAngleV1 p_t = q := by
    change (![p_t.1.1,p_t.1.2] : H3ModQ) = q
    rw [hpt]
    exact retained_root_eta _
  have hpS : p_s ∈ h1SymbolCone (S.angular ∩ Qs) := by
    refine ⟨?_, hs'.2⟩
    change h1ProjectiveAngleV1 p_s ∈ S.angular ∩ Qs
    rw [hsQ]
    exact hIncS (hS q hq)
  have hpT : p_t ∈ h1SymbolCone (T.angular ∩ Qt) := by
    refine ⟨?_, ht'.2⟩
    change h1ProjectiveAngleV1 p_t ∈ T.angular ∩ Qt
    rw [htQ]
    exact hIncT hq.1
  have hP_s := hReadS p_s hpS ⟨U_s,Wa,Ls,hs',v⟩
  have hP_t := hReadT p_t hpT ⟨U_t,Wb,Lt,ht',⟨F v.val,hv⟩⟩
  change h1GermAngularReadV1 Cs x hs p_s ha (Quot.mk _ ⟨U_s,Wa,Ls,hs',v⟩) =
    a_s (h1ProjectiveAngleV1 p_s) * opModPrincipal 0 (iso1 v.val) p_s.1 p_s.2 at hP_s
  change h1GermAngularReadV1 Ct x2 ht p_t hb (Quot.mk _ ⟨U_t,Wb,Lt,ht',⟨F v.val,hv⟩⟩) =
    a_t (h1ProjectiveAngleV1 p_t) * opModPrincipal 0 (iso2 (F v.val)) p_t.1 p_t.2 at hP_t
  rw [hsQ] at hP_s
  rw [htQ] at hP_t
  have hSubA : Va ⊆ Vs := hVa.trans Set.inter_subset_left
  have hSubB : Vb ⊆ Metric.ball ![q0.1,q0.2] r := hVb.trans Set.inter_subset_left
  have hP := (hGenerator.2.2.2.2 Va Vb hVao hSubA hVbo hSubB hMap v.val v.property p_t ht').1
  have hRad : opModPrincipal 0 (iso1 v.val) p_s.1 (lam q * u) =
      opModPrincipal 0 (iso1 v.val) p_s.1 p_s.2 :=
    chosen_mod_principal_scale (hIsoS Va hVao hSubA 0 v.val v.property) hs' hs'.2 (mul_ne_zero hLn hu)
  have hPrincipal : opModPrincipal 0 (iso2 (F v.val)) p_t.1 p_t.2 =
      opModPrincipal 0 (iso1 v.val) p_s.1 p_s.2 * J q := by
    have hExact : opModPrincipal 0 (iso2 (F v.val)) p_t.1 p_t.2 =
        opModPrincipal 0 (iso1 v.val) p_s.1 (lam q * u) * J q := by
      simpa only [hps, hpt, retained_root_eta] using hP
    exact hExact.trans (congrArg (· * J q) hRad)
  rw [hP_s, hP_t, hPrincipal]
  change a_t q * (opModPrincipal 0 (iso1 v.val) p_s.1 p_s.2 * J q) =
    (a_t q * J q / a_s (χ q)) * (a_s (χ q) * opModPrincipal 0 (iso1 v.val) p_s.1 p_s.2)
  field_simp [hsn]

end ProjectiveTwistorEinsteinGerms.Cards

end
