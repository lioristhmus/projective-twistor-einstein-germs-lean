module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_phase_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped BigOperators Topology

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

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_small_tube {D : Set F1PhasePt} {V : Set H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) {q : H3ModQ}
    (hVq : q ∈ V) (hq : h1ChosenStraighteningAxisV1 q 1 ∈ D) :
    ∃ r > 0, Metric.ball q r ⊆ V ∧ h3Tube (Metric.ball q r) r r ⊆ D := by
  obtain ⟨rD, hrD, hD⟩ := Metric.isOpen_iff.mp hDo _ hq
  obtain ⟨rV, hrV, hV⟩ := Metric.isOpen_iff.mp hVo _ hVq
  let r := min rD rV
  have hr : 0 < r := lt_min hrD hrV
  refine ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hV, ?_⟩
  intro p hp
  have hdist : dist (p.1, (p.2 0)⁻¹ • p.2) (h1ChosenStraighteningAxisV1 q 1) < rD := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simpa [h1ChosenStraighteningAxisV1] using hp.2.2.1.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 0).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 1).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simp [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.1, hrD]
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.1.trans_le (min_le_left _ _)
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.2.trans_le (min_le_left _ _)
  have hnorm := hD hdist
  have hscaled := hDc _ hnorm (p.2 0) hp.1
  change (p.1, p.2 0 • ((p.2 0)⁻¹ • p.2)) ∈ D at hscaled
  rwa [smul_smul, mul_inv_cancel₀ hp.1, one_smul] at hscaled

private theorem chosen_axis_scale (q : H3ModQ) (t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q 1).1, t • (h1ChosenStraighteningAxisV1 q 1).2) =
      h1ChosenStraighteningAxisV1 q t := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [h1ChosenStraighteningAxisV1]

private theorem chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

private theorem chosen_axis_analytic (q : H3ModQ) :
    AnalyticAt ℂ (fun z => h1ChosenStraighteningAxisV1 z 1) q := by
  change AnalyticAt ℂ (fun z : H3ModQ => (![0, z 0, z 1], ![(1 : ℂ), 0, 0])) q
  refine AnalyticAt.prod ?_ analyticAt_const
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q

private theorem chosen_liouville_inverse {V : Set H3ModQ} {r rθ : ℝ} {phi : F1PhasePt → F1PhasePt}
    (S : H1ChosenStraighteningPhaseInverseV1 V r rθ phi)
    (han : AnalyticOnNhd ℂ phi (h3Tube V r rθ))
    (hL : h1ChosenStraighteningLiouvilleV1 phi (h3Tube V r rθ)) :
    h1ChosenStraighteningLiouvilleV1 S.inv S.U := by
  intro p hp v
  have hd := ((han _ (S.into_tube hp)).differentiableAt.hasFDerivAt).comp p
    ((S.analytic _ hp).differentiableAt.hasFDerivAt)
  have hev : phi ∘ S.inv =ᶠ[𝓝 p] id := Filter.eventually_of_mem (S.open_U.mem_nhds hp) fun z hz => S.right_inv z hz
  have hder : fderiv ℂ phi (S.inv p) (fderiv ℂ S.inv p v) = v := by
    have he := congrArg (fun f : F1PhasePt →L[ℂ] F1PhasePt => f v) (hd.fderiv.symm.trans hev.fderiv_eq)
    simpa only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply] using he
  have h := hL (S.inv p) (S.into_tube hp) (fderiv ℂ S.inv p v)
  rw [S.right_inv p hp, hder] at h
  exact h.symm

private theorem chosen_liouville_comp {U V : Set F1PhasePt} {phi psi : F1PhasePt → F1PhasePt}
    (hA : AnalyticOnNhd ℂ phi U) (hB : AnalyticOnNhd ℂ psi V)
    (hLA : h1ChosenStraighteningLiouvilleV1 phi U) (hLB : h1ChosenStraighteningLiouvilleV1 psi V) :
    h1ChosenStraighteningLiouvilleV1 (psi ∘ phi) (U ∩ phi ⁻¹' V) := by
  intro p hp v
  have hd := ((hB _ hp.2).differentiableAt.hasFDerivAt).comp p
    ((hA _ hp.1).differentiableAt.hasFDerivAt)
  change ∑ a : Fin 3, (psi (phi p)).2 a * (fderiv ℂ (psi ∘ phi) p v).1 a = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact (hLB (phi p) hp.2 _).trans (hLA p hp.1 v)

theorem S_h_1_chosen_straightening_phase_v1_v1 : T_h_1_chosen_straightening_phase_v1 := by
  intro ι O x i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv hS hT S T
    D_s D_t Φ ΦInv lam
  obtain ⟨hVs_open, _, _, hrs, hrθs, _, hanS, _, hhomS, hLS, haxisS, _, _⟩ := hS
  obtain ⟨hVt_open, _, _, hrt, hrθt, _, hanT, _, hhomT, hLT, haxisT, _, _⟩ := hT
  have hOs : IsOpen D_s := hanS.continuousOn.isOpen_inter_preimage
    (chosen_isOpen_h3Tube hVs_open rs rθs) T.open_U
  have hOt : IsOpen D_t := hanT.continuousOn.isOpen_inter_preimage
    (chosen_isOpen_h3Tube hVt_open rt rθt) S.open_U
  have hCs : f1IsConic D_s := by
    intro p hp c hc
    refine ⟨chosen_isConic_h3Tube Vs rs rθs _ hp.1 c hc, ?_⟩
    change phiS (p.1, c • p.2) ∈ T.U
    rw [hhomS p hp.1 c hc]
    exact T.conic_U _ hp.2 c hc
  have hCt : f1IsConic D_t := by
    intro p hp c hc
    refine ⟨chosen_isConic_h3Tube Vt rt rθt _ hp.1 c hc, ?_⟩
    change phiT (p.1, c • p.2) ∈ S.U
    rw [hhomT p hp.1 c hc]
    exact S.conic_U _ hp.2 c hc
  have hMap : Set.MapsTo Φ D_t D_s := fun p hp =>
    ⟨S.into_tube hp.2, by change phiS (S.inv (phiT p)) ∈ T.U; rw [S.right_inv _ hp.2]; exact T.into_U hp.1⟩
  have hMapInv : Set.MapsTo ΦInv D_s D_t := fun p hp =>
    ⟨T.into_tube hp.2, by change phiT (T.inv (phiS p)) ∈ S.U; rw [T.right_inv _ hp.2]; exact S.into_U hp.1⟩
  have hLeft : ∀ p ∈ D_t, ΦInv (Φ p) = p := fun p hp => by
    change T.inv (phiS (S.inv (phiT p))) = p
    rw [S.right_inv _ hp.2, T.left_inv _ hp.1]
  have hRight : ∀ p ∈ D_s, Φ (ΦInv p) = p := fun p hp => by
    change S.inv (phiT (T.inv (phiS p))) = p
    rw [T.right_inv _ hp.2, S.left_inv _ hp.1]
  have hAn : AnalyticOnNhd ℂ Φ D_t := fun p hp => (S.analytic _ hp.2).comp (hanT _ hp.1)
  have hAnInv : AnalyticOnNhd ℂ ΦInv D_s := fun p hp => (T.analytic _ hp.2).comp (hanS _ hp.1)
  have hL := chosen_liouville_comp hanT S.analytic hLT (chosen_liouville_inverse S hanS hLS)
  have hLInv := chosen_liouville_comp hanS T.analytic hLS (chosen_liouville_inverse T hanT hLT)
  have hHom : ∀ p ∈ D_t, ∀ c : ℂ, c ≠ 0 → Φ (p.1, c • p.2) = ((Φ p).1, c • (Φ p).2) := by
    intro p hp c hc
    change S.inv (phiT (p.1, c • p.2)) = _
    rw [hhomT p hp.1 c hc]
    exact S.homogeneous _ hp.2 c hc
  have hAxis : ∀ q ∈ Vt ∩ Vs, lam q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      h1ChosenStraighteningAxisV1 q t ∈ D_t ∧
      Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 q (lam q * t) := by
    intro q hq
    let p0 := h1ChosenStraighteningAxisV1 q 1
    have hps := chosen_axis_mem hq.2 hrs hrθs one_ne_zero
    have hpt := chosen_axis_mem hq.1 hrt hrθt one_ne_zero
    obtain ⟨uS, huS, hYS⟩ := haxisS p0 hps
    obtain ⟨uT, huT, hYT⟩ := haxisT p0 hpt
    let u := uT / uS
    have hu := div_ne_zero huT huS
    have heq (t : ℂ) (ht : t ≠ 0) : phiT (h1ChosenStraighteningAxisV1 q t) =
        phiS (h1ChosenStraighteningAxisV1 q (u * t)) := by
      have hmul : t * uT = (u * t) * uS := by
        dsimp [u]
        field_simp [huS]
      rw [← chosen_axis_scale q t, ← chosen_axis_scale q (u * t),
        hhomT _ hpt.1 t ht, hhomS _ hps.1 _ (mul_ne_zero hu ht), hYT, hYS,
        chosen_contact_scale, chosen_contact_scale, hmul]
    have hFor (t : ℂ) (ht : t ≠ 0) : h1ChosenStraighteningAxisV1 q t ∈ D_t ∧
        Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 q (u * t) := by
      have hs := (chosen_axis_mem hq.2 hrs hrθs (mul_ne_zero hu ht)).1
      refine ⟨⟨(chosen_axis_mem hq.1 hrt hrθt ht).1, ?_⟩, ?_⟩
      · change phiT (h1ChosenStraighteningAxisV1 q t) ∈ S.U
        rw [heq t ht]
        exact S.into_U hs
      · change S.inv (phiT (h1ChosenStraighteningAxisV1 q t)) = _
        rw [heq t ht, S.left_inv _ hs]
    have hLam : lam q = u := by
      change (Φ (h1ChosenStraighteningAxisV1 q 1)).2 0 = u
      rw [(hFor 1 one_ne_zero).2]
      simp [h1ChosenStraighteningAxisV1]
    rw [hLam]
    exact ⟨hu, hFor⟩
  refine ⟨hOs, hOt, hCs, hCt, hMap, hMapInv, hLeft, hRight, hAn, hAnInv, hL, hLInv, hHom, ?_, hAxis, ?_⟩
  swap
  · exact fun q hq => chosen_small_tube hOt hCt (hVt_open.inter hVs_open) hq
      ((hAxis q hq).2 1 one_ne_zero).1
  intro q hq
  let p0 : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  change AnalyticAt ℂ (fun v => p0 (Φ (h1ChosenStraighteningAxisV1 v 1))) q
  have hcomp : AnalyticAt ℂ (fun z : H3ModQ => Φ (h1ChosenStraighteningAxisV1 z 1)) q :=
    (hAn _ ((hAxis q hq).2 1 one_ne_zero).1).comp
      (f := fun z : H3ModQ => h1ChosenStraighteningAxisV1 z 1) (chosen_axis_analytic q)
  exact (p0.analyticAt (Φ (h1ChosenStraighteningAxisV1 q 1))).comp
    (f := fun z : H3ModQ => Φ (h1ChosenStraighteningAxisV1 z 1)) hcomp

end ProjectiveTwistorEinsteinGerms.Cards

end
