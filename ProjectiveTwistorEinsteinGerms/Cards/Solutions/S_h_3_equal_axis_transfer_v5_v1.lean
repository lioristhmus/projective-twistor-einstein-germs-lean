module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_equal_axis_transfer_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_v1
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Convex.Basic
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
open scoped BigOperators Topology Matrix

/- The phase calculation follows the H.1 chosen-straightening proof,
now also for an operator coordinate with no associated module map. -/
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

private theorem s6Family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : h2FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    h2FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩
private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

private theorem monoSheaf {U V U' V' : Set F1PhasePt} {st : F1ZSym → F1ZSym}
    {f : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap U V st f)
    (hU : U' ⊆ U) (hV : V' ⊆ V) : f1IsSheafLocalOpMap U' V' st f := by
  intro W Z hWo hWc hWU hZo hZc hZV hMap
  exact h W Z hWo hWc (hWU.trans hU) hZo hZc (hZV.trans hV) hMap

private theorem fixed_family_map {U V : Set F1PhasePt} {st : F1ZSym → F1ZSym}
    {f : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap U V st f)
    (A B : Set F1PhasePt) (m : ℤ) (P : (Fin 0 → ℂ) → F1ZSym)
    (hAo : IsOpen A) (hAc : f1IsConic A) (hAU : A ⊆ U)
    (hBo : IsOpen B) (hBc : f1IsConic B) (hBV : B ⊆ V)
    (hm : ∀ μ ∈ (univ : Set (Fin 0 → ℂ)), MapsTo f B A)
    (hP : h2FamilyIsAnalytic m univ A P) :
    h2FamilyIsAnalytic m univ B (fun μ => st (P μ)) := by
  have hpEq : P = fun _ => P 0 := funext fun μ => congrArg P (Subsingleton.elim μ 0)
  have hp : f1ZIsAnalytic m A (P 0) := s6Family_eval hP (mem_univ 0)
  have hLoc := h A B hAo hAc hAU hBo hBc hBV (hm 0 (mem_univ 0))
  have hSt := (hLoc.2.2.2.2.1 m (P 0) hp).1
  rw [hpEq]
  exact s6Family_const isOpen_univ hSt

private theorem narrow {D : Set F1PhasePt} (ho : IsOpen D) (hc : f1IsConic D)
    {f : F1PhasePt → F1PhasePt} (ha : AnalyticOnNhd ℂ f D)
    (hh : ∀ p ∈ D, ∀ c : ℂ, c ≠ 0 → f (p.1,c • p.2) = ((f p).1,c • (f p).2))
    {V : Set H3ModQ} (hV : IsOpen V) {q : H3ModQ} (hq : q ∈ V)
    (hd : h1ChosenStraighteningAxisV1 q 1 ∈ D) {r : ℝ} (_hr : 0 < r)
    (hf : f (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube V r r) :
    ∃ s > 0, Metric.ball q s ⊆ V ∧ ∀ p ∈ h3Tube (Metric.ball q s) s s,
      p ∈ D ∧ f p ∈ h3Tube V r r := by
  let B := D ∩ f ⁻¹' h3Tube V r r
  have hB : IsOpen B := ha.continuousOn.isOpen_inter_preimage ho (chosen_isOpen_h3Tube hV _ _)
  have hBc : f1IsConic B := by
    intro z hz c hcz
    refine ⟨hc z hz.1 c hcz,?_⟩
    change f (z.1,c • z.2) ∈ h3Tube V r r
    rw [hh z hz.1 c hcz]
    exact chosen_isConic_h3Tube _ _ _ _ hz.2 c hcz
  exact chosen_small_tube hB hBc hV hq ⟨hd,hf⟩

private theorem id_det (q : H3ModQ) :
    (1 : ℂ) ^ 2 =
      (fderiv ℂ (fun w : H3ModQ => w 0) q ![1,0] * fderiv ℂ (fun w : H3ModQ => w 1) q ![0,1] -
       fderiv ℂ (fun w : H3ModQ => w 0) q ![0,1] * fderiv ℂ (fun w : H3ModQ => w 1) q ![1,0]) := by
  have pr (i : Fin 2) : fderiv ℂ (fun w : H3ModQ => w i) q =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).fderiv
  simp [pr]

theorem S_h_3_equal_axis_transfer_v5_v1
    (hOp : T_h_1_chosen_straightening_operator_v1)
    (hB2 : T_h_4b2b_universal_intertwiner_v1) :
    T_h_3_equal_axis_transfer_v5 := by
  intro Vs Vt rs rθs rt rθt phiS phiT stS stT S T s t q0
    hVs_open hVt_open hq0 hrs hrθs hrt hrθt hanS hanT hLS hLT hhomS hhomT haxis
    Φ ΦInv ψ ψInv
  let D_s := h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U
  let D_t := h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U
  let lam := fun q => (Φ (h1ChosenStraighteningAxisV1 q 1)).2 0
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
    obtain ⟨y,uS,uT,huS,huT,hYS,hYT⟩ := haxis q hq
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
  have hLam : AnalyticOnNhd ℂ lam (Vt ∩ Vs) := by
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
  have hHomInv : ∀ z ∈ D_s, ∀ c : ℂ, c ≠ 0 →
      ΦInv (z.1,c • z.2) = ((ΦInv z).1,c • (ΦInv z).2) := by
    intro z hz c hc
    change T.inv (phiS (z.1,c • z.2)) = _
    rw [hhomS z hz.1 c hc]
    exact T.homogeneous _ hz.2 c hc
  have hAxInv (q : H3ModQ) (hq : q ∈ Vt ∩ Vs) :
      h1ChosenStraighteningAxisV1 q 1 ∈ D_s ∧
      ΦInv (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q (lam q)⁻¹ := by
    obtain ⟨h0,h⟩ := hAxis q hq
    obtain ⟨ht,he⟩ := h _ (inv_ne_zero h0)
    rw [mul_inv_cancel₀ h0] at he
    rw [← he]
    exact ⟨hMap ht,hLeft _ ht⟩
  have hVo := hVt_open.inter hVs_open
  obtain ⟨rS,hrS,hsA,hST⟩ := chosen_small_tube hOs hCs hVo hq0 (hAxInv q0 hq0).1
  let VS := Metric.ball q0 rS
  let TS := h3Tube VS rS rS
  have hT0 := (hAxis q0 hq0).2 1 one_ne_zero
  have hIn : Φ (h1ChosenStraighteningAxisV1 q0 1) ∈ TS := by
    rw [hT0.2]
    exact (chosen_axis_mem (Metric.mem_ball_self hrS) hrS hrS
      (mul_ne_zero (hAxis q0 hq0).1 one_ne_zero)).1
  obtain ⟨rT,hrT,htS,hTT⟩ := narrow hOt hCt hAn hHom Metric.isOpen_ball
    (Metric.mem_ball_self hrS) hT0.1 hrS hIn
  let VT := Metric.ball q0 rT
  let TT := h3Tube VT rT rT
  have htC := htS.trans hsA
  obtain ⟨hPsi,hPsiInv,hPsInv⟩ := hOp S T s t
  have hPsiL := monoSheaf hPsi hST (fun _ h => (hTT _ h).1)
  have hPsiIL := monoSheaf hPsiInv (fun _ h => (hTT _ h).1) hST
  let E := Fin 0 → ℂ
  have constant_analytic {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
      [NormedAddCommGroup B] [NormedSpace ℂ B] {f : A → B} {D : Set A}
      (h : AnalyticOnNhd ℂ f D) : AnalyticOnNhd ℂ (fun p : E × A => f p.2) (univ ×ˢ D) := by
    intro p hp
    exact (h _ hp.2).comp (analyticAt_snd : AnalyticAt ℂ (Prod.snd : E × A → A) p)
  have hInvPair (Us Ut : Set F1PhasePt) (hUso : IsOpen Us) (hUsc : f1IsConic Us)
      (hUs : Us ⊆ TS) (hUto : IsOpen Ut) (hUtc : f1IsConic Ut) (hUt : Ut ⊆ TT)
      (hf : MapsTo Φ Ut Us) (hg : MapsTo ΦInv Us Ut) :=
    hPsInv Us Ut hUso hUsc (hUs.trans hST) hUto hUtc (fun _ h => (hTT _ (hUt h)).1) hf hg
  have hClass : ∀ μ ∈ (univ : Set E), MapsTo Φ TT TS ∧
      (∀ p ∈ TT, ΦInv (Φ p) = p) ∧
      (∀ p ∈ TT, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2)) ∧
      h1ChosenStraighteningLiouvilleV1 Φ TT ∧
      ∀ q ∈ VT, ∀ u : ℂ, u ≠ 0 → Φ (h1ChosenStraighteningAxisV1 q u) =
        h1ChosenStraighteningAxisV1 q (lam q * u) := by
    intro _ _
    exact ⟨fun p hp => (hTT p hp).2,fun p hp => hLeft p (hTT p hp).1,
      fun p hp => hHom p (hTT p hp).1,fun p hp => hL p (hTT p hp).1,
      fun q hq u hu => ((hAxis q (htC hq)).2 u hu).2⟩
  have hχ : AnalyticOnNhd ℂ (fun x : H3ModQ => x) VT := fun _ _ => analyticAt_id
  have hχ' : AnalyticOnNhd ℂ (fun x : H3ModQ => x) VS := fun _ _ => analyticAt_id
  have hJ : AnalyticOnNhd ℂ (fun _ : H3ModQ => (1:ℂ)) VT := fun _ _ => analyticAt_const
  obtain ⟨Ω,VT',VS',zT,θT,Tau,TauInv,_,h0Ω,_,hVT',_,h0T',hVT'VT,hVS',_,_,hVS'VS,
    hzT,hzTT,hθT,hθTT,hAngle,_,hTau,_⟩ := hB2 E univ 0 VS VT q0 rS rS rT rT
    (fun _ => Φ) (fun _ => ΦInv) (fun _ x => x) (fun _ x => x)
    (fun _ => lam) (fun _ _ => 1)
    (fun _ => ψ) (fun _ => ψInv) isOpen_univ (mem_univ 0)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hrT) hrS hrS hrT hrT
    (constant_analytic (hAn.mono (fun p hp => (hTT p hp).1))) (constant_analytic (hAnInv.mono hST))
    (constant_analytic hχ) (constant_analytic hχ')
    (constant_analytic (hLam.mono htC)) (constant_analytic hJ)
    (fun _ _ q hq => ⟨htS hq,rfl,(hAxis q (htC hq)).1,one_ne_zero,id_det q⟩)
    hClass (fun _ _ => hPsiL) (fun _ _ => hPsiIL) (fun _ _ => hInvPair)
    (fixed_family_map hPsiL) (fun A B m P ho hc hs jo jc ht hmap =>
      fixed_family_map hPsiIL B A m P jo jc ht ho hc hs hmap)
  obtain ⟨hLead,hSemi,hSemiInv,hBoth⟩ := hTau 0 h0Ω
  let e := min (min rs rθs) (min (min rt rθt) (min rS (min zT θT)))
  have he : 0 < e := lt_min (lt_min hrs hrθs) (lt_min (lt_min hrt hrθt)
    (lt_min hrS (lt_min hzT hθT)))
  have heS : e ≤ min rs rθs := min_le_left _ _
  have heT : e ≤ min rt rθt := le_trans (min_le_right _ _) (min_le_left _ _)
  have heW : e ≤ min rS (min zT θT) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨VT',e,Tau 0,TauInv 0,hVT',h0T',hVT'VT.trans htC,he,
    heS.trans (min_le_left _ _),heS.trans (min_le_right _ _),
    heT.trans (min_le_left _ _),heT.trans (min_le_right _ _),hLead,?_⟩
  intro W hW hWV
  have hWS : W ⊆ VS' := fun _ h => hAngle 0 h0Ω (hWV h)
  have hId := hBoth W W hW hWS hW hWV (fun _ h => h) (fun _ h => h)
  refine ⟨fun d v hv => ⟨hId.1 d v hv,hId.2 d v hv⟩,?_⟩
  intro q hq r hr hre
  have hq' := htC (hVT'VT (hWV hq))
  obtain ⟨hn,hqax⟩ := hAxis q hq'
  have hh1 : Φ (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube W r r := by
    rw [(hqax 1 one_ne_zero).2]
    exact (chosen_axis_mem hq hr hr (mul_ne_zero hn one_ne_zero)).1
  have hh2 : ΦInv (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube W r r := by
    rw [(hAxInv q hq').2]
    exact (chosen_axis_mem hq hr hr (inv_ne_zero hn)).1
  obtain ⟨s1,h1,hB1,hm1⟩ := narrow hOt hCt hAn hHom hW hq (hqax 1 one_ne_zero).1 hr hh1
  obtain ⟨s2,h2,hB2',hm2⟩ := narrow hOs hCs hAnInv hHomInv hW hq (hAxInv q hq').1 hr hh2
  let δ := min r (min s1 s2)
  have hd : 0 < δ := lt_min hr (lt_min h1 h2)
  have hdr : δ ≤ r := min_le_left _ _
  have hd1 : δ ≤ s1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd2 : δ ≤ s2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let B := Metric.ball q δ
  have hBW : B ⊆ W := (Metric.ball_subset_ball hd1).trans hB1
  have hmp : MapsTo Φ (h3Tube B δ δ) (h3Tube W r r) :=
    fun _ h => (hm1 _ (monoTube (Metric.ball_subset_ball hd1) hd1 hd1 h)).2
  have hmi : MapsTo ΦInv (h3Tube B δ δ) (h3Tube W r r) :=
    fun _ h => (hm2 _ (monoTube (Metric.ball_subset_ball hd2) hd2 hd2 h)).2
  have hrS' := hre.trans (heW.trans (min_le_left _ _))
  have hrt' := hre.trans (heW.trans (min_le_right _ _))
  have hz := hrt'.trans (min_le_left _ _)
  have hθ := hrt'.trans (min_le_right _ _)
  exact ⟨δ,hd,hdr,hBW,hmp,hmi,
    hSemi W B r r δ δ hW hWS Metric.isOpen_ball (hBW.trans hWV)
      hr hrS' hr hrS' hd (hdr.trans hz) hd (hdr.trans hθ) (fun _ h => hBW h) hmp,
    hSemiInv B W δ δ r r Metric.isOpen_ball (hBW.trans hWS) hW hWV
      hd (hdr.trans hrS') hd (hdr.trans hrS') hr hz hr hθ (fun _ h => hBW h) hmi⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
