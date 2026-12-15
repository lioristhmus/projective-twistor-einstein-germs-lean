module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_locality_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_axis_change_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped BigOperators Topology Matrix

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

private theorem h4c2_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4c2_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2
      right_inv := h4c2_p9ToH2_h2ToP9
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private theorem h4c2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4c2_an_fst (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_pair_fst (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd 1 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd 2 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst 2 q

private lemma h4c2_analyticAt_c2p (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 3 p)

private theorem h4c2c_phase_lift_analytic_at
    {A : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt} (hq0 : q ∈ f1ConicSector)
    (hA : AnalyticAt ℂ A (f1PhaseToContact q)) (hc : AnalyticAt ℂ c (f1PhaseToContact q))
    (hc0 : c (f1PhaseToContact q) ≠ 0) : AnalyticAt ℂ (f1ContactSymplect A c) q := by
  have hp2c_an := h4c2_analyticAt_f1PhaseToContact hq0
  have hA_an : AnalyticAt ℂ (A ∘ f1PhaseToContact) q :=
    hA.comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    ((hc.inv hc0).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (A (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p _
  exact hc2p_an.comp
    (f := fun p => (A (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk hA_an ht_an)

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

private def centralProjection (p : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact p)

private def centralSector (C : Set H2ContactPt) : Set F1PhasePt :=
  f1ConicSector ∩ centralProjection ⁻¹' C

private theorem centralSector_open {C : Set H2ContactPt} (hC : IsOpen C) :
    IsOpen (centralSector C) := by
  obtain ⟨L,hL,_⟩ := h4c2_p9ToH2_linear
  have hO : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine ContinuousOn.isOpen_inter_preimage ?_ hO hC
  intro p hp
  have h := (L.analyticAt (f1PhaseToContact p)).comp
    (f := f1PhaseToContact) (h4c2_analyticAt_f1PhaseToContact hp)
  have hE : (fun p => L (f1PhaseToContact p)) = centralProjection := funext fun p => hL _
  rw [← hE]
  exact h.continuousAt.continuousWithinAt

private theorem centralSector_conic (C : Set H2ContactPt) : f1IsConic (centralSector C) := by
  intro p hp a ha
  refine ⟨mul_ne_zero ha hp.1,?_⟩
  change p9ToH2Pt (f1PhaseToContact (p.1,a • p.2)) ∈ C
  rw [h4c2_f1PhaseToContact_smul _ ha]
  exact hp.2

private theorem centralLift_analytic {C : Set H2ContactPt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hJ : AnalyticOnNhd ℂ J C) (hd : AnalyticOnNhd ℂ d C) (hn : ∀ x ∈ C, d x ≠ 0) :
    AnalyticOnNhd ℂ (h4CentralContactLiftV1 J d) (centralSector C) := by
  obtain ⟨L,hL,hLi⟩ := h4c2_p9ToH2_linear
  intro p hp
  let z := f1PhaseToContact p
  have hLz : L z ∈ C := by rw [hL]; exact hp.2
  have hA : AnalyticAt ℂ (h2ToP9Pt ∘ J ∘ p9ToH2Pt) z := by
    have h := (L.symm.analyticAt (J (L z))).comp
      (f := fun w => J (L w)) ((hJ _ hLz).comp (f := fun w => L w) (L.analyticAt z))
    have he : (L.symm ∘ (fun w => J (L w))) = h2ToP9Pt ∘ J ∘ p9ToH2Pt := by
      funext w
      simp only [Function.comp_apply,hL,hLi]
    rwa [← he]
  have hc : AnalyticAt ℂ (d ∘ p9ToH2Pt) z := by
    have h := (hd _ hLz).comp (f := fun w => L w) (L.analyticAt z)
    simpa only [hL,Function.comp_apply] using h
  exact h4c2c_phase_lift_analytic_at hp.1 hA hc (hn _ hp.2)

private theorem centralLift_map {C D : Set H2ContactPt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hJ : MapsTo J C D) (hd : ∀ x ∈ C, d x ≠ 0) :
    MapsTo (h4CentralContactLiftV1 J d) (centralSector C) (centralSector D) := by
  intro p hp
  have ht : (d (centralProjection p))⁻¹ * p.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero (hd _ hp.2)) hp.1
  refine ⟨ht,?_⟩
  change p9ToH2Pt (f1PhaseToContact (f1ContactToPhase (h2ToP9Pt (J (centralProjection p)))
    ((d (centralProjection p))⁻¹ * p.2 0))) ∈ D
  rw [h4c2_f1PhaseToContact_contactToPhase _ ht, h4c2_p9ToH2_h2ToP9]
  exact hJ hp.2

private theorem centralLift_liouville (hLio : T_9_7_contact_lift_liouville_v1)
    {C : Set H2ContactPt} {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hJ : AnalyticOnNhd ℂ J C) (hd : AnalyticOnNhd ℂ d C)
    (hContact : ∀ x ∈ C, d x ≠ 0 ∧ ∀ v,
      h2Alpha (J x) (fderiv ℂ J x v) = d x * h2Alpha x v) :
    h1ChosenStraighteningLiouvilleV1 (h4CentralContactLiftV1 J d) (centralSector C) := by
  obtain ⟨L,hL,hLi⟩ := h4c2_p9ToH2_linear
  intro p hp v
  let z := f1PhaseToContact p
  let A := h2ToP9Pt ∘ J ∘ p9ToH2Pt
  let c := d ∘ p9ToH2Pt
  have hJ' : HasFDerivAt (fun z => h2ToP9Pt (J (p9ToH2Pt z)))
      (L.symm.toContinuousLinearMap.comp ((fderiv ℂ J (p9ToH2Pt z)).comp L.toContinuousLinearMap)) z := by
    have hz : AnalyticAt ℂ J (p9ToH2Pt z) := hJ _ hp.2
    have hz' : HasFDerivAt J (fderiv ℂ J (p9ToH2Pt z)) (L z) := by
      rw [hL]
      exact hz.differentiableAt.hasFDerivAt
    have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hz'.comp z L.toContinuousLinearMap.hasFDerivAt)
    have he : (L.symm ∘ J ∘ L) = fun z => h2ToP9Pt (J (p9ToH2Pt z)) := by
      funext z
      simp only [Function.comp_apply,hL,hLi]
    change HasFDerivAt (L.symm ∘ J ∘ L) _ z at h
    rw [he] at h
    exact h
  have hOn := centralLift_analytic hJ hd (fun x hx => (hContact x hx).1) p hp
  refine hLio A c p hp.1 hJ'.differentiableAt hOn.differentiableAt (hContact _ hp.2).1 ?_ v
  intro w
  have hAlpha (x y : H2ContactPt) : k5AlphaCLM (h2ToP9Pt x) (h2ToP9Pt y) = h2Alpha x y := by
    simp [h2ToP9Pt,h2Alpha,k5AlphaCLM, smul_eq_mul]
  change k5AlphaCLM (h2ToP9Pt (J (p9ToH2Pt z)))
    (fderiv ℂ (fun z => h2ToP9Pt (J (p9ToH2Pt z))) z w) = d (p9ToH2Pt z) * k5AlphaCLM z w
  rw [hJ'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hL, hLi, hAlpha]
  have hw : k5AlphaCLM z w = h2Alpha (p9ToH2Pt z) (p9ToH2Pt w) := by
    simpa only [h4c2_h2ToP9_p9ToH2] using hAlpha (p9ToH2Pt z) (p9ToH2Pt w)
  rw [hw]
  exact (hContact _ hp.2).2 _

private theorem centralLift_homogeneous {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (p : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
    h4CentralContactLiftV1 J d (p.1,a • p.2) =
      ((h4CentralContactLiftV1 J d p).1,a • (h4CentralContactLiftV1 J d p).2) :=
  h4c2_f1ContactSymplect_smul _ _ p ha

private theorem matched_central_tube {ι : Type} {O : IndependentOperatorTuple ι}
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    {U X : Set F1PhasePt} (Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (hX : IsOpen X) (hXc : f1IsConic X)
    {V : Set H3ModQ} {r θ : ℝ} (hV : IsOpen V)
    (hT : h3Tube V r θ ⊆ U ∩ centralSector G.CNew) :
    ∃ (P : H1ChosenStraighteningPhaseInverseV1 V r θ (h4CentralContactLiftV1 G.J G.d))
      (K : H1ChosenStraighteningOperatorInverseV1 P Q.k),
      P.inv = h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹) ∧
      K.inv = Q.kInv ∧ P.U ⊆ X := by
  let j := h4CentralContactLiftV1 G.J G.d
  let jInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
  let T := h3Tube V r θ
  let Xgood := X ∩ centralSector G.COld
  let Y := Xgood ∩ jInv ⁻¹' T
  have hTo : IsOpen T := chosen_isOpen_h3Tube hV _ _
  have hTc : f1IsConic T := chosen_isConic_h3Tube _ _ _
  have hJAn := centralLift_analytic G.J_analytic G.d_analytic (fun x hx => (G.contact x hx).1)
  have hInvAn : AnalyticOnNhd ℂ jInv (centralSector G.COld) :=
    centralLift_analytic G.JInv_analytic (fun y hy =>
      ((G.d_analytic _ (G.JInv_maps hy)).comp (G.JInv_analytic _ hy)).inv
        (G.contact _ (G.JInv_maps hy)).1)
      (fun y hy => inv_ne_zero (G.contact _ (G.JInv_maps hy)).1)
  have hYo : IsOpen Y := (hInvAn.mono (inter_subset_right : Xgood ⊆ _)).continuousOn.isOpen_inter_preimage
    (hX.inter (centralSector_open G.contact_open_old)) hTo
  have hYc : f1IsConic Y := by
    intro p hp a ha
    refine ⟨⟨hXc _ hp.1.1 _ ha,centralSector_conic _ _ hp.1.2 _ ha⟩,?_⟩
    have hHom : jInv (p.1,a • p.2) =
        ((jInv p).1,a • (jInv p).2) :=
      centralLift_homogeneous (J := G.JInv) (d := fun y => (G.d (G.JInv y))⁻¹) p a ha
    change jInv (p.1,a • p.2) ∈ T
    rw [hHom]
    exact hTc _ hp.2 _ ha
  have hInto : MapsTo j T Y := by
    intro p hp
    have hpU := (hT hp).1
    refine ⟨⟨Q.forward_maps hpU,
      centralLift_map G.J_maps (fun x hx => (G.contact x hx).1) (hT hp).2⟩,?_⟩
    change jInv (j p) ∈ T
    have hh : jInv (j p) = p := Q.left_phase hpU
    rwa [hh]
  let P : H1ChosenStraighteningPhaseInverseV1 V r θ j :=
    { U := Y
      inv := jInv
      open_U := hYo
      conic_U := hYc
      analytic := hInvAn.mono (fun _ h => h.1.2)
      into_U := hInto
      into_tube := fun _ h => h.2
      left_inv := fun _ h => Q.left_phase (hT h).1
      right_inv := fun _ h => Q.right_phase h.1.1
      homogeneous := fun p _ a ha => centralLift_homogeneous p a ha }
  refine ⟨P, { inv := Q.kInv, forward := ?_, backward := ?_, left_inv := ?_, right_inv := ?_ },
    rfl, rfl, fun _ h => h.1.1⟩
  · intro A B hAo hAc hA hBo hBc hB hM
    exact Q.forward A B hAo hAc (fun _ hp => (hA hp).1.1) hBo hBc (fun _ hp => (hT (hB hp)).1) hM
  · intro A B hAo hAc hA hBo hBc hB hM
    exact Q.inverse A B hAo hAc (fun _ hp => (hT (hA hp)).1) hBo hBc (fun _ hp => (hB hp).1.1) hM
  · intro A hAo hAc hA m a ha
    let B := T ∩ j ⁻¹' A
    have hBo : IsOpen B := (hJAn.mono (fun _ h => (hT h).2)).continuousOn.isOpen_inter_preimage hTo hAo
    have hBc : f1IsConic B := by
      intro p hp c hc
      refine ⟨hTc _ hp.1 _ hc,?_⟩
      have hHom : j (p.1,c • p.2) =
          ((j p).1,c • (j p).2) :=
        centralLift_homogeneous (J := G.J) (d := G.d) p c hc
      change j (p.1,c • p.2) ∈ A
      rw [hHom]
      exact hAc _ hp.2 _ hc
    refine Q.right_op B A hBo hBc (fun _ hp => (hT hp.1).1) hAo hAc
      (fun _ hp => (hA hp).1.1) (fun _ hp => hp.2) ?_ m a ha
    intro p hp
    refine ⟨(hA hp).2,?_⟩
    change j (jInv p) ∈ A
    have hh : j (jInv p) = p := Q.right_phase (hA hp).1.1
    rwa [hh]
  · intro B hBo hBc hB m b hb
    let A := Y ∩ jInv ⁻¹' B
    have hAo : IsOpen A := P.analytic.continuousOn.isOpen_inter_preimage hYo hBo
    have hAc : f1IsConic A := by
      intro p hp c hc
      refine ⟨hYc _ hp.1 _ hc,?_⟩
      have hHom : jInv (p.1,c • p.2) =
          ((jInv p).1,c • (jInv p).2) :=
        centralLift_homogeneous (J := G.JInv) (d := fun y => (G.d (G.JInv y))⁻¹) p c hc
      change jInv (p.1,c • p.2) ∈ B
      rw [hHom]
      exact hBc _ hp.2 _ hc
    refine Q.left_op B A hBo hBc (fun _ hp => (hT (hB hp)).1) hAo hAc
      (fun _ hp => hp.1.1.1) ?_ (fun _ hp => hp.2) m b hb
    intro p hp
    refine ⟨hInto (hB hp),?_⟩
    change jInv (j p) ∈ B
    have hh : jInv (j p) = p := Q.left_phase (hT (hB hp)).1
    rwa [hh]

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

private theorem vector_eta (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z :=
  funext fun k => by fin_cases k <;> rfl

private theorem initial_mod_analytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩


private theorem h4c2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private theorem h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private lemma h4c2_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ZOne, h4c2_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    refine ⟨analyticOnNhd_const, fun q _ c hc => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr]
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    have hEq : f1ToDrop 0 f1ZOne r q.1 q.2 = if r = 0 then (1 : ℂ) else 0 := by
      simp [f1ZOne, h4c2_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity



private theorem initial_symbol_analytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)


private theorem opMod_add_analytic_on_initial_cone {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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


private theorem opMod_smul_analytic_on_initial_cone {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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


private def initialCone (V : Set H3ModQ) : Set ((ℂ × ℂ) × ℂ) :=
  {p | (![p.1.1,p.1.2] : H3ModQ) ∈ V ∧ p.2 ≠ 0}

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ initialCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ initialCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem initial_cyclic (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG1 : T_g_1_local_model_v1) {V : Set H3ModQ} {r θ : ℝ}
    (hV : IsOpen V) (hr : 0 < r) (hθ : 0 < θ) {u : OpModSec}
    (hu : opModIsAnalytic 0 (initialCone V) u) :
    ∃ P, f1ZIsAnalytic 0 (h3Tube V r θ) P ∧
      opModIsAnalytic 0 (initialCone V) opModGen0 ∧
      opModEqOn (initialCone V) (h4GermStdModAct P opModGen0) u := by
  let W := initialCone V
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hGen := h4c2_opModGen0_analytic hWo (initial_cone_hom V)
  have hWs_h3 : opModToH3Set W = g1ConeDom V := by
    ext ⟨w,t⟩
    simp [opModToH3Set,W,initialCone,g1ConeDom,vector_eta]
  let form := opModToH3Form 0 u
  have hform : g1ModIsAnalytic 0 (g1ConeDom V) form := by
    rw [← hWs_h3]
    exact hu.2
  let P := g1FormToSym 0 form
  have hdiv := hG1.2.2.1 V r θ 0 f1ZOne hV hr hθ
    (h4c2_f1ZOne_analytic (chosen_isOpen_h3Tube hV _ _) (chosen_isConic_h3Tube _ _ _))
  obtain ⟨hP,hPga⟩ := hdiv.2.2.2.2.2.2.1 form hform
  have hAct : opModEqOn W (opStdModAct 0 0 P opModGen0) u := by
    intro k x hx
    by_cases hk : k ≤ 0
    · have hxG : ((![x.1.1, x.1.2] : G1Q), x.2) ∈ g1ConeDom V := ⟨hx.1, hx.2⟩
      have hgen : opModToH3Form 0 opModGen0 = g1ModGen := by
        funext r w t
        by_cases hr : r = 0
        · subst hr; simp [opModToH3Form, opModGen0, g1ModGen]
        · simp [opModToH3Form, opModGen0, g1ModGen, hr]
      simp only [opStdModAct, opModOfH3Form, zero_add, hk, ↓reduceIte,h4c2_h3Act_eq_g1Act,hgen]
      rw [hPga (0-k).toNat ((![x.1.1,x.1.2] : G1Q),x.2) hxG]
      have hidx : (0 : ℤ) - ((0-k).toNat : ℤ) = k := by omega
      change u ((0 : ℤ) - ((0-k).toNat : ℤ)) x.1 x.2 = u k x.1 x.2
      rw [hidx]
    · simp only [opStdModAct,opModOfH3Form,zero_add,hk,↓reduceIte]
      exact (hu.1 k (by omega) x hx).symm
  have hStd := hB2a.1.2.2 V r θ W 0 0 P opModGen0 hV hr hθ hWo
    (fun _ hx => ⟨hx.2,hx.1⟩) hP hGen
  exact ⟨P,hP,hGen,fun k p hp => (hStd k p hp).trans (hAct k p hp)⟩

set_option maxHeartbeats 1600000 in
theorem S_h_4c2c_initial_actual_sky_module_locality_v1_point_v4_v1
    (hAxis : T_h_4c2c_initial_actual_sky_axis_change_v1_point_v4)
    (hOp : T_h_1_chosen_straightening_operator_v1)
    (hB2 : T_h_4b2b_universal_intertwiner_v1)
    (hLio : T_9_7_contact_lift_liouville_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG1 : T_g_1_local_model_v1) :
    T_h_4c2c_initial_actual_sky_module_locality_v1_point_v4 := by
  intro ι Lam O hO x₀ hLocal β u₀ i G U X Q hU hUc hX hXc hCenter hn₁ hn₂ σ q₀ χ χInv j J
    V rZ rTh s straight iso isoInv hS
  obtain ⟨V',ρZ,ρTh,P_s,K_s,r,hV',_,hV'V,hρZ,hρTh,hZ,hΘ,hr,_,hPO,hDom,
    _,hχ,hχInv,_,_,hω,hJ,hChiSq,hAxisRead⟩ :=
      hAxis ι Lam O hO x₀ hLocal β u₀ i G U X Q hU hUc hCenter hn₁ hn₂ V rZ rTh s straight iso isoInv hS
  let C := Metric.ball (0 : H3ModQ) r
  let omega := fun q => (G.d (0,q,0) * (s (h1ChosenStraighteningAxisV1 (χ q) 1)).2 0)⁻¹
  have h0 : (0 : H3ModQ) ∈ C := Metric.mem_ball_self hr
  have hqCtr : h1ChosenStraighteningAxisV1 0 1 ∈ centralSector G.CNew := by
    refine ⟨one_ne_zero,?_⟩
    have hz : centralProjection (h1ChosenStraighteningAxisV1 (0 : H3ModQ) 1) = 0 := by
      refine Prod.ext rfl (Prod.ext (funext ?_) (funext ?_))
      · intro k; fin_cases k <;> rfl
      · intro k; fin_cases k <;> simp [centralProjection,p9ToH2Pt,f1PhaseToContact,h1ChosenStraighteningAxisV1]
    change centralProjection (h1ChosenStraighteningAxisV1 0 1) ∈ G.CNew
    rw [hz]
    exact G.contact_center_new
  obtain ⟨rC,hRC,hCsub,hCT⟩ := chosen_small_tube
    (hU.inter (centralSector_open G.contact_open_new))
    (fun p hp c hc => ⟨hUc p hp.1 c hc,centralSector_conic _ p hp.2 c hc⟩)
    Metric.isOpen_ball h0 ⟨hCenter,hqCtr⟩
  let C' := Metric.ball (0 : H3ModQ) rC
  obtain ⟨P_t,K_t,hPt,hKt,hPX⟩ := matched_central_tube G Q hX hXc Metric.isOpen_ball hCT
  let D_s := h3Tube V' ρZ ρTh ∩ s ⁻¹' P_t.U
  let D_t := h3Tube C' rC rC ∩ j ⁻¹' P_s.U
  let Φ := P_s.inv ∘ j
  let ΦInv := P_t.inv ∘ s
  let ψ := Q.k ∘ K_s.inv
  let ψInv := straight ∘ K_t.inv
  have hSSub := monoTube hV'V hρZ hρTh
  have hsa : AnalyticOnNhd ℂ s (h3Tube V' ρZ ρTh) := hS.2.2.2.2.2.2.1.mono hSSub
  have hja : AnalyticOnNhd ℂ j (h3Tube C' rC rC) :=
    (centralLift_analytic G.J_analytic G.d_analytic (fun y hy => (G.contact y hy).1)).mono (fun _ hp => (hCT hp).2)
  have hSh (p : F1PhasePt) (hp : p ∈ h3Tube V' ρZ ρTh) (a : ℂ) (ha : a ≠ 0) :
      s (p.1,a • p.2) = ((s p).1,a • (s p).2) :=
    hS.2.2.2.2.2.2.2.2.1 p (hSSub hp) a ha
  have hDsO : IsOpen D_s := hsa.continuousOn.isOpen_inter_preimage
    (chosen_isOpen_h3Tube hV' _ _) P_t.open_U
  have hDtO : IsOpen D_t := hja.continuousOn.isOpen_inter_preimage
    (chosen_isOpen_h3Tube Metric.isOpen_ball _ _) P_s.open_U
  have hDsC : f1IsConic D_s := by
    intro p hp a ha
    refine ⟨chosen_isConic_h3Tube _ _ _ p hp.1 a ha,?_⟩
    change s (p.1,a • p.2) ∈ P_t.U
    rw [hSh _ hp.1 _ ha]
    exact P_t.conic_U _ hp.2 _ ha
  have hDtC : f1IsConic D_t := by
    intro p hp a ha
    refine ⟨chosen_isConic_h3Tube _ _ _ p hp.1 a ha,?_⟩
    have hHom : j (p.1,a • p.2) =
        ((j p).1,a • (j p).2) :=
      centralLift_homogeneous (J := G.J) (d := G.d) p a ha
    change j (p.1,a • p.2) ∈ P_s.U
    rw [hHom]
    exact P_s.conic_U _ hp.2 _ ha
  have hΦa : AnalyticOnNhd ℂ Φ D_t := fun p hp => (P_s.analytic _ hp.2).comp (hja _ hp.1)
  have hΦIa : AnalyticOnNhd ℂ ΦInv D_s := fun p hp => (P_t.analytic _ hp.2).comp (hsa _ hp.1)
  have hΦL : h1ChosenStraighteningLiouvilleV1 Φ D_t :=
    chosen_liouville_comp hja P_s.analytic
      (fun p hp => centralLift_liouville hLio G.J_analytic G.d_analytic G.contact p (hCT hp).2)
      (chosen_liouville_inverse P_s hsa (fun p hp => hS.2.2.2.2.2.2.2.2.2.1 p (hSSub hp)))
  have hΦH (p : F1PhasePt) (hp : p ∈ D_t) (a : ℂ) (ha : a ≠ 0) :
      Φ (p.1,a • p.2) = ((Φ p).1,a • (Φ p).2) := by
    dsimp only [Φ,Function.comp_apply]
    have hHom : j (p.1,a • p.2) = ((j p).1,a • (j p).2) :=
      centralLift_homogeneous (J := G.J) (d := G.d) p a ha
    rw [hHom,P_s.homogeneous _ hp.2 _ ha]
  have hΦInvΦ : LeftInvOn ΦInv Φ D_t := by
    intro p hp
    dsimp only [Φ,ΦInv,Function.comp_apply]
    rw [P_s.right_inv _ hp.2,P_t.left_inv _ hp.1]
  obtain ⟨hPsi,hPsiInv,hPsInv⟩ := hOp P_s P_t K_s K_t
  have hAxisΦ (q : H3ModQ) (hq : q ∈ C) (t : ℂ) (ht : t ≠ 0) :
      Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 (χ q) (omega q*t) :=
    (hAxisRead q hq t ht).2.2.2.2.1
  have hAxisAngle (q : H3ModQ) (hq : q ∈ C) : χInv (χ q) = q := (hChiSq q hq).2.1
  have baseAxis (q : H3ModQ) (t : ℂ) : h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q := vector_eta q
  have hCtrT : h1ChosenStraighteningAxisV1 0 1 ∈ D_t :=
    ⟨(chosen_axis_mem (Metric.mem_ball_self hRC) hRC hRC one_ne_zero).1,
      (hAxisRead 0 h0 1 one_ne_zero).2.2.1.2⟩
  have hOldCtr : h1ChosenStraighteningAxisV1 (χ 0) (omega 0 * 1) ∈ D_s := by
    obtain ⟨_,hb,_,hsb,_,_⟩ := hAxisRead 0 h0 1 one_ne_zero
    refine ⟨hb,?_⟩
    change s (h1ChosenStraighteningAxisV1 (χ 0) (omega 0 * 1)) ∈ P_t.U
    rw [hsb]
    exact P_t.into_U hCtrT.1
  have hOldCtr1 : h1ChosenStraighteningAxisV1 (χ 0) 1 ∈ D_s := by
    have hn := (hChiSq 0 h0).2.2.1
    have H := hDsC _ hOldCtr (omega 0)⁻¹ (inv_ne_zero hn)
    have scaleEq : (h1ChosenStraighteningAxisV1 (χ 0) (omega 0 * 1)).2 =
        (omega 0) • (h1ChosenStraighteningAxisV1 (χ 0) 1).2 := by
      rw [mul_one]
      exact (congrArg Prod.snd (chosen_axis_scale (χ 0) (omega 0))).symm
    change ((h1ChosenStraighteningAxisV1 (χ 0) 1).1,
      (omega 0)⁻¹ • (h1ChosenStraighteningAxisV1 (χ 0) (omega 0 * 1)).2) ∈ D_s at H
    rwa [scaleEq,smul_smul,inv_mul_cancel₀ hn,one_smul] at H
  let V_a := {w : H3ModQ | AnalyticAt ℂ χInv w}
  have hVa : IsOpen V_a := isOpen_iff_mem_nhds.mpr fun w hw => hw.eventually_analyticAt
  have hχ0a : χ 0 ∈ V_a := hχInv _ ⟨0,h0,rfl⟩
  obtain ⟨rS,hrS,hsA,hST⟩ := chosen_small_tube hDsO hDsC hVa hχ0a hOldCtr1
  let VS := Metric.ball (χ 0) rS
  let TS := h3Tube VS rS rS
  let DOut := D_t ∩ Φ ⁻¹' TS
  have hDOutO : IsOpen DOut := hΦa.continuousOn.isOpen_inter_preimage hDtO
    (chosen_isOpen_h3Tube Metric.isOpen_ball _ _)
  have hDOutC : f1IsConic DOut := by
    intro p hp c hc
    refine ⟨hDtC p hp.1 c hc,?_⟩
    change Φ (p.1,c • p.2) ∈ TS
    rw [hΦH p hp.1 c hc]
    exact chosen_isConic_h3Tube _ _ _ _ hp.2 _ hc
  have hDOut0 : h1ChosenStraighteningAxisV1 0 1 ∈ DOut := by
    refine ⟨hCtrT,?_⟩
    change Φ (h1ChosenStraighteningAxisV1 0 1) ∈ TS
    rw [hAxisΦ 0 h0 1 one_ne_zero]
    exact (chosen_axis_mem (Metric.mem_ball_self hrS) hrS hrS
      (mul_ne_zero (hChiSq 0 h0).2.2.1 one_ne_zero)).1
  obtain ⟨rT,hrT,htC,hTT⟩ := chosen_small_tube hDOutO hDOutC Metric.isOpen_ball h0 hDOut0
  let VT := Metric.ball (0 : H3ModQ) rT
  let TT := h3Tube VT rT rT
  have hMap : MapsTo Φ TT TS := fun _ hp => (hTT hp).2
  have hMapAngle : MapsTo χ VT VS := by
    intro q hq
    have h := hMap (chosen_axis_mem hq hrT hrT one_ne_zero).1
    rw [hAxisΦ q (htC hq) 1 one_ne_zero] at h
    simpa only [baseAxis] using h.2.1
  have hΦInv' : ΦInv = h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹) ∘ s := congrArg (fun g : F1PhasePt → F1PhasePt => g ∘ s) hPt
  have hψInv' : ψInv = straight ∘ Q.kInv := congrArg (fun g : F1ZSym → F1ZSym => straight ∘ g) hKt
  have hPsiL := monoSheaf hPsi hST (fun _ h => (hTT h).1)
  have hPsiIL := monoSheaf hPsiInv (fun _ h => (hTT h).1) hST
  let E := Fin 0 → ℂ
  have constant_analytic {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
      [NormedAddCommGroup B] [NormedSpace ℂ B] {f : A → B} {D : Set A}
      (h : AnalyticOnNhd ℂ f D) : AnalyticOnNhd ℂ (fun p : E × A => f p.2) (univ ×ˢ D) := by
    intro p hp
    exact (h _ hp.2).comp (analyticAt_snd : AnalyticAt ℂ (Prod.snd : E × A → A) p)
  have hInvPair (Us Ut : Set F1PhasePt) (hUso : IsOpen Us) (hUsc : f1IsConic Us)
      (hUs : Us ⊆ TS) (hUto : IsOpen Ut) (hUtc : f1IsConic Ut) (hUt : Ut ⊆ TT)
      (hf : MapsTo Φ Ut Us) (hg : MapsTo ΦInv Us Ut) :=
    hPsInv Us Ut hUso hUsc (hUs.trans hST) hUto hUtc (fun _ h => (hTT (hUt h)).1) hf hg
  have hClass : ∀ μ ∈ (univ : Set E), MapsTo Φ TT TS ∧
      (∀ p ∈ TT, ΦInv (Φ p) = p) ∧
      (∀ p ∈ TT, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2)) ∧
      h1ChosenStraighteningLiouvilleV1 Φ TT ∧
      ∀ q ∈ VT, ∀ t : ℂ, t ≠ 0 → Φ (h1ChosenStraighteningAxisV1 q t) =
        h1ChosenStraighteningAxisV1 (χ q) (omega q*t) := by
    intro _ _
    exact ⟨hMap,fun p hp => hΦInvΦ (hTT hp).1,
      fun p hp => hΦH p (hTT hp).1,
      fun p hp => hΦL p (hTT hp).1,
      fun q hq t ht => (hAxisRead q (htC hq) t ht).2.2.2.2.1⟩
  have hχSquare : ∀ μ ∈ (univ : Set E), ∀ q ∈ VT, χ q ∈ VS ∧ χInv (χ q) = q ∧ omega q ≠ 0 ∧
      J q ≠ 0 ∧ J q ^ 2 =
        (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
          fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0]) :=
    fun _ _ q hq => ⟨hMapAngle hq,(hChiSq q (htC hq)).2⟩
  obtain ⟨Ω,VT',VS',zT,θT,Tau,TauInv,_,h0Ω,_,hVT',_,h0T',hVT'VT,hVS',_,h0S',hVS'VS,
    hzT,hzTT,hθT,hθTT,hAngle,_,hTau,_⟩ := hB2 E univ 0 VS VT 0 rS rS rT rT
    (fun _ => Φ) (fun _ => ΦInv) (fun _ => χ) (fun _ => χInv) (fun _ => omega) (fun _ => J)
    (fun _ => ψ) (fun _ => ψInv) isOpen_univ (mem_univ 0)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hrT) hrS hrS hrT hrT
    (constant_analytic (hΦa.mono (fun _ h => (hTT h).1))) (constant_analytic (hΦIa.mono hST))
    (constant_analytic (hχ.mono htC)) (constant_analytic (fun _ hw => hsA hw))
    (constant_analytic (hω.mono htC)) (constant_analytic (hJ.mono htC))
    hχSquare hClass (fun _ _ => hPsiL) (fun _ _ => hPsiIL) (fun _ _ => hInvPair)
    (fixed_family_map hPsiL) (fun A B m P ho hc hs jo jc ht hmap =>
      fixed_family_map hPsiIL B A m P jo jc ht ho hc hs hmap)
  obtain ⟨hLead,hSemi,hSemiInv,hBoth⟩ := hTau 0 h0Ω
  let τ := Tau 0
  let τInv := TauInv 0
  have hsVS : VS ⊆ V' := by
    intro q hq
    have h := hST (chosen_axis_mem hq hrS hrS one_ne_zero).1
    simpa only [baseAxis] using h.1.2.1
  have hrSρ : rS ≤ ρZ ∧ rS ≤ ρTh := by
    -- Packing the small ball supplies inclusion, which bounds each tube radius.
    have radial (z t : ℂ) (hz : ‖z‖ < rS) (ht : ‖t‖ < rS) :
        (![z,χ 0 0,χ 0 1],![(1 : ℂ),t,0]) ∈ TS := by
      refine ⟨one_ne_zero,?_,?_,?_,?_⟩
      · change (![χ 0 0,χ 0 1] : H3ModQ) ∈ VS
        rw [vector_eta]
        exact Metric.mem_ball_self hrS
      · simpa using hz
      · simpa using ht
      · simpa using hrS
    constructor
    · by_contra! hn
      have h := (hST (radial (ρZ : ℂ) 0 (by simpa [abs_of_nonneg hZ.le] using hn) (by simpa using hrS))).1.2.2.1
      simp [abs_of_nonneg hZ.le] at h
    · by_contra! hn
      have h := (hST (radial 0 (ρTh : ℂ) (by simpa using hrS) (by simpa [abs_of_nonneg hΘ.le] using hn))).1.2.2.2.1
      simp [abs_of_nonneg hΘ.le] at h
  let TS' := h3Tube VS' rS rS
  let DCore := DOut ∩ Φ ⁻¹' TS'
  have hDoCore : IsOpen DCore := (hΦa.mono inter_subset_left).continuousOn.isOpen_inter_preimage hDOutO
    (chosen_isOpen_h3Tube hVS' _ _)
  have hDcCore : f1IsConic DCore := by
    intro p hp c hc
    refine ⟨hDOutC p hp.1 c hc,?_⟩
    change Φ (p.1,c • p.2) ∈ TS'
    rw [hΦH p hp.1.1 c hc]
    exact chosen_isConic_h3Tube _ _ _ _ hp.2 _ hc
  have hCore0 : h1ChosenStraighteningAxisV1 0 1 ∈ DCore := by
    refine ⟨hDOut0,?_⟩
    change Φ (h1ChosenStraighteningAxisV1 0 1) ∈ TS'
    rw [hAxisΦ 0 h0 1 one_ne_zero]
    exact (chosen_axis_mem h0S' hrS hrS
      (mul_ne_zero (hChiSq 0 h0).2.2.1 one_ne_zero)).1
  obtain ⟨r',hr',hr'V,hCore⟩ := chosen_small_tube hDoCore hDcCore hVT' h0T' hCore0
  let ρ := min r' (min zT θT)
  have hρ : 0 < ρ := lt_min hr' (lt_min hzT hθT)
  have hρr : ρ ≤ r' := min_le_left _ _
  have hρz : ρ ≤ zT := (min_le_right _ _).trans (min_le_left _ _)
  have hρθ : ρ ≤ θT := (min_le_right _ _).trans (min_le_right _ _)
  let VT'' := Metric.ball (0 : H3ModQ) ρ
  have hVT'' : VT'' ⊆ VT' := (Metric.ball_subset_ball hρr).trans hr'V
  have hTF : h3Tube VT'' ρ ρ ⊆ DCore :=
    (monoTube (Metric.ball_subset_ball hρr) hρr hρr).trans hCore
  have hTsub : h3Tube VT'' ρ ρ ⊆ TT :=
    monoTube (hVT''.trans hVT'VT) (hρz.trans hzTT) (hρθ.trans hθTT)
  have hSsub' : TS' ⊆ TS := monoTube hVS'VS le_rfl le_rfl
  have hVtC : VT'' ⊆ C := hVT''.trans (hVT'VT.trans htC)
  have hVsV' : VS' ⊆ V' := hVS'VS.trans hsVS
  have hVsV : VS' ⊆ V := hVsV'.trans hV'V
  have hAngleT : MapsTo χ VT'' VS' := (hAngle 0 h0Ω).mono_left hVT''
  have hInvGood : AnalyticOnNhd ℂ χInv VS' := fun _ hw => hsA (hVS'VS hw)
  let SA := VS' ∩ χInv ⁻¹' VT''
  have hSA : IsOpen SA := hInvGood.continuousOn.isOpen_inter_preimage hVS' Metric.isOpen_ball
  have hTA : MapsTo χ VT'' SA := by
    intro q hq
    refine ⟨hAngleT hq,?_⟩
    change χInv (χ q) ∈ VT''
    rw [hAxisAngle q (hVtC hq)]
    exact hq
  have hTAI : MapsTo χInv SA VT'' := fun _ hw => hw.2
  have hRootPlaced : χ 0 ∈ SA := hTA (Metric.mem_ball_self hρ)
  have hΦPair : MapsTo Φ (h3Tube VT'' ρ ρ) TS' := fun _ hp => (hTF hp).2
  have hToS : TS' ⊆ h3Tube V' ρZ ρTh := fun _ hp => (hST (hSsub' hp)).1
  have hToT : h3Tube VT'' ρ ρ ⊆ U := fun _ hp => (hCT ((hTT (hTsub hp)).1.1)).1
  have hSemiOldPhase : MapsTo s TS' P_s.U := P_s.into_U.mono_left hToS
  have hNewPhase : MapsTo j (h3Tube VT'' ρ ρ) (X ∩ P_s.U) :=
    fun _ hp => ⟨hPX (P_t.into_U ((hTT (hTsub hp)).1.1)), (hTT (hTsub hp)).1.2⟩
  have hΦIa' : AnalyticOnNhd ℂ
      (h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹) ∘ s) TS' := by
    rw [← hΦInv']
    exact hΦIa.mono (hSsub'.trans hST)
  have hΦIH (p : F1PhasePt) (hp : p ∈ TS') (c : ℂ) (hc : c ≠ 0) :
      ΦInv (p.1,c • p.2) = ((ΦInv p).1,c • (ΦInv p).2) := by
    have h := hST (hSsub' hp)
    dsimp only [ΦInv,Function.comp_apply]
    rw [hSh _ h.1 c hc,P_t.homogeneous _ h.2 c hc]
  refine ⟨V',ρZ,ρTh,P_s,K_s,VS',VT'',rS,rS,ρ,ρ,τ,τInv,
    hVS',Metric.isOpen_ball,hVsV,h0S',Metric.mem_ball_self hρ,
    hrS,hrSρ.1.trans hρZ,hrS,hrSρ.2.trans hρTh,hρ,hρ,
    hToS,hToT,hPO,hSemiOldPhase,hNewPhase,hΦPair,
    hΦa.mono (fun _ hp => (hTT (hTsub hp)).1),hΦIa',
    (fun p hp => hΦH p (hTT (hTsub hp)).1),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hΦInv'] using hΦIH
  · intro q hq t ht
    obtain ⟨_,_,_,heq,hl,hr⟩ := hAxisRead q (hVtC hq) t ht
    obtain ⟨_,hi,_,hjn,hSq⟩ := hChiSq q (hVtC hq)
    exact ⟨heq,hl,hr,hi,hjn,hSq⟩
  · exact monoSheaf hPsiL hSsub' hTsub
  · rw [← hΦInv',← hψInv']
    exact monoSheaf hPsiIL hTsub hSsub'
  · rw [← hΦInv',← hψInv']
    exact fun Us Ut ho hc hs jo jc ht => hInvPair Us Ut ho hc (hs.trans hSsub') jo jc (ht.trans hTsub)
  · intro q hq t ht
    have hmem : ((q 0,q 1),t) ∈ {p : (ℂ × ℂ) × ℂ | (![p.1.1,p.1.2] : H3ModQ) ∈ VT' ∧ p.2 ≠ 0} := by
      exact ⟨by rw [show (![q 0,q 1] : H3ModQ) = q from vector_eta q]; exact hVT'' hq,ht⟩
    change opModPrincipal 0 (Tau 0 opModGen0) (q 0,q 1) t = J q
    rw [hLead _ hmem,vector_eta]
  · exact ⟨SA,VT'',hSA,Metric.isOpen_ball,hRootPlaced,Metric.mem_ball_self hρ,
      inter_subset_left,Subset.rfl,hTA,hTAI⟩
  · intro S A zS θS zA θA hSo hSsub hAo hAsub hzS hzSS hθS hθSS hzA hzAA hθA hθAA
    let Ws : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1,p.1.2] : H3ModQ) ∈ S ∧ p.2 ≠ 0}
    let Wt : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1,p.1.2] : H3ModQ) ∈ A ∧ p.2 ≠ 0}
    have hsOld := hSsub.trans hVsV'
    have htNew := hAsub.trans hVT''
    have hOne := hSemi S A zS θS zA θA hSo hSsub hAo htNew hzS hzSS hθS hθSS hzA
      (hzAA.trans hρz) hθA (hθAA.trans hρθ)
    have hTwo := hSemiInv S A zS θS zA θA hSo hSsub hAo htNew hzS hzSS hθS hθSS hzA
      (hzAA.trans hρz) hθA (hθAA.trans hρθ)
    have hCancel := hBoth S A hSo hSsub hAo htNew
    obtain ⟨Wo,hWo,_,_,hLocalAt⟩ := hLocal
    have hStd := (hLocalAt x₀ (mem_of_mem_nhds hWo)).2.2.1
    have hEq : {p ∈ O.modDom x₀ i | (![p.1.1,p.1.2] : H3ModQ) ∈ S} = Ws := by
      ext p
      constructor
      · intro hp
        exact ⟨hp.2,(hStd.1 i).2 p hp.1 |>.1⟩
      · intro hp
        exact ⟨hDom _ (hsOld hp.1) _ hp.2,hp.1⟩
    have hIso := hS.2.2.2.2.2.2.2.2.2.2.2.2 S hSo (hsOld.trans hV'V)
    rw [hEq] at hIso
    have lead (hCS : MapsTo χ A S) (hM : MapsTo Φ (h3Tube A zA θA) (h3Tube S zS θS))
        (v : OpModSec) (hv : opModIsAnalytic 0 Ws v) (q : H3ModQ) (hq : q ∈ A) (t : ℂ) (ht : t ≠ 0) :
        opModPrincipal 0 (τ (iso v)) (q 0,q 1) t =
          J q * opModPrincipal 0 (iso v) (χ q 0,χ q 1) (omega q*t) := by
      let u := iso v
      have hu : opModIsAnalytic 0 Ws u := (hIso.2.2.2.1 0 v hv).1
      obtain ⟨P,hP,hGen,hRep⟩ := initial_cyclic hB2a hG1 hSo hzS hθS hu
      have hActAn : opModIsAnalytic 0 Ws (h4GermStdModAct P opModGen0) :=
        initial_mod_analytic_congr hu (fun k p hp => (hRep k p hp).symm)
      have hqC := hVtC (hAsub hq)
      have hωne := (hChiSq q hqC).2.2.1
      let p := ((q 0,q 1),t)
      let ps := ((χ q 0,χ q 1),omega q * t)
      have hp : p ∈ Wt := ⟨by simpa only [p,vector_eta] using hq, ht⟩
      have hps : ps ∈ Ws := ⟨by simpa only [ps,vector_eta] using hCS hq,mul_ne_zero hωne ht⟩
      have hpF : h1ChosenStraighteningAxisV1 q t ∈ h3Tube A zA θA := (chosen_axis_mem hq hzA hθA ht).1
      have hLocal := hPsiL (h3Tube S zS θS) (h3Tube A zA θA)
        (chosen_isOpen_h3Tube hSo _ _) (chosen_isConic_h3Tube _ _ _)
        (monoTube (hSsub.trans hVS'VS) hzSS hθSS)
        (chosen_isOpen_h3Tube hAo _ _) (chosen_isConic_h3Tube _ _ _)
        (monoTube (htNew.trans hVT'VT) (hzAA.trans (hρz.trans hzTT)) (hθAA.trans (hρθ.trans hθTT))) hM
      have hPrincipal := hLocal.2.2.2.2.1 0 P hP
      have hSame := (hOne hCS hM).1 0 _ _ hActAn hu hRep 0 p hp
      have hSemiAct := (hOne hCS hM).2.2.2.2 0 0 P opModGen0 hP hGen 0 p hp
      have hTargetGen := (hOne hCS hM).2.2.2.1 0 opModGen0 hGen
      have src := hB2a.2.2.1 (h3Tube S zS θS) Ws
        (chosen_isOpen_h3Tube hSo _ _) (chosen_isConic_h3Tube _ _ _)
        (h4c2_isOpen_opCone hSo) (initial_cone_hom S)
        (fun p hp => (chosen_axis_mem hp.1 hzS hθS hp.2).1)
      have tgt := hB2a.2.2.1 (h3Tube A zA θA) Wt
        (chosen_isOpen_h3Tube hAo _ _) (chosen_isConic_h3Tube _ _ _)
        (h4c2_isOpen_opCone hAo) (initial_cone_hom A)
        (fun p hp => (chosen_axis_mem hp.1 hzA hθA hp.2).1)
      -- The principal action on both axes reads the same order-zero test symbol.
      have hsAct := src.2.2.2.2.2.2.2.2 P opModGen0 hP hGen ps hps
      have htAct := tgt.2.2.2.2.2.2.2.2 (ψ P) (τ opModGen0) hPrincipal.1 hTargetGen p hp
      have hSrcGen : opModPrincipal 0 opModGen0 ps.1 ps.2 = 1 := by simp [opModPrincipal,opModGen0]
      rw [hSrcGen,mul_one] at hsAct
      have hTlead : opModPrincipal 0 (τ opModGen0) p.1 p.2 = J q := by
        have hh := hLead p ⟨htNew hp.1,ht⟩
        simpa only [τ,p,vector_eta] using hh
      have hPrincipalEq : f1Principal 0 (ψ P) (h1ChosenStraighteningAxisV1 q t) =
          f1Principal 0 P (h1ChosenStraighteningAxisV1 (χ q) (omega q*t)) :=
        (hPrincipal.2 _ hpF).trans
          (congrArg (f1Principal 0 P) (hAxisΦ q hqC t ht))
      have he : f1Principal 0 P (h1ChosenStraighteningAxisV1 (χ q) (omega q*t)) =
          opModPrincipal 0 u ps.1 ps.2 := hsAct.symm.trans (hRep 0 ps hps)
      change opModPrincipal 0 (τ u) p.1 p.2 = J q * opModPrincipal 0 u ps.1 ps.2
      calc
        _ = opModPrincipal 0 (τ (h4GermStdModAct P opModGen0)) p.1 p.2 := hSame.symm
        _ = opModPrincipal 0 (h4GermStdModAct (ψ P) (τ opModGen0)) p.1 p.2 := hSemiAct
        _ = f1Principal 0 (ψ P) (h1ChosenStraighteningAxisV1 q t) *
            opModPrincipal 0 (τ opModGen0) p.1 p.2 := htAct
        _ = _ := by rw [hPrincipalEq,he,hTlead,mul_comm]

    refine ⟨hOne,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [← hΦInv',← hψInv']
      exact hTwo
    · intro D hDo hDc hD hStD hCS hM
      have hτ := hOne hCS hM
      have hWso : IsOpen Ws := h4c2_isOpen_opCone hSo
      have hWto : IsOpen Wt := h4c2_isOpen_opCone hAo
      have hWsdom : Ws ⊆ O.modDom x₀ i := fun p hp => hDom _ (hsOld hp.1) _ hp.2
      have hLifts : OpModDomLiftsInto O x₀ i D Ws := by
        refine ⟨hDo,hDc,hD.trans hPO,hWso,initial_cone_hom S,hWsdom,?_⟩
        intro p hp
        let q := (![p.1.1,p.1.2] : H3ModQ)
        let a := h1ChosenStraighteningAxisV1 q 1
        have ha := chosen_axis_mem (hsOld hp.1) hZ hΘ one_ne_zero
        have haOld : a ∈ h3Tube V rZ rTh ∩ h3Lambda0Set := ⟨hSSub ha.1,ha.2⟩
        obtain ⟨t,ht,he⟩ := hS.2.2.2.2.2.2.2.2.2.2.1 a haOld
        change s a = f1ContactToPhase
          (atlasCoord O.phiY (O.Q x₀ (O.modPatch i).1 (O.modPatch i).2 p.1) i) t at he
        have haS : a ∈ h3Tube S zS θS := (chosen_axis_mem hp.1 hzS hθS one_ne_zero).1
        have H := hDc (s a) (hStD haS) (p.2/t) (div_ne_zero hp.2 ht)
        rw [he,h4c2_f1ContactToPhase_smul,div_mul_cancel₀ _ ht] at H
        exact ⟨((hStd.2.1 i p.1 p.2).mp (hWsdom hp)).2,H⟩
      have hAzo := chosen_isOpen_h3Tube hAo zA θA
      have hAzc := chosen_isConic_h3Tube A zA θA
      have hSzo := chosen_isOpen_h3Tube hSo zS θS
      have hSzc := chosen_isConic_h3Tube S zS θS
      have hSS : h3Tube S zS θS ⊆ h3Tube V' ρZ ρTh :=
        monoTube hsOld (hzSS.trans hrSρ.1) (hθSS.trans hrSρ.2)
      have hAt : h3Tube A zA θA ⊆ TT := monoTube (htNew.trans hVT'VT)
        (hzAA.trans (hρz.trans hzTT)) (hθAA.trans (hρθ.trans hθTT))
      let Y := D ∩ X
      have hYo : IsOpen Y := hDo.inter hX
      have hYc : f1IsConic Y := fun p hp c hc =>
        ⟨hDc _ hp.1 _ hc,hXc _ hp.2 _ hc⟩
      have hMapJ : MapsTo j (h3Tube A zA θA) Y := by
        intro p hp
        have hpD := (hTT (hAt hp)).1
        have hsd := hStD (hM hp)
        change s (P_s.inv (j p)) ∈ D at hsd
        rw [P_s.right_inv _ hpD.2] at hsd
        exact ⟨hsd,Q.forward_maps (hCT hpD.1).1⟩
      have hQloc := Q.forward Y (h3Tube A zA θA) hYo hYc inter_subset_right hAzo hAzc
        (fun _ h => (hCT ((hTT (hAt h)).1.1)).1) hMapJ
      have hsLoc := K_s.forward D (h3Tube S zS θS) hDo hDc hD hSzo hSzc hSS hStD
      have hψLoc := hPsiL (h3Tube S zS θS) (h3Tube A zA θA) hSzo hSzc
        (monoTube (hSsub.trans hVS'VS) hzSS hθSS) hAzo hAzc hAt hM
      have src := hB2a.2.2.1 (h3Tube S zS θS) Ws hSzo hSzc hWso (initial_cone_hom S)
        (fun p hp => (chosen_axis_mem hp.1 hzS hθS hp.2).1)
      have tgt := hB2a.2.2.1 (h3Tube A zA θA) Wt hAzo hAzc hWto (initial_cone_hom A)
        (fun p hp => (chosen_axis_mem hp.1 hzA hθA hp.2).1)
      have iAn d (v : OpModSec) (hv : opModIsAnalytic d Ws v) := (hIso.2.2.2.1 d v hv).1
      have iActAn d (P : F1ZSym) (v : OpModSec) m (hP : f1ZIsAnalytic m D P)
          (hv : opModIsAnalytic d Ws v) := hStd.2.2.2.2.2.1 i D Ws m d P v hLifts hP hv
      refine ⟨?_,?_,?_,fun d v hv => hτ.2.2.2.1 d _ (iAn d v hv),?_⟩
      · intro d v w hv hw hEq
        exact hτ.1 d _ _ (iAn d v hv) (iAn d w hw) (hIso.1 d v w hv hw hEq).1
      · intro d v w hv hw
        have hEq := (hIso.2.1 d v w hv hw).1
        have hV := opMod_add_analytic_on_initial_cone hv hw
        have hStdAn := iAn d _ hV
        have hAddAn := initial_mod_analytic_congr hStdAn hEq
        exact fun k p hp =>
          (hτ.1 d _ _ hStdAn hAddAn hEq k p hp).trans
            (hτ.2.1 d _ _ (iAn d v hv) (iAn d w hw) k p hp)
      · intro d c v hv
        have hEq := (hIso.2.2.1 d c v hv).1
        have hV := opMod_smul_analytic_on_initial_cone c hv
        have hStdAn := iAn d _ hV
        have hSmulAn := initial_mod_analytic_congr hStdAn hEq
        exact fun k p hp =>
          (hτ.1 d _ _ hStdAn hSmulAn hEq k p hp).trans (hτ.2.2.1 d c _ (iAn d v hv) k p hp)
      · intro m d P v hP hv
        have hv' := iAn d v hv
        have hSP := (hsLoc.2.2.2.2.1 m P hP).1
        have hQphase := (hQloc.2.2.2.2.1 m P (initial_symbol_analytic_mono hYo hYc inter_subset_left hP)).1
        have hψphase := (hψLoc.2.2.2.2.1 m _ hSP).1
        have hEqOp := hQloc.1 _ _ (fun k p hp =>
          K_s.left_inv D hDo hDc hD m P hP k p hp.1)
        have hActionStd := hIso.2.2.2.2.2 D zS θS hzS (hzSS.trans (hrSρ.1.trans hρZ))
          hθS (hθSS.trans (hrSρ.2.trans hρTh)) hDo hDc (hD.trans hPO) hStD m d P v hP hv
        have hStdRead := hB2a.1.2.2 S zS θS Ws m d (straight P) (iso v) hSo hzS hθS hWso
          (fun _ hp => ⟨hp.2,hp.1⟩) hSP hv'
        have hEqAct : opModEqOn Ws (iso (O.modAct x₀ i P v))
            (h4GermStdModAct (straight P) (iso v)) := fun k p hp =>
          (hActionStd k p hp).trans (hStdRead k p hp).symm
        have hAct1 := iAn (m+d) _ (iActAn d P v m hP hv)
        have hAct2 := src.2.1 m d _ _ hSP hv'
        have hEq0 := hτ.1 (m+d) _ _ hAct1 hAct2 hEqAct
        have hEq1 := hτ.2.2.2.2 m d _ _ hSP hv'
        have hVtarget := hτ.2.2.2.1 d _ hv'
        have hEq2 := tgt.1 m d _ _ _ _ hψphase hQphase hVtarget hVtarget hEqOp (fun _ _ _ => rfl)
        exact fun k p hp => ((hEq0 k p hp).trans (hEq1 k p hp)).trans (hEq2 k p hp)
    · intro hCS hCA d v hv
      have hA := (hIso.2.2.2.1 d v hv).1
      have hB := (hCancel hCS hCA).1 d (iso v) hA
        -- Analyticity of the returning standard representative follows from its equality
      -- with the incoming analytic section on this matched angular pair.
      have hBA : opModIsAnalytic d Ws (τInv (τ (iso v))) := by
        exact initial_mod_analytic_congr hA (fun k p hp => (hB k p hp).symm)
      exact fun k p hp => ((hIso.1 d _ _ hBA hA hB).2 k p hp).trans
        ((hIso.2.2.2.2.1 d v hv).1 k p hp)
    · rw [← hΦInv']
      intro hCA hM
      have hrev := hTwo hCA hM
      have hrAn d (v : OpModSec) (hv : opModIsAnalytic d Wt v) :=
        hrev.2.2.2.1 d v hv
      have hiAn d (v : OpModSec) (hv : opModIsAnalytic d Ws v) :=
        (hIso.2.2.2.1 d v hv).2
      refine ⟨?_,?_,?_, fun d w hw => hiAn d _ (hrAn d w hw)⟩
      · intro d v w hv hw hEq
        exact (hIso.1 d _ _ (hrAn d v hv) (hrAn d w hw) (hrev.1 d v w hv hw hEq)).2
      · intro d v w hv hw
        have hEq := hrev.2.1 d v w hv hw
        have h1 := hrAn d _ (opMod_add_analytic_on_initial_cone hv hw)
        have h2 := opMod_add_analytic_on_initial_cone (hrAn d v hv) (hrAn d w hw)
        have hin := (hIso.1 d _ _ h1 h2 hEq).2
        have hout := (hIso.2.1 d _ _ (hrAn d v hv) (hrAn d w hw)).2
        exact fun k p hp => (hin k p hp).trans (hout k p hp)
      · intro d c v hv
        have hEq := hrev.2.2.1 d c v hv
        have h1 := hrAn d _ (opMod_smul_analytic_on_initial_cone c hv)
        have h2 := opMod_smul_analytic_on_initial_cone c (hrAn d v hv)
        have hin := (hIso.1 d _ _ h1 h2 hEq).2
        have hout := (hIso.2.2.1 d c _ (hrAn d v hv)).2
        exact fun k p hp => (hin k p hp).trans (hout k p hp)
    · intro hCS hCA d w hw k p hp
      let q := (![p.1.1,p.1.2] : H3ModQ)
      let qS := χ q
      have hq : q ∈ A := hp.1
      have hqC := hVtC (hAsub hq)
      have hqS : qS ∈ S := hCS hq
      have hω0 := (hChiSq q hqC).2.2.1
      let a := h1ChosenStraighteningAxisV1 q 1
      let b := h1ChosenStraighteningAxisV1 qS 1
      have hb : b ∈ TS := hSsub' (chosen_axis_mem (hSsub hqS) hrS hrS one_ne_zero).1
      have ha' : a ∈ TT := hTsub (chosen_axis_mem (hAsub hq) hρ hρ one_ne_zero).1
      have hinvAxis : ΦInv b = h1ChosenStraighteningAxisV1 q ((omega q)⁻¹) := by
        have hbω : h1ChosenStraighteningAxisV1 qS (omega q * 1) ∈ D_s := by
          have han : a ∈ D_t := (hTT ha').1
          have hx := hAxisRead q hqC 1 one_ne_zero
          refine ⟨hx.2.1,?_⟩
          change s (h1ChosenStraighteningAxisV1 qS (omega q*1)) ∈ P_t.U
          rw [show s (h1ChosenStraighteningAxisV1 qS (omega q*1)) = j a from hx.2.2.2.1]
          exact P_t.into_U han.1
        have hScale := P_t.homogeneous _ hbω.2 (omega q)⁻¹ (inv_ne_zero hω0)
        have hsScale := hSh _ hbω.1 (omega q)⁻¹ (inv_ne_zero hω0)
        have hbEq : ((h1ChosenStraighteningAxisV1 qS (omega q * 1)).1,
            (omega q)⁻¹ • (h1ChosenStraighteningAxisV1 qS (omega q * 1)).2) = b := by
          have hk := congrArg Prod.snd (chosen_axis_scale qS (omega q))
          change (omega q) • (h1ChosenStraighteningAxisV1 qS 1).2 =
            (h1ChosenStraighteningAxisV1 qS (omega q)).2 at hk
          simp only [mul_one]
          rw [← hk,smul_smul,inv_mul_cancel₀ hω0,one_smul]
          rfl
        have hPole : P_t.inv (s (h1ChosenStraighteningAxisV1 qS (omega q * 1))) = a := by
          rw [hPt]
          exact (hAxisRead q hqC 1 one_ne_zero).2.2.2.2.2
        rw [← hbEq]
        dsimp only [ΦInv,Function.comp_apply]
        rw [hsScale,hScale,hPole,chosen_axis_scale]
      let Targ := h3Tube A zA θA
      let DInv := D_s ∩ ΦInv ⁻¹' Targ
      have hDInv : IsOpen DInv := hΦIa.continuousOn.isOpen_inter_preimage hDsO
        (chosen_isOpen_h3Tube hAo _ _)
      have hDInvC : f1IsConic DInv := by
        intro z hz c hc
        refine ⟨hDsC _ hz.1 _ hc,?_⟩
        change P_t.inv (s (z.1,c • z.2)) ∈ Targ
        rw [hSh _ hz.1.1 c hc,P_t.homogeneous _ hz.1.2 c hc]
        exact chosen_isConic_h3Tube _ _ _ _ hz.2 _ hc
      have hbinv : b ∈ DInv := ⟨hST hb,by
        change ΦInv b ∈ Targ
        rw [hinvAxis]
        exact (chosen_axis_mem hq hzA hθA (inv_ne_zero hω0)).1⟩
      obtain ⟨pS,hpS,hSS,hSB⟩ := chosen_small_tube hDInv hDInvC hSo hqS hbinv
      let rBS := min pS (min zS θS)
      have rBSpos : 0 < rBS := lt_min hpS (lt_min hzS hθS)
      have rBSle : rBS ≤ pS := min_le_left _ _
      have rBSz : rBS ≤ zS := (min_le_right _ _).trans (min_le_left _ _)
      have rBSθ : rBS ≤ θS := (min_le_right _ _).trans (min_le_right _ _)
      let BS := Metric.ball qS rBS
      let US := h3Tube BS rBS rBS
      have hBS : BS ⊆ S := (Metric.ball_subset_ball rBSle).trans hSS
      have hUM : MapsTo ΦInv US Targ := fun _ hp =>
        (hSB (monoTube (Metric.ball_subset_ball rBSle) rBSle rBSle hp)).2
      have hback := hSemiInv BS A rBS rBS zA θA Metric.isOpen_ball (hBS.trans hSsub) hAo htNew
        rBSpos (rBSz.trans hzSS) rBSpos (rBSθ.trans hθSS)
        hzA (hzAA.trans hρz) hθA (hθAA.trans hρθ) (hCA.mono_left hBS) hUM
      let WBS : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1,p.1.2] : H3ModQ) ∈ BS ∧ p.2 ≠ 0}
      have hVback : opModIsAnalytic d WBS (τInv w) := hback.2.2.2.1 d w hw
      let DF := D_t ∩ Φ ⁻¹' US
      have hDF : IsOpen DF := hΦa.continuousOn.isOpen_inter_preimage hDtO
        (chosen_isOpen_h3Tube Metric.isOpen_ball _ _)
      have hDFC : f1IsConic DF := by
        intro z hz c hc
        refine ⟨hDtC _ hz.1 _ hc,?_⟩
        change Φ (z.1,c • z.2) ∈ US
        rw [hΦH _ hz.1 c hc]
        exact chosen_isConic_h3Tube _ _ _ _ hz.2 _ hc
      have haf : a ∈ DF := ⟨(hTT ha').1,by
        change Φ a ∈ US
        rw [show Φ a = _ from hAxisΦ q hqC 1 one_ne_zero]
        exact (chosen_axis_mem (Metric.mem_ball_self rBSpos) rBSpos rBSpos
          (mul_ne_zero hω0 one_ne_zero)).1⟩
      obtain ⟨pT,hpT,hTA,hTF⟩ := chosen_small_tube hDF hDFC hAo hq haf
      let rBT := min pT (min zA θA)
      have rBTpos : 0 < rBT := lt_min hpT (lt_min hzA hθA)
      have rBTle : rBT ≤ pT := min_le_left _ _
      have rBTz : rBT ≤ zA := (min_le_right _ _).trans (min_le_left _ _)
      have rBTθ : rBT ≤ θA := (min_le_right _ _).trans (min_le_right _ _)
      let BT := Metric.ball q rBT
      let UT := h3Tube BT rBT rBT
      have hBT : BT ⊆ A := (Metric.ball_subset_ball rBTle).trans hTA
      have hFT : MapsTo Φ UT US := fun _ hp =>
        (hTF (monoTube (Metric.ball_subset_ball rBTle) rBTle rBTle hp)).2
      have hFB : MapsTo χ BT BS := by
        intro q' hq'
        have h := hFT (chosen_axis_mem hq' rBTpos rBTpos one_ne_zero).1
        rw [hAxisΦ q' (hVtC (hAsub (hBT hq'))) 1 one_ne_zero] at h
        simpa only [baseAxis] using h.2.1
      have hfor := hSemi BS BT rBS rBS rBT rBT Metric.isOpen_ball (hBS.trans hSsub)
        Metric.isOpen_ball (hBT.trans htNew) rBSpos (rBSz.trans hzSS) rBSpos (rBSθ.trans hθSS)
        rBTpos (rBTz.trans (hzAA.trans hρz)) rBTpos (rBTθ.trans (hθAA.trans hρθ)) hFB hFT
      have hEqB : {p ∈ O.modDom x₀ i | (![p.1.1,p.1.2] : H3ModQ) ∈ BS} = WBS := by
        ext p
        exact ⟨fun hh => ⟨hh.2,((hStd.1 i).2 _ hh.1).1⟩,
          fun hh => ⟨hDom _ (hsOld (hBS hh.1)) _ hh.2,hh.1⟩⟩
      have hIB := hS.2.2.2.2.2.2.2.2.2.2.2.2 BS Metric.isOpen_ball (hBS.trans (hsOld.trans hV'V))
      rw [hEqB] at hIB
      have hInvAnaly := (hIB.2.2.2.1 d _ hVback).2
      have hCompAnaly := (hIB.2.2.2.1 d _ hInvAnaly).1
      have hSide := (hIB.2.2.2.2.1 d _ hVback).2
      exact (hfor.1 d _ _ hCompAnaly hVback hSide k p ⟨Metric.mem_ball_self rBTpos,hp.2⟩).trans
        ((hCancel hCS hCA).2 d w hw k p hp)

    · exact lead
    · intro hCS hM Xr Vr Cr hx q hq t ht p hp v hrep han
      have hJn := (hChiSq q (hVtC (hAsub hq))).2.2.2.1
      simp only [Function.comp_apply]
      rw [lead hCS hM v.rep.val han q hq t ht,← mul_assoc,inv_mul_cancel₀ hJn,one_mul]
      unfold h1GermAngularReadV1
      rw [Cr.model_reads x₀ hx p hp v hrep]
      have he : h1ProjectiveAngleV1 p = χ q := vector_eta (χ q)
      rw [he]

end ProjectiveTwistorEinsteinGerms.Cards

end
