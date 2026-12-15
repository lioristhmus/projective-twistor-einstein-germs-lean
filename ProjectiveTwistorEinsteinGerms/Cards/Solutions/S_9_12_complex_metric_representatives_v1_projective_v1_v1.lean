module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_complex_metric_representatives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_selections_at_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_every_retained_root_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma cmParam {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set A} {f : A → Y} (hf : AnalyticOnNhd ℂ f Ω) :
    Thm912ParameterTaylorOnV1 Ω f := by
  refine ⟨hf, fun p hp => ?_⟩
  obtain ⟨s, r, hs⟩ := hf p hp
  refine ⟨s, ⟨r, hs⟩, fun N v => ?_⟩
  unfold thm912ParamTaylorV1 FormalMultilinearSeries.partialSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← hs.factorial_smul v n, smul_comm, ← smul_assoc, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]

private lemma cmFinalSlot {A X Y : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {D : Set (A × X)} {H : A × X → Y} (h : AnalyticOnNhd ℂ H D) :
    AnalyticOnNhd ℂ (fun q : A × X => fderiv ℂ (fun x => H (q.1, x)) q.2) D := by
  let L := (ContinuousLinearMap.compL ℂ X (A × X) Y).flip (ContinuousLinearMap.inr ℂ A X)
  intro z hz
  refine (L.comp_analyticOnNhd h.fderiv z hz).congr ?_
  filter_upwards [(h z hz).eventually_analyticAt] with q hq
  have hd := hq.differentiableAt.hasFDerivAt
  have hc := hd.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) q.1 q.2)
  exact hc.fderiv.symm

/-- Restrict the outermost linear slot of each joint derivative to
the point summand, keeping all the remaining point slots. -/
private lemma cmPointJoint {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {D : Set (A × Point)} {H : A × Point → Y} (h : AnalyticOnNhd ℂ H D) (n : ℕ) :
    AnalyticOnNhd ℂ (fun q : A × Point =>
      iteratedFDeriv ℂ n (fun x => H (q.1, x)) q.2) D := by
  induction n with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℂ Point Y).symm :
      Y →L[ℂ] Point [×0]→L[ℂ] Y).comp_analyticOnNhd h
  | succ n ih =>
    let U : (Point →L[ℂ] Point [×n]→L[ℂ] Y) →L[ℂ] Point [×n + 1]→L[ℂ] Y :=
      (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) => Point) Y).symm
    exact U.comp_analyticOnNhd (cmFinalSlot ih)

private lemma cmPoint {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set A} {r : ℝ} {H : A × Point → Y}
    (h : AnalyticOnNhd ℂ H (Ω ×ˢ Metric.ball (0 : Point) r)) :
    Thm912PointTaylorOnV1 Ω r H := by
  refine ⟨h, fun n x hx => ?_⟩
  let J := fun p : A => iteratedFDeriv ℂ n (fun z => H (p, z)) x
  have hJ : AnalyticOnNhd ℂ J Ω := fun p hp =>
    (cmPointJoint h n (p, x) ⟨hp, hx⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  refine ⟨cmParam hJ, fun p hp f he N => ?_⟩
  let J' := fun q => iteratedFDeriv ℂ n (f q) x
  have hEq : J =ᶠ[𝓝 p] J' := he.mono fun q hq => (hq.iteratedFDeriv ℂ n).eq_of_nhds
  refine ⟨⟨hJ p hp, (hJ p hp).congr hEq, fun i _ => (hEq.iteratedFDeriv ℂ i).eq_of_nhds⟩,
    fun v => ?_⟩
  change thm912ParamTaylorV1 N J p v = thm912ParamTaylorV1 N J' p v
  unfold thm912ParamTaylorV1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hEq.iteratedFDeriv ℂ i).eq_of_nhds]

private lemma cmGerm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f g : Point → Y} (h : f =ᶠ[𝓝 (0 : Point)] g) : Thm912MarkedGermJetsV1 f g :=
  ⟨h, fun n => (h.iteratedFDeriv ℂ n).eq_of_nhds⟩

private lemma cmMatrix {g h : MetricField} (e : g =ᶠ[𝓝 (0 : Point)] h) :
    Thm912MatrixGermJetsV1 g h :=
  ⟨e, fun i j => cmGerm (e.mono fun _ he => congrFun (congrFun he i) j)⟩

private lemma cmTube {A X : Type} [TopologicalSpace A] [NormedAddCommGroup X]
    {K : Set A} (hK : IsCompact K) (P : A × X → Prop)
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 (p, (0 : X)), P q) :
    ∃ (U : Set A) (r : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
      ∀ q ∈ U ×ˢ Metric.ball (0 : X) r, P q := by
  have hsub : K ×ˢ {(0 : X)} ⊆ interior {q | P q} := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hx0 : x = 0 := hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h p hp)
  obtain ⟨U, V, hU, hV, hKU, h0, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hsub
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton _))
  exact ⟨U, r, hU, hKU, hr, fun _ hq => interior_subset (hUV ⟨hq.1, hb hq.2⟩)⟩

/-- Compactness is used on pairs of source points in the same fibre,
then on the target and finally on the preimage of a target ball. This
obtains both inverse identities on uniform balls, without any symmetry
assumption on the parameters. -/
private lemma cmInverse {k : ℕ} {K Ω_mid : Set (H1PassiveParameterV1 k)} {ρ₁ : ℝ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    (hK : IsCompact K) (hΩ_mid_open : IsOpen Ω_mid) (hKU : K ⊆ Ω_mid)
    (hρ₁_pos : 0 < ρ₁)
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_mid ×ˢ Metric.ball (0 : Point) ρ₁))
    (hφ_spec : ∀ p ∈ Ω_mid, φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0) :
    ∃ (Ω : Set (H1PassiveParameterV1 k)) (s w : ℝ) (ψ : H1PassiveParameterV1 k × Point → Point),
      IsOpen Ω ∧ K ⊆ Ω ∧ Ω ⊆ Ω_mid ∧ 0 < s ∧ s ≤ ρ₁ ∧ 0 < w ∧ w ≤ ρ₁ ∧
      AnalyticOnNhd ℂ ψ (Ω ×ˢ Metric.ball (0 : Point) s) ∧
      ∀ p ∈ Ω, ψ (p, 0) = 0 ∧
        HasFDerivAt (fun y => ψ (p, y)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        (∀ x ∈ Metric.ball (0 : Point) w,
          φ_exp (p, x) ∈ Metric.ball (0 : Point) s ∧ ψ (p, φ_exp (p, x)) = x) ∧
        ∀ y ∈ Metric.ball (0 : Point) s,
          ψ (p, y) ∈ Metric.ball (0 : Point) ρ₁ ∧ φ_exp (p, ψ (p, y)) = y := by
  let Φ : H1PassiveParameterV1 k × Point → H1PassiveParameterV1 k × Point :=
    fun q => (q.1, φ_exp q)
  have hloc : ∀ p₀ ∈ K, ∃ e : OpenPartialHomeomorph (H1PassiveParameterV1 k × Point)
      (H1PassiveParameterV1 k × Point),
      ⇑e = Φ ∧ (p₀, 0) ∈ e.source ∧ e (p₀, 0) = (p₀, 0) ∧ AnalyticAt ℂ e.symm (p₀, 0) := by
    intro p₀ hp₀
    have hp₀M := hKU hp₀
    have hΦ_an : AnalyticAt ℂ Φ (p₀, 0) :=
      analyticAt_fst.prod (hφ_an (p₀, 0) ⟨hp₀M, Metric.mem_ball_self hρ₁_pos⟩)
    have hφ_fderiv : HasFDerivAt φ_exp (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) Point) (p₀, 0) := by
      have hd := (hφ_an (p₀, 0) ⟨hp₀M, Metric.mem_ball_self hρ₁_pos⟩).differentiableAt.hasFDerivAt
      have hfst : (fderiv ℂ φ_exp (p₀, 0)).comp (ContinuousLinearMap.inl ℂ (H1PassiveParameterV1 k) Point) = 0 := by
        have hcomp := hd.comp p₀ (hasFDerivAt_prodMk_left (𝕜 := ℂ) p₀ (0 : Point))
        have hconst : (fun p : H1PassiveParameterV1 k => φ_exp (p, 0)) =ᶠ[𝓝 p₀] fun _ => (0 : Point) :=
          Filter.eventually_of_mem (hΩ_mid_open.mem_nhds hp₀M) fun p hp => (hφ_spec p hp).1
        have h0 := (hasFDerivAt_const (𝕜 := ℂ) (0 : Point) p₀).congr_of_eventuallyEq hconst
        rw [← hd.fderiv]; exact hcomp.unique h0
      have hsnd : (fderiv ℂ φ_exp (p₀, 0)).comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) Point) =
          ContinuousLinearMap.id ℂ Point := by
        have hcomp := hd.comp (0 : Point) (hasFDerivAt_prodMk_right (𝕜 := ℂ) p₀ (0 : Point))
        rw [← hd.fderiv]; exact hcomp.unique (hφ_spec p₀ hp₀M).2
      have hEqL : fderiv ℂ φ_exp (p₀, 0) = ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) Point := by
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = ContinuousLinearMap.inl ℂ _ _ v.1 + ContinuousLinearMap.inr ℂ _ _ v.2 := by
          ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add]
        have h1 := congrArg (fun L : H1PassiveParameterV1 k →L[ℂ] Point => L v.1) hfst
        have h2 := congrArg (fun L : Point →L[ℂ] Point => L v.2) hsnd
        simpa using congrArg₂ (· + ·) h1 h2
      rwa [← hEqL, hd.fderiv]
    let eId : (H1PassiveParameterV1 k × Point) ≃L[ℂ] (H1PassiveParameterV1 k × Point) :=
      ContinuousLinearEquiv.refl ℂ (H1PassiveParameterV1 k × Point)
    have hΦ_der : HasFDerivAt Φ (eId : (H1PassiveParameterV1 k × Point) →L[ℂ] (H1PassiveParameterV1 k × Point)) (p₀, 0) := by
      simpa [eId] using hasFDerivAt_fst.prodMk hφ_fderiv
    have hStrict : HasStrictFDerivAt Φ (eId : (H1PassiveParameterV1 k × Point) →L[ℂ] (H1PassiveParameterV1 k × Point)) (p₀, 0) := by
      simpa only [hΦ_der.fderiv] using hΦ_an.hasStrictFDerivAt
    let e := hStrict.toOpenPartialHomeomorph Φ
    have hsrc : (p₀, (0 : Point)) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
    have he0 : e (p₀, 0) = (p₀, 0) := Prod.ext rfl (hφ_spec p₀ hp₀M).1
    have hinv_an : AnalyticAt ℂ e.symm (p₀, 0) := by
      rw [← he0]; exact e.analyticAt_symm' hsrc hΦ_an hStrict.hasFDerivAt.fderiv
    exact ⟨e, rfl, hsrc, he0, hinv_an⟩
  let I := fun q : H1PassiveParameterV1 k × (Point × Point) =>
    φ_exp (q.1, q.2.1) = φ_exp (q.1, q.2.2) → q.2.1 = q.2.2
  have hI : ∀ p ∈ K, ∀ᶠ q in 𝓝 (p, (0 : Point × Point)), I q := by
    intro p hp
    obtain ⟨e, he, hsrc, _, _⟩ := hloc p hp
    have h1 : Continuous (fun q : H1PassiveParameterV1 k × (Point × Point) => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun q : H1PassiveParameterV1 k × (Point × Point) => (q.1, q.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    filter_upwards [h1.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc),
      h2.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with q hq₁ hq₂
    intro hq
    have hval : e (q.1, q.2.1) = e (q.1, q.2.2) := by rw [he]; exact Prod.ext rfl hq
    exact congrArg Prod.snd (e.injOn hq₁ hq₂ hval)
  obtain ⟨U, a, hU, hKU', ha, haI⟩ := cmTube hK I hI
  let D := U ×ˢ Metric.ball (0 : Point) (min a ρ₁)
  have hD : IsOpen D := hU.prod Metric.isOpen_ball
  have ha' := lt_min ha hρ₁_pos
  have hinj : Set.InjOn Φ D := by
    rintro ⟨p,x⟩ hx ⟨q,y⟩ hy he
    have hpq : p = q := congrArg Prod.fst he
    subst q
    have hxy : (x, y) ∈ Metric.ball (0 : Point × Point) a := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.ball_subset_ball (min_le_left a ρ₁) hx.2,
        Metric.ball_subset_ball (min_le_left a ρ₁) hy.2⟩
    exact Prod.ext rfl (haI (p, x, y) ⟨hx.1, hxy⟩ (congrArg Prod.snd he))
  let R := Function.invFunOn Φ D
  let ψ := fun q => (R q).2
  let B := fun q : H1PassiveParameterV1 k × Point => AnalyticAt ℂ ψ q ∧
    ψ q ∈ Metric.ball (0 : Point) ρ₁ ∧ φ_exp (q.1, ψ q) = q.2
  have hB : ∀ p ∈ K, ∀ᶠ q in 𝓝 (p, (0 : Point)), B q := by
    intro p hp
    obtain ⟨e, he, hsrc, he0, hi⟩ := hloc p hp
    have h0 : e.symm (p, 0) = (p, 0) := by
      have heq := e.left_inv hsrc
      rwa [he0] at heq
    have hT : (p, (0 : Point)) ∈ e.target := by rw [← he0]; exact e.map_source hsrc
    have hD0 : e.symm (p, 0) ∈ D := by rw [h0]; exact ⟨hKU' hp, Metric.mem_ball_self ha'⟩
    have hev : ∀ᶠ q in 𝓝 (p, (0 : Point)), R q ∈ D ∧ Φ (R q) = q ∧ R q = e.symm q := by
      filter_upwards [e.open_target.mem_nhds hT,
        hi.continuousAt.preimage_mem_nhds (hD.mem_nhds hD0)] with q hq hd
      have hr : Φ (e.symm q) = q := by rw [← he]; exact e.right_inv hq
      have hl : R q = e.symm q := by
        have ht : R (Φ (e.symm q)) = e.symm q := hinj.leftInvOn_invFunOn hd
        rwa [hr] at ht
      rw [hl]
      exact ⟨hd, hr, rfl⟩
    have hRA : AnalyticAt ℂ R (p, 0) := hi.congr (hev.mono fun _ h => h.2.2.symm)
    filter_upwards [hev, hRA.eventually_analyticAt] with q hq hqA
    have hpq := congrArg Prod.fst hq.2.1
    change (R q).1 = q.1 at hpq
    refine ⟨analyticAt_snd.comp_of_eq hqA rfl, Metric.ball_subset_ball (min_le_right a ρ₁) hq.1.2, ?_⟩
    have hv := congrArg Prod.snd hq.2.1
    change φ_exp ((R q).1, ψ q) = q.2 at hv
    rwa [hpq] at hv
  obtain ⟨V, b, hV, hKV, hb, hbB⟩ := cmTube hK B hB
  let s := min b ρ₁
  have hs : 0 < s := lt_min hb hρ₁_pos
  have hsmall : ∀ p ∈ K, ∀ᶠ q in 𝓝 (p, (0 : Point)), φ_exp q ∈ Metric.ball (0 : Point) s := by
    intro p hp
    exact (hφ_an (p, 0) ⟨hKU hp, Metric.mem_ball_self hρ₁_pos⟩).continuousAt.preimage_mem_nhds
      (by rw [(hφ_spec p (hKU hp)).1]; exact Metric.ball_mem_nhds 0 hs)
  obtain ⟨W, c, hW, hKW, hc, hcW⟩ := cmTube hK (fun q => φ_exp q ∈ Metric.ball (0 : Point) s) hsmall
  let Ω := Ω_mid ∩ U ∩ V ∩ W
  let w := min c (min a ρ₁)
  have hw : 0 < w := lt_min hc ha'
  have hR' : ∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) s, B q :=
    fun q hq => hbB q ⟨hq.1.1.2, Metric.ball_subset_ball (min_le_left b ρ₁) hq.2⟩
  refine ⟨Ω, s, w, ψ, ((hΩ_mid_open.inter hU).inter hV).inter hW,
    fun _ hp => ⟨⟨⟨hKU hp, hKU' hp⟩, hKV hp⟩, hKW hp⟩, fun _ hp => hp.1.1.1,
    hs, min_le_right _ _, hw, (min_le_right _ _).trans (min_le_right _ _),
    fun q hq => (hR' q hq).1, fun p hp => ?_⟩
  have hleft : ∀ x ∈ Metric.ball (0 : Point) w,
      φ_exp (p, x) ∈ Metric.ball (0 : Point) s ∧ ψ (p, φ_exp (p, x)) = x :=
    fun x hx => ⟨hcW (p, x) ⟨hp.2, Metric.ball_subset_ball (min_le_left c _) hx⟩,
      congrArg Prod.snd (hinj.leftInvOn_invFunOn
        (show (p,x) ∈ D from ⟨hp.1.1.2, Metric.ball_subset_ball (min_le_right c _) hx⟩))⟩
  have hφ := hφ_spec p hp.1.1.1
  have hψ0 := (hleft 0 (Metric.mem_ball_self hw)).2
  rw [hφ.1] at hψ0
  have hright : (fun y => φ_exp (p, ψ (p, y))) =ᶠ[𝓝 (0 : Point)] id :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hs) fun y hy => (hR' (p,y) ⟨hp,hy⟩).2.2
  have hψA : AnalyticAt ℂ (fun y => ψ (p, y)) 0 :=
    (hR' (p,0) ⟨hp, Metric.mem_ball_self hs⟩).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hφD : HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) (ψ (p, 0)) := by
    rw [hψ0]; exact hφ.2
  have hcomp := hφD.comp 0 hψA.differentiableAt.hasFDerivAt
  have heq : fderiv ℂ (fun y => ψ (p, y)) 0 = ContinuousLinearMap.id ℂ Point := by
    calc fderiv ℂ (fun y => ψ (p, y)) 0
        = (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ (fun y => ψ (p, y)) 0) :=
            ContinuousLinearMap.ext fun _ => rfl
      _ = fderiv ℂ (fun y => φ_exp (p, ψ (p, y))) 0 := hcomp.fderiv.symm
      _ = fderiv ℂ id 0 := hright.fderiv_eq
      _ = ContinuousLinearMap.id ℂ Point := (hasFDerivAt_id (0 : Point)).fderiv
  exact ⟨hψ0, by rw [← heq]; exact hψA.differentiableAt.hasFDerivAt, hleft, fun y hy => (hR' (p,y) ⟨hp,hy⟩).2⟩

private lemma cm_hasDerivAt_pi {ι : Type*} [Fintype ι] {f : ℂ → ι → ℂ} {v : ι → ℂ} {t : ℂ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi := hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  convert hpi using 1
  ext i; simp

private lemma cm_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) :
    AnalyticAt ℂ (fun z => (M z).det) x := by
  have hEq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i : n, M z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hAn (σ i) i)

private lemma cm_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) (hDet : (M x).det ≠ 0) :
    ∀ i j : n, AnalyticAt ℂ (fun z => (M z)⁻¹ i j) x := by
  intro i j
  have hAdjAn : AnalyticAt ℂ (fun z => (M z).adjugate i j) x := by
    have hEq : (fun z => (M z).adjugate i j) =
        fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
      funext z; rw [Matrix.adjugate_apply]
    rw [hEq]
    refine cm_analyticAt_det fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hr]; exact hAn r c
  have hInvEq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hInvEq]
  exact ((cm_analyticAt_det hAn).inv hDet).fun_mul hAdjAn

private lemma cm_analyticAt_coordPartial {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x)
    (i : Index) : AnalyticAt ℂ (coordPartial i f) x := by
  have heq : coordPartial i f =ᶠ[𝓝 x] fun y => fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    have hsh : HasDerivAt (shift y i) (Pi.single i (1 : ℂ)) (0 : ℂ) := by
      refine cm_hasDerivAt_pi fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa [shift] using (hasDerivAt_const (0 : ℂ) (y j)).fun_add (hasDerivAt_id (0 : ℂ))
      · simpa [shift, hj] using hasDerivAt_const (0 : ℂ) (y j)
    have hfy : HasFDerivAt f (fderiv ℂ f y) (shift y i (0 : ℂ)) := by
      rw [CoordinateFields.shift_zero]; exact hy.differentiableAt.hasFDerivAt
    exact (hfy.comp_hasDerivAt (0 : ℂ) hsh).deriv
  exact ((((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : Point)).analyticAt
    (fderiv ℂ f x)).comp hf.fderiv) :
      AnalyticAt ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x).congr heq.symm

private lemma cm_analyticAt_ricci {g : MetricField} {x : Point}
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c) x := by
  have hConn : ∀ a b m : Index, AnalyticAt ℂ (fun y =>
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x :=
    fun a b m => ActualMetricCovariantSlotCommutator.analyticAt_connection g x hg hdet a b m
  have hCurv : ∀ a b c d : Index, AnalyticAt ℂ (fun y =>
      curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b c d) x := by
    intro a b c d
    unfold curvature raisedCurvature
    refine Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg d m).fun_mul ?_
    refine ((cm_analyticAt_coordPartial (hConn b c m) a).fun_sub
      (cm_analyticAt_coordPartial (hConn a c m) b)).fun_add ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((hConn a n m).fun_mul (hConn b c n)).fun_sub ((hConn b n m).fun_mul (hConn a c n))
  unfold WaveMetricGeometry.ricci
  refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ => ?_
  have hInv : AnalyticAt ℂ (fun y =>
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g y a d) x := by
    simpa only [ActualMetricCovariantSlotCommutator.ordinaryMetricInverse] using
      cm_analyticAt_inv hg hdet a d
  exact hInv.fun_mul (hCurv a b c d)

private theorem cm_pullback_comp_at (Ξ₁ Ξ₂ : Point → Point) (h : MetricField) (y : Point)
    (h₁ : DifferentiableAt ℂ Ξ₁ (Ξ₂ y)) (h₂ : DifferentiableAt ℂ Ξ₂ y) :
    ActualNonlinearMetricPullback.pullback (fun z => Ξ₁ (Ξ₂ z)) h y =
      ActualNonlinearMetricPullback.pullback Ξ₂ (ActualNonlinearMetricPullback.pullback Ξ₁ h) y := by
  have hjac : ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y =
      ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y) *
        ActualNonlinearMetricPullback.jacobian Ξ₂ y := by
    change LinearMap.toMatrix' (fderiv ℂ (Ξ₁ ∘ Ξ₂) y).toLinearMap =
      LinearMap.toMatrix' (fderiv ℂ Ξ₁ (Ξ₂ y)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ Ξ₂ y).toLinearMap
    rw [fderiv_comp y h₁ h₂]
    exact LinearMap.toMatrix'_comp (fderiv ℂ Ξ₁ (Ξ₂ y)).toLinearMap (fderiv ℂ Ξ₂ y).toLinearMap
  change (ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y)ᵀ * h (Ξ₁ (Ξ₂ y)) *
      ActualNonlinearMetricPullback.jacobian (fun z => Ξ₁ (Ξ₂ z)) y =
    (ActualNonlinearMetricPullback.jacobian Ξ₂ y)ᵀ *
      ((ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y))ᵀ * h (Ξ₁ (Ξ₂ y)) *
        ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ y)) *
      ActualNonlinearMetricPullback.jacobian Ξ₂ y
  rw [hjac, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma cmPullInv (f b : Point → Point) (g : MetricField) (y : Point)
    (hf : AnalyticAt ℂ f (b y)) (hb : AnalyticAt ℂ b y)
    (h : (fun z => f (b z)) =ᶠ[𝓝 y] id) :
    ActualNonlinearMetricPullback.pullback b (ActualNonlinearMetricPullback.pullback f g) y = g y := by
  rw [← cm_pullback_comp_at f b g y hf.differentiableAt hb.differentiableAt]
  have hj : ActualNonlinearMetricPullback.jacobian (fun z => f (b z)) y = 1 := by
    change LinearMap.toMatrix' (fderiv ℂ (fun z => f (b z)) y).toLinearMap = 1
    rw [h.fderiv_eq, (hasFDerivAt_id y).fderiv]
    exact LinearMap.toMatrix'_id
  unfold ActualNonlinearMetricPullback.pullback
  have he : f (b y) = y := h.self_of_nhds
  rw [hj, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact congrArg g he

private lemma cmBound {k : ℕ} {Ω₁ Ω_mid : Set (H1PassiveParameterV1 k)} {r_G : ℝ}
    {G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    (hC_mid_comp : IsCompact (closure Ω_mid)) (hC_mid_in : closure Ω_mid ⊆ Ω₁)
    (hr_G : 0 < r_G)
    (hG_an : ∀ i j, AnalyticOnNhd ℂ (fun p => G p i j) (Ω₁ ×ˢ Metric.ball (0 : Point) r_G))
    (hG_det : ∀ q ∈ Ω₁ ×ˢ Metric.ball (0 : Point) r_G,
      (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ Ω_mid ×ˢ Metric.ball (0 : Point) (r_G / 2),
      ∀ i j, ‖G q i j‖ ≤ B ∧ ‖(G q)⁻¹ i j‖ ≤ B := by
  let C_mid := closure Ω_mid
  let r_half : ℝ := r_G / 2
  have hBox_sub : C_mid ×ˢ Metric.closedBall (0 : Point) r_half ⊆ Ω₁ ×ˢ Metric.ball (0 : Point) r_G :=
    fun q hq => ⟨hC_mid_in hq.1, Metric.closedBall_subset_ball (by dsimp [r_half]; linarith) hq.2⟩
  have hBox_comp : IsCompact (C_mid ×ˢ Metric.closedBall (0 : Point) r_half) :=
    hC_mid_comp.prod (isCompact_closedBall (0 : Point) r_half)
  have hBG_ex : ∃ B_G : ℝ, 0 < B_G ∧
      ∀ q ∈ Ω_mid ×ˢ Metric.ball (0 : Point) r_half,
        ∀ i j : Index, ‖G q i j‖ ≤ B_G ∧ ‖(G q)⁻¹ i j‖ ≤ B_G := by
    have hbd1 : ∀ i j : Index, ∃ M : ℝ, ∀ q ∈ C_mid ×ˢ Metric.closedBall (0 : Point) r_half, ‖G q i j‖ ≤ M :=
      fun i j => hBox_comp.exists_bound_of_continuousOn
        (fun q hq => (hG_an i j q (hBox_sub hq)).continuousAt.continuousWithinAt)
    have hbd2 : ∀ i j : Index, ∃ M : ℝ, ∀ q ∈ C_mid ×ˢ Metric.closedBall (0 : Point) r_half, ‖(G q)⁻¹ i j‖ ≤ M :=
      fun i j => hBox_comp.exists_bound_of_continuousOn fun q hq =>
        (cm_analyticAt_inv (fun a' b' => hG_an a' b' q (hBox_sub hq))
          (hG_det q (hBox_sub hq)).1 i j).continuousAt.continuousWithinAt
    let B_G : ℝ := 1 + ∑ i : Index, ∑ j : Index,
      (max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose)
    have hBG_pos : 0 < B_G := by
      have : 0 ≤ ∑ i : Index, ∑ j : Index, (max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
      linarith
    refine ⟨B_G, hBG_pos, fun q hq i j => ?_⟩
    have hqC : q ∈ C_mid ×ˢ Metric.closedBall (0 : Point) r_half :=
      ⟨subset_closure hq.1, Metric.ball_subset_closedBall hq.2⟩
    have hle : max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose ≤
        ∑ a' : Index, ∑ b' : Index, (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose) := by
      have h1 : max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose ≤
          ∑ b' : Index, (max 0 (hbd1 i b').choose + max 0 (hbd2 i b').choose) :=
        Finset.single_le_sum (f := fun b' : Index => max 0 (hbd1 i b').choose + max 0 (hbd2 i b').choose)
          (fun b' _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ j)
      have h2 : ∑ b' : Index, (max 0 (hbd1 i b').choose + max 0 (hbd2 i b').choose) ≤
          ∑ a' : Index, ∑ b' : Index, (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose) :=
        Finset.single_le_sum
          (f := fun a' : Index => ∑ b' : Index, (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose))
          (fun a' _ => Finset.sum_nonneg fun b' _ => add_nonneg (le_max_left _ _) (le_max_left _ _))
          (Finset.mem_univ i)
      exact h1.trans h2
    have h1 := (hbd1 i j).choose_spec q hqC
    have h2 := (hbd2 i j).choose_spec q hqC
    have hBdef : B_G = 1 + ∑ a' : Index, ∑ b' : Index,
        (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose) := rfl
    constructor <;>
      linarith [hBdef, hle, h1, h2,
        le_max_left (0 : ℝ) (hbd1 i j).choose, le_max_right (0 : ℝ) (hbd1 i j).choose,
        le_max_left (0 : ℝ) (hbd2 i j).choose, le_max_right (0 : ℝ) (hbd2 i j).choose]
  exact hBG_ex

/-- Obtain a normal family by pulling the Einstein equation through
the joint exponential and integrate its initialized radial frame. -/
private lemma cmWindow (hExpJ : T_4_1_family_exponential_joint)
    (hFrame : T_4_1_family_radial_frame) {k : ℕ} {K Ω_mid : Set (H1PassiveParameterV1 k)}
    (Λ : H1PassiveParameterV1 k → ℂ) (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    {r_half B_G : ℝ} (hK : IsCompact K) (hΩ_mid_open : IsOpen Ω_mid)
    (hKU : K ⊆ Ω_mid) (hr_half : 0 < r_half)
    (hG_an : ∀ i j, AnalyticOnNhd ℂ (fun p => G p i j) (Ω_mid ×ˢ Metric.ball (0 : Point) r_half))
    (hG_det : ∀ q ∈ Ω_mid ×ˢ Metric.ball (0 : Point) r_half,
      (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i)
    (hBG : ∀ q ∈ Ω_mid ×ˢ Metric.ball (0 : Point) r_half,
      ∀ i j, ‖G q i j‖ ≤ B_G ∧ ‖(G q)⁻¹ i j‖ ≤ B_G)
    (hG_rec : ∀ p ∈ Ω_mid,
      G (p, 0) = FixedTangent.metric ∧ IsMarkedEinsteinGerm (Λ p) (fun x => G (p, x))) :
    ∃ (Ω : Set (H1PassiveParameterV1 k)) (d s w : ℝ)
      (N E : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ ψ : H1PassiveParameterV1 k × Point → Point),
      IsOpen Ω ∧ K ⊆ Ω ∧ Ω ⊆ Ω_mid ∧ Thm912ComplexNormalWindowV1 Ω Λ r_half d s w G N E φ ψ := by
  obtain ⟨ρ₁, K₁, hρ₁_pos, hρ₁_le, hExp⟩ := hExpJ r_half B_G hr_half
  obtain ⟨φ_exp, hφ_an, hgN_an, hφ_spec⟩ := hExp (H1PassiveParameterV1 k) Ω_mid G hΩ_mid_open
    hG_an (fun q hq => ⟨(hG_det q hq).2, (hG_det q hq).1, hBG q hq⟩)
  let gN : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ :=
    fun q => ActualNonlinearMetricPullback.pullback (fun z => φ_exp (q.1, z)) (fun z => G (q.1, z)) q.2
  have hB_N_pos : 0 < max 1 K₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 K₁)
  have hgN_normal : ∀ p ∈ Ω_mid,
      gN (p, 0) = FixedTangent.metric ∧
      IsMarkedNormalEinsteinOn (Λ p) (fun x => gN (p, x)) ρ₁ := by
    intro p hp
    have hsp := hφ_spec p hp
    have hGrec := hG_rec p hp
    have hD_refl : HasFDerivAt (fun z => φ_exp (p, z))
        (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
      convert hsp.2.1 using 1
      ext v; simp
    have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
        G (p, 0) * ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = FixedTangent.metric := by
      rw [OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one, hGrec.1]
    have hgN0 : gN (p, 0) = FixedTangent.metric :=
      ActualNonlinearMetricPullback.pullback_origin _ _ 0 (LinearEquiv.refl ℂ Point)
        hsp.1 hD_refl hGram
    have hG_ein_all : ∀ y ∈ Metric.ball (0 : Point) r_half, ∀ b c,
        WaveMetricGeometry.ricci (fun z => G (p, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => G (p, z))) y b c =
          Λ p * G (p, y) b c := by
      intro y hy b c
      have hAnL : AnalyticOnNhd ℂ (fun z => WaveMetricGeometry.ricci (fun u => G (p, u))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun u => G (p, u))) z b c)
          (Metric.ball 0 r_half) := fun z hz =>
        have hzG : (p, z) ∈ Ω_mid ×ˢ Metric.ball (0 : Point) r_half :=
          ⟨hp, hz⟩
        cm_analyticAt_ricci
          (fun i j => (hG_an i j (p, z) hzG).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
          (hG_det (p, z) hzG).1 b c
      have hAnR : AnalyticOnNhd ℂ (fun z => Λ p * G (p, z) b c) (Metric.ball 0 r_half) :=
        fun z hz => analyticAt_const.fun_mul
          ((hG_an b c (p, z) ⟨hp, hz⟩).comp_of_eq
            (analyticAt_const.prod analyticAt_id) rfl)
      have hev : (fun z => WaveMetricGeometry.ricci (fun u => G (p, u))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun u => G (p, u))) z b c) =ᶠ[𝓝 (0 : Point)]
          (fun z => Λ p * G (p, z) b c) := by
        filter_upwards [hGrec.2.2.2.2] with z hz; exact hz b c
      exact hAnL.eqOn_of_preconnected_of_eventuallyEq hAnR (convex_ball 0 r_half).isPreconnected
        (Metric.mem_ball_self hr_half) hev hy
    have hNorm : IsMarkedNormalEinsteinOn (Λ p) (fun x => gN (p, x)) ρ₁ := by
      refine ⟨hρ₁_pos, hgN0, fun x hx => ?_⟩
      have hxs := hsp.2.2 x hx
      have hφxG : (p, φ_exp (p, x)) ∈ Ω_mid ×ˢ Metric.ball (0 : Point) r_half :=
        ⟨hp, hxs.2.1⟩
      have hgN_an_x : ∀ i j, AnalyticAt ℂ (fun z => gN (p, z) i j) x := fun i j =>
        (hgN_an i j (p, x) ⟨hp, hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hgN_sym_x : ∀ i j, gN (p, x) i j = gN (p, x) j i :=
        ActualNonlinearMetricPullback.pullback_symmetric_at _ _ x (hG_det (p, φ_exp (p, x)) hφxG).2
      have hG_an_φx : ∀ i j, AnalyticAt ℂ (fun z => G (p, z) i j) (φ_exp (p, x)) := fun i j =>
        (hG_an i j (p, φ_exp (p, x)) hφxG).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hG_sym_φx : ∀ᶠ z in 𝓝 (φ_exp (p, x)), ∀ i j, G (p, z) i j = G (p, z) j i := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxs.2.1] with z hz
        exact (hG_det (p, z) ⟨hp, hz⟩).2
      have hEin_x : ∀ b c, WaveMetricGeometry.ricci (fun z => gN (p, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => gN (p, z))) x b c =
          Λ p * gN (p, x) b c := fun b c =>
        ActualRicciCoordinateNaturality.einstein_pullback (fun z => φ_exp (p, z)) (fun z => G (p, z)) x
          hxs.1 hG_an_φx hG_sym_φx hxs.2.2.1 (Λ p) (hG_ein_all (φ_exp (p, x)) hxs.2.1) b c
      exact ⟨hgN_an_x, hxs.2.2.1, hgN_sym_x, hEin_x, hxs.2.2.2.2⟩
    exact ⟨hgN0, hNorm⟩

  obtain ⟨d, hd, hdρ, hframe⟩ := hFrame ρ₁ K₁ hρ₁_pos
  obtain ⟨E, hEan, hE⟩ := hframe (H1PassiveParameterV1 k) Ω_mid gN hΩ_mid_open hgN_an
    (fun q hq =>
      let hn := (hgN_normal q.1 hq.1).2.2.2 q.2 hq.2
      ⟨hn.2.2.1, hn.2.1, ((hφ_spec q.1 hq.1).2.2 q.2 hq.2).2.2.2.1⟩)
  obtain ⟨Ω, s, w, ψ, hΩ, hKΩ, hΩU, hs, hsd, hw, hwd, hψ, hInv⟩ :=
    cmInverse hK hΩ_mid_open hKU hd
      (hφ_an.mono fun _ hq => ⟨hq.1, Metric.ball_subset_ball hdρ hq.2⟩)
      (fun p hp => ⟨(hφ_spec p hp).1, (hφ_spec p hp).2.1⟩)
  have hsub : Ω ×ˢ Metric.ball (0 : Point) d ⊆ Ω_mid ×ˢ Metric.ball (0 : Point) ρ₁ :=
    fun _ hq => ⟨hΩU hq.1, Metric.ball_subset_ball hdρ hq.2⟩
  refine ⟨Ω, d, s, w, gN, E, φ_exp, ψ, hΩ, hKΩ, hΩU, hd, hdρ.trans hρ₁_le, hs, hsd, hw, hwd,
    fun i j => ⟨cmPoint ((hgN_an i j).mono hsub),
      cmPoint ((hEan i j).mono fun _ hq => ⟨hΩU hq.1, hq.2⟩)⟩,
    cmPoint (hφ_an.mono hsub), cmPoint hψ, ⟨max 1 K₁, hB_N_pos, ?_⟩, fun p hp => ?_⟩
  · intro q hq i j
    have hq' := hsub hq
    have hB := ((hφ_spec q.1 hq'.1).2.2 q.2 hq'.2).2.2.2.1 i j
    exact ⟨hB.1.trans (le_max_right _ _), hB.2.trans (le_max_right _ _)⟩
  have hpm := hΩU hp
  let f := fun x => φ_exp (p, x)
  let b := fun y => ψ (p, y)
  let g := fun x => G (p, x)
  let h := fun x => gN (p, x)
  let e := fun x => E (p, x)
  have hN := hgN_normal p hpm
  have hNd : IsMarkedNormalEinsteinOn (Λ p) h d :=
    ⟨hd, hN.1, fun x hx => hN.2.2.2 x (Metric.ball_subset_ball hdρ hx)⟩
  have hEd : IsRadialFrameOn h d e := hE p hpm hN.1
  obtain ⟨hb0, hbD, hl, hr⟩ := hInv p hp
  have hφ := hφ_spec p hpm
  have hfA : AnalyticOnNhd ℂ f (Metric.ball 0 d) :=
    fun x hx => (hφ.2.2 x (Metric.ball_subset_ball hdρ hx)).1
  have hbA : AnalyticOnNhd ℂ b (Metric.ball 0 s) := fun y hy =>
    (hψ (p,y) ⟨hp,hy⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hback : ∀ y ∈ Metric.ball (0 : Point) s, ActualNonlinearMetricPullback.pullback b h y = g y :=
    fun y hy => cmPullInv f b g y (hfA (b y) (hr y hy).1) (hbA y hy)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => (hr z hz).2)
  refine ⟨hNd, hEd, ?_,
    fun x hx => ⟨(hφ.2.2 x (Metric.ball_subset_ball hdρ hx)).2.1, rfl⟩,
    fun x hx => (hl x hx).1,
    fun y hy => ⟨(hr y hy).1, (hr y hy).2, hback y hy⟩⟩
  refine ⟨⟨hw, hNd.2.1, fun x hx => hNd.2.2 x (Metric.ball_subset_ball hwd hx)⟩,
    ⟨hEd.1, fun x hx => hEd.2 x (Metric.ball_subset_ball hwd hx)⟩,
    hfA 0 (Metric.mem_ball_self hd), hφ.1, hφ.2.1, hbA 0 (Metric.mem_ball_self hs), hb0, hbD,
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hw) (fun x hx => (hl x hx).2),
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hs) (fun y hy => (hr y hy).2),
    fun x hx => ?_⟩
  exact ⟨hfA x (Metric.ball_subset_ball hwd hx), hbA (f x) (hl x hx).1, (hl x hx).2,
    EventuallyEq.rfl, Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hl x hx).1) hback⟩

/-- Apply uniqueness over the original recovered germ itself. The
canonical representative can differ away from its mark, so its two
pullback laws must first be transferred to the given metric. -/
private lemma cmCanon (hUniq : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {g h e : MetricField} {f b : Point → Point} {w : ℝ}
    {M : J6eCanonicalModelData Λ} (hg : IsMarkedEinsteinGerm Λ g)
    (hM : IsValidJ6eCanonicalModelData Λ g M)
    (hc : IsCanonicalNormalChartOf Λ g h w e f b) :
    Thm912SameCanonicalFieldsV1 M g h e f b := by
  have he : M.g_can =ᶠ[𝓝 (0 : Point)] g := hM.1
  have hcan : IsCanonicalNormalChartOf Λ M.g_can M.hN_can M.ρ_can M.E_can M.φ_can M.ψ_can :=
    hM.2.2.2.2.2.1.1
  obtain ⟨hn, hE, hf, hf0, hfD, hb, hb0, hbD, _, _, hlo⟩ := hc
  obtain ⟨hn', hE', hf', hf0', hfD', hb', hb0', hbD', _, _, hlo'⟩ := hcan
  obtain ⟨_, _, _, hp, hi⟩ := hlo 0 (Metric.mem_ball_self hn.1)
  obtain ⟨_, _, _, hp', hi'⟩ := hlo' 0 (Metric.mem_ball_self hn'.1)
  rw [hf0] at hi
  rw [hf0'] at hi'
  have ht : Tendsto M.φ_can (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hf0'] using hf'.continuousAt.tendsto
  have he' : ActualNonlinearMetricPullback.pullback M.φ_can g =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback M.φ_can M.g_can := by
    filter_upwards [ht.eventually he] with x hx
    unfold ActualNonlinearMetricPullback.pullback
    rw [hx]
  obtain ⟨hnEq, hfEq, hbEq, heEq⟩ := (hUniq.1 Λ g hg).2 h M.hN_can w M.ρ_can e M.E_can
    f b M.φ_can M.ψ_can hn hE hn' hE' hf hf0 hfD hp hb hb0 hbD hi
    hf' hf0' hfD' (he'.trans hp') hb' hb0' hbD' (hi'.trans he)
  exact ⟨cmMatrix he.symm, cmMatrix hnEq, cmMatrix heEq, cmGerm hfEq, cmGerm hbEq⟩

/-- Shrink only around the full retained compact. Use the decoded
family of the original selections, then the canonical uniqueness and
the all-roots comparison with that same recovered metric. -/
theorem S_9_12_complex_metric_representatives_v1_projective_v1_v1
    (hSel : T_9_12_original_selections_at_v2_projective_v1)
    (hRoots : T_9_12_every_retained_root_v2_projective_v1)
    (hExp : T_4_1_family_exponential_joint)
    (hFrame : T_4_1_family_radial_frame)
    (hUniq : T_8_3_general_germ_physical_hom_v1) :
    T_9_12_complex_metric_representatives_v1_projective_v1 := by
  intro P pick Can β hOld hShared
  obtain ⟨hCan, hGerm, hValid⟩ := hShared.1
  have hOrig := hSel P pick Can β hOld hCan hGerm hValid
  intro k ι V E U C α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F
  let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
  let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
  have hK : IsCompact K := F.base.parameter_compact.prod (isCompact_closedBall _ _)
  obtain ⟨_, _, _, hsky, _, Ω₁, r₁, G, _, _, hU, hKU, hcompact, hr₁, hbox, hGa, hGd, hLa, hRec, _⟩ :=
    hOrig.2.2 a Tin Rrad D L O sites F
  obtain ⟨V₀, hV, hKV, hcl⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  have hcomp := hcompact.of_isClosed_subset isClosed_closure (hcl.trans subset_closure)
  have hVU : V₀ ⊆ Ω₁ := subset_closure.trans hcl
  let r := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  have hsub : V₀ ×ˢ Metric.ball (0 : Point) r ⊆ Ω₁ ×ˢ Metric.ball (0 : Point) r₁ :=
    fun _ hq => ⟨hVU hq.1, Metric.ball_subset_ball (half_le_self hr₁.le) hq.2⟩
  obtain ⟨B, hB, hBd⟩ := cmBound hcomp hcl hr₁ hGa hGd
  obtain ⟨Ω, d, s, w, N, E₀, φ, ψ, hopen, hret, hΩV, hwindow⟩ :=
    cmWindow hExp hFrame Λ G hK hV hKV hr (fun i j => (hGa i j).mono hsub)
      (fun q hq => hGd q (hsub hq)) hBd
      (fun p hp => ⟨(hRec p (hVU hp)).1, (hRec p (hVU hp)).2.2.1⟩)
  have hΩU := hΩV.trans hVU
  have hsky' : Ω ×ˢ Metric.ball (0 : Point) r ⊆ F.skyParent :=
    fun _ hq => hsky (hbox (hsub ⟨hΩV hq.1, hq.2⟩))
  have hpar : Ω ⊆ F.param := fun p hp =>
    (F.skyParent_subset (hsky' (show (p, (0 : Point)) ∈ Ω ×ˢ Metric.ball (0 : Point) r from
      ⟨hp, Metric.mem_ball_self hr⟩))).2.1
  refine ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, hopen, hret,
    hcomp.of_isClosed_subset isClosed_closure (closure_mono hΩV), hpar, hr, hsky',
    cmParam (hLa.mono hΩU), fun i j => cmPoint ((hGa i j).mono fun _ hq =>
      hsub ⟨hΩV hq.1, hq.2⟩), ⟨B, hB, ?_⟩, hwindow, fun p hp => ?_⟩
  · intro q hq
    have hq' : q ∈ V₀ ×ˢ Metric.ball (0 : Point) r := ⟨hΩV hq.1, hq.2⟩
    obtain ⟨hd, hs⟩ := hGd q (hsub hq')
    exact ⟨hd, fun i j => ⟨hs i j, hBd q hq' i j⟩⟩
  let g : MetricField := fun x => G (p, x)
  let Q := O p.1 p.2
  have hQ : IsIndependentOperatorObjectV2 (Λ p) Q := F.base.fibre p (F.param_subset (hpar hp))
  obtain ⟨_, hRg, hg, hAll⟩ := hRec p (hΩU hp)
  have hchart := (hwindow.2.2.2.2.2.2.2.2.2.2 p hp).2.2.1
  refine ⟨hRg, fun g' h' => cmMatrix (hAll g' h'), hQ, hg,
    cmCanon hUniq hg (hCan (Λ p) g hg) hchart, ?_, ?_⟩
  · intro root
    let Bp := β (Λ p) Q root hQ
    have heq := hAll Bp.gE (hValid (Λ p) Q root hQ).1
    exact ⟨cmMatrix heq, hGerm (Λ p) g Bp.gE hg Bp.hgE heq⟩
  · intro hpK
    have hrp := (hRoots P pick Can β hOld hShared F).1 p hpK
    exact ⟨hrp.1, hrp.2 g hRg hg⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
