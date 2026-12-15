module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_isometry_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix




open ActualNonlinearMetricPullback ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualPointMarkedScalarProjection
set_option maxHeartbeats 1200000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

private theorem inverse (p : GenerationParam k) (g : R4Base k → MPt)
    (ha : AnalyticAt ℂ g (p,0))
    (h : ∀ᶠ q in 𝓝 p, g (q,0) = 0 ∧
      HasFDerivAt (fun x => g (q,x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    ∃ r : R4Base k → MPt, AnalyticAt ℂ r (p,0) ∧
      ∀ᶠ q in 𝓝 p, r (q,0) = 0 ∧ AnalyticAt ℂ (fun x => r (q,x)) 0 ∧
        (fun x => g (q,r (q,x))) =ᶠ[𝓝 (0 : MPt)] (fun x => x) := by
  let o : R4Base k := (p,0)
  let D := fderiv ℂ g o
  have hori : HasFDerivAt (fun q => g (q,0)) (0 : GenerationParam k →L[ℂ] MPt) p :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : MPt) p).congr_of_eventuallyEq (h.mono fun _ hh => hh.1)
  have e : D = ContinuousLinearMap.snd ℂ (GenerationParam k) MPt := by
    have hL := (ha.differentiableAt.hasFDerivAt.comp p
      (f := fun q : GenerationParam k => (q,(0 : MPt))) (hasFDerivAt_prodMk_left p 0)).unique hori
    have hR := (ha.differentiableAt.hasFDerivAt.comp 0
      (f := fun x : MPt => (p,x)) (hasFDerivAt_prodMk_right p 0)).unique h.self_of_nhds.2
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    have e1 : D (a,0) = 0 :=
      congrArg (fun H : GenerationParam k →L[ℂ] MPt => H a) hL
    have e2 : D (0,b) = b := congrArg (fun H : MPt →L[ℂ] MPt => H b) hR
    change D (a,b) = b
    calc
      D (a,b) = D ((a,0) + (0,b)) := by simp
      _ = b := by rw [map_add,e1,e2,zero_add]
  let A (t : R4Base k) := (t.1,g t)
  have aa : AnalyticAt ℂ A o := analyticAt_fst.prod ha
  let E := ContinuousLinearEquiv.refl ℂ (R4Base k)
  have hd : HasFDerivAt A E.toContinuousLinearMap o := by
    have et : E.toContinuousLinearMap = (ContinuousLinearMap.fst ℂ (GenerationParam k) MPt).prod D :=
      by rw [e]; exact ContinuousLinearMap.ext fun _ => rfl
    rw [et]
    exact hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A E.toContinuousLinearMap o :=
    hd.fderiv ▸ aa.hasStrictFDerivAt
  let u := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ u.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ u.symm (A o) := u.analyticAt_symm' h0 aa hd.fderiv
  have hzero : A o = o := Prod.ext rfl h.self_of_nhds.1
  have ht : o ∈ u.target := hzero ▸ (show A o ∈ u.target from u.map_source h0)
  rw [hzero] at hg
  let r (t : R4Base k) := (u.symm t).2
  have hr : AnalyticAt ℂ r o := analyticAt_snd.comp hg
  refine ⟨r,hr,?_⟩
  have co : Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 o) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [h,co.eventually (u.open_source.mem_nhds h0),
    co.eventually (u.open_target.mem_nhds ht),co.eventually hr.eventually_analyticAt] with q hq hs ht' hqa
  have fq : u (q,0) = (q,0) := Prod.ext rfl hq.1
  have rq := u.left_inv hs
  rw [fq] at rq
  refine ⟨congrArg Prod.snd rq,hqa.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  have c : Tendsto (fun x => (q,x)) (𝓝 (0 : MPt)) (𝓝 (q,0)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (u.open_target.mem_nhds ht')] with x hx
  have ur : A (u.symm (q,x)) = (q,x) := u.right_inv hx
  have e : (u.symm (q,x)).1 = q := congrArg Prod.fst ur
  have w : (q,r (q,x)) = u.symm (q,x) := Prod.ext e.symm rfl
  rw [w]
  exact congrArg Prod.snd ur

private theorem box (p : GenerationParam k) (g : GenerationParam k → MetricField)
    (ha : ∀ i j, AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 i j) (p,0))
    (hb : ∀ᶠ t : R4Base k in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) :
    ∃ r M : ℝ, 0 < r ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y : R4Base k => g y.1 y.2 i j)
        (ball p r ×ˢ ball (0 : MPt) r)) ∧
      ∀ y ∈ ball p r ×ˢ ball (0 : MPt) r,
        (∀ i j, g y.1 y.2 i j = g y.1 y.2 j i) ∧ (g y.1 y.2).det ≠ 0 ∧
        ∀ i j, ‖g y.1 y.2 i j‖ ≤ M ∧ ‖(g y.1 y.2)⁻¹ i j‖ ≤ M := by
  let v (i : FixedTangent.Index × FixedTangent.Index) :=
    max ‖g p 0 i.1 i.2‖ ‖(g p 0)⁻¹ i.1 i.2‖ + 1
  obtain ⟨M,hM⟩ := (Set.finite_range v).bddAbove
  have hh : ∀ᶠ t : R4Base k in 𝓝 (p,0), ∀ i j, AnalyticAt ℂ
      (fun y : R4Base k => g y.1 y.2 i j) t ∧
        ‖g t.1 t.2 i j‖ ≤ M ∧ ‖(g t.1 t.2)⁻¹ i j‖ ≤ M := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hm : max ‖g p 0 i j‖ ‖(g p 0)⁻¹ i j‖ < M :=
      lt_of_lt_of_le (lt_add_one _) (hM (mem_range_self (f := v) (i,j)))
    have hg : AnalyticAt ℂ (fun y : R4Base k => (g y.1 y.2)⁻¹ i j) (p,0) :=
      AnalyticMatrixInverse.analyticAt_inverse_component (fun t : R4Base k => g t.1 t.2) ha hb.self_of_nhds.1 i j
    filter_upwards [(ha i j).eventually_analyticAt,
      (ha i j).continuousAt.norm.eventually (gt_mem_nhds (max_lt_iff.mp hm).1),
      hg.continuousAt.norm.eventually (gt_mem_nhds (max_lt_iff.mp hm).2)] with t h a b
    exact ⟨h,le_of_lt a,le_of_lt b⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hb.and hh)
  have box' : ball p r ×ˢ ball (0 : MPt) r ⊆ ball (p,(0 : MPt)) r := by
    intro t ht
    exact (show dist t (p,0) < r from by
      rw [Prod.dist_eq]; exact max_lt ht.1 ht.2)
  refine ⟨r,M,hr,fun i j y hy => ((sub (box' hy)).2 i j).1,?_⟩
  intro y hy
  have h := sub (box' hy)
  exact ⟨h.1.2,h.1.1,fun i j => (h.2 i j).2⟩

private theorem normal (Λ : ℂ) (g : MetricField) (χ : Point → Point)
    (marked : IsMarkedEinsteinGerm Λ g) (hχ : AnalyticAt ℂ χ 0)
    (hχ0 : χ 0 = 0) (hd : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0) :
    IsMarkedEinsteinGerm Λ (pullback χ g) := by
  obtain ⟨hg, hSym, hMark, hEinstein⟩ := marked
  let E := LinearEquiv.refl ℂ Point
  have hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix E = metric := by
    rw [show ActualMarkedMetricTaylor.frameMatrix E = 1 from
      OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hMark]
  have hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rwa [show E.toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point from ContinuousLinearMap.ext (fun _ => rfl)]
  have hA := pullback_analytic χ hχ g 0 hχ0 hg
  have hAtMark := pullback_origin χ g 0 E hχ0 hD hGram
  have hs := pullback_symmetric_germ χ hχ g 0 hχ0 hSym
  have hdetNear := pullback_det_germ χ hχ g 0 E hχ0 hg hD hGram
  refine ⟨hA, hs, hAtMark, ?_⟩
  have ht : Tendsto χ (𝓝 (0 : Point)) (𝓝 0) := by
    simpa only [hχ0] using hχ.continuousAt.tendsto
  have hAn : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, AnalyticAt ℂ (fun y => g y i j) x :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hg i j).eventually_analyticAt))
  filter_upwards [hχ.eventually_analyticAt, ht.eventually hAn, ht.eventually hSym.eventually_nhds,
    hdetNear, ht.eventually hEinstein] with x hχx hAnx hSymx hdx hRicx
  exact ActualRicciCoordinateNaturality.einstein_pullback χ g x hχx hAnx hSymx hdx Λ hRicx

private theorem back (g : MetricField) (χ ψ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = 0)
    (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hRight : (fun x => χ (ψ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    IsFixedMarkIsometryVia ψ g (pullback χ g) := by
  have hDχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) (ψ 0) := by rwa [hψ0]
  have hf := (hDχ.comp 0 hψ.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun x => χ (ψ x)) 0 =
    (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) at hf
  have hId : fderiv ℂ (fun x : Point => x) 0 = ContinuousLinearMap.id ℂ Point :=
    (hasFDerivAt_id (0 : Point)).fderiv
  rw [ContinuousLinearMap.id_comp, hRight.fderiv_eq, hId] at hf
  have hDψ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0 := by
    rw [hf]
    exact hψ.differentiableAt.hasFDerivAt
  exact ⟨hψ, hψ0, hDψ,
    (OriginalAnalyticFormalRealization.pullback_comp_germ ψ χ g hψ hψ0 hχ).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id (fun x => χ (ψ x)) g hRight)⟩

private def IsNormalChart (g : MetricField) (χ : Point → Point) : Prop :=
  AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 ∧
    ∀ᶠ x in 𝓝 (0 : Point), ∀ p : Index,
      (∑ a : Index, ∑ b : Index,
        connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b p *
          x a * x b) = 0

private theorem prep (chart : T_4_1_family_exponential_joint)
    (p : GenerationParam k) (g : GenerationParam k → MetricField)
    (ha : ∀ i j, AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 i j) (p,0))
    (hb : ∀ᶠ t : R4Base k in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) :
    ∃ χ : R4Base k → MPt, AnalyticAt ℂ χ (p,0) ∧
      ∀ᶠ q in 𝓝 p, IsNormalChart (g q) (fun x => χ (q,x)) := by
  obtain ⟨r,M,hr,a,b⟩ := box p g ha hb
  obtain ⟨s,_,hs,_,ch⟩ := chart r M hr
  obtain ⟨χ,hχ,_,hc⟩ := ch (GenerationParam k) (ball p r)
    (fun t => g t.1 t.2) isOpen_ball a b
  refine ⟨χ,hχ _ ⟨mem_ball_self hr,mem_ball_self hs⟩,?_⟩
  filter_upwards [ball_mem_nhds p hr] with q hq
  have h := hc q hq
  refine ⟨(h.2.2 0 (mem_ball_self hs)).1,h.1,h.2.1,?_⟩
  filter_upwards [ball_mem_nhds (0 : MPt) hs] with x hx
  exact (h.2.2 x hx).2.2.2.2

private theorem compareAt
    (normalUnique : T_a_4_formal_marked_normal_uniqueness)
    (recordInvariant : T_4_1_record_fixed_mark_invariant)
    (Λ : ℂ) (g₁ g₂ : MetricField)
    (h₁ : IsMarkedEinsteinGerm Λ g₁) (h₂ : IsMarkedEinsteinGerm Λ g₂)
    (plus : germPlusRecord Λ g₁ = germPlusRecord Λ g₂)
    (minus : germMinusRecord Λ g₁ = germMinusRecord Λ g₂)
    (χ₁ χ₂ ψ₁ : Point → Point) (a : IsNormalChart g₁ χ₁) (b : IsNormalChart g₂ χ₂)
    (h0 : ψ₁ 0 = 0) (hpa : AnalyticAt ℂ ψ₁ 0)
    (hinv : (fun x => χ₁ (ψ₁ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    IsFixedMarkIsometryVia (χ₂ ∘ ψ₁) g₁ g₂ := by
  obtain ⟨hχ₁,hχ₁0,hD₁,hRad₁⟩ := a
  obtain ⟨hχ₂,hχ₂0,hD₂,hRad₂⟩ := b
  have hM₁ := normal Λ g₁ χ₁ h₁ hχ₁ hχ₁0 hD₁
  have hM₂ := normal Λ g₂ χ₂ h₂ hχ₂ hχ₂0 hD₂
  let m₁ := pullback χ₁ g₁
  let m₂ := pullback χ₂ g₂
  obtain ⟨hp₁, hm₁⟩ := recordInvariant Λ m₁ g₁ hM₁ h₁ ⟨χ₁, hχ₁, hχ₁0, hD₁, EventuallyEq.rfl⟩
  obtain ⟨hp₂, hm₂⟩ := recordInvariant Λ m₂ g₂ hM₂ h₂ ⟨χ₂, hχ₂, hχ₂0, hD₂, EventuallyEq.rfl⟩
  have hp := hp₁.trans (plus.trans hp₂.symm)
  have hm := hm₁.trans (minus.trans hm₂.symm)
  obtain ⟨a₁, s₁, z₁, e₁⟩ := id hM₁
  obtain ⟨a₂, s₂, z₂, e₂⟩ := id hM₂
  have hEq : m₁ =ᶠ[𝓝 (0 : Point)] m₂ :=
    normalUnique.2.2 m₁ m₂ Λ a₁ a₂ s₁ s₂ z₁ z₂ e₁ e₂ hRad₁ hRad₂
      (fun r => Prod.ext (congrFun hp r) (congrFun hm r))
  obtain ⟨hψ,hψ0,hDψ,hBack⟩ := back g₁ χ₁ ψ₁ hχ₁ hpa h0 hD₁ hinv
  refine ⟨hχ₂.comp_of_eq hψ hψ0, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hψ0, hχ₂0]
  · have hDχ : HasFDerivAt χ₂ (ContinuousLinearMap.id ℂ Point) (ψ₁ 0) := by rwa [hψ0]
    simpa only [ContinuousLinearMap.id_comp] using hDχ.comp 0 hDψ
  · exact (OriginalAnalyticFormalRealization.pullback_comp_germ ψ₁ χ₂ g₂ hψ hψ0 hχ₂).trans
      ((OriginalAnalyticFormalRealization.pullback_congr_germ ψ₁ m₂ m₁ hψ hψ0 hEq.symm).trans hBack)

theorem S_8_1_marked_isometry_family_v4_v1
    (chart : T_4_1_family_exponential_joint)
    (normalUnique : T_a_4_formal_marked_normal_uniqueness)
    (recordInvariant : T_4_1_record_fixed_mark_invariant) :
    T_8_1_marked_isometry_family_v4 := by
  intro k p l g h ag ah bg bh hm
  obtain ⟨χ,a,c⟩ := prep chart p g ag bg
  obtain ⟨η,b,d⟩ := prep chart p h ah bh
  obtain ⟨ψ,e,r⟩ := inverse p χ a (c.mono fun _ hc => ⟨hc.2.1,hc.2.2.1⟩)
  refine ⟨fun t => η (t.1,ψ t), b.comp_of_eq (analyticAt_fst.prod e)
    (Prod.ext rfl r.self_of_nhds.1),?_⟩
  filter_upwards [c,d,r,hm] with q a' b' hr hq
  exact compareAt normalUnique recordInvariant (l q) (g q) (h q) hq.1 hq.2.1 hq.2.2.1
    hq.2.2.2 _ _ _ a' b' hr.1 hr.2.1 hr.2.2

end ProjectiveTwistorEinsteinGerms.Cards
