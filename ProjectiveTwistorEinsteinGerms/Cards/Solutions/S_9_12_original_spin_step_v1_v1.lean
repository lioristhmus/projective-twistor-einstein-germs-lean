module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_spin_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_isometry_hom_v1
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem gr_jacobian_eq_of_hasFDerivAt (F : Point → Point) (M : Matrix Index Index ℂ)
    (x : Point) (hDF : HasFDerivAt F (Matrix.toLin' M).toContinuousLinearMap x) :
    ActualNonlinearMetricPullback.jacobian F x = M := by
  change LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap = M
  rw [hDF.fderiv]
  exact LinearMap.toMatrix'_toLin' M

private theorem gr_hasFDerivAt_jacobian (F : Point → Point) (x : Point)
    (hF : DifferentiableAt ℂ F x) :
    HasFDerivAt F (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap
      x := by
  have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap =
      fderiv ℂ F x := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap).mulVec v = fderiv ℂ F x v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
  rw [hclm]
  exact hF.hasFDerivAt
private theorem gr_radial_pushforward
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ)
    (Eg Eh : Point → Matrix Index Index ℂ)
    (Ξ : Point → Point) (A : FullSpinGroup.Spin)
    (b : Point) (S : ℝ → FullSpinGroup.Spin)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hEg : IsRadialFrameOn g ρg Eg)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (hIso : IsPhysicalSpinIsometry g h ρh Eh Ξ A)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) • b ∈ Metric.ball (0 : Point) ρg ∧
      AnalyticAt ℂ Ξ ((t : ℂ) • b) ∧
      Ξ ((t : ℂ) • b) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ h =ᶠ[𝓝 ((t : ℂ) • b)] g)
    (hS_push : IsSpinTransportAlong h Eh (fun t => Ξ ((t : ℂ) • b))
      (fun t => (ActualNonlinearMetricPullback.jacobian Ξ ((t : ℂ) • b)).mulVec b) S) :
    IsDoubleShift h ρh Eh (Ξ 0) (FullSpinGroup.vectorAction A b) (Ξ b) (S 1) ∧
    ActualNonlinearMetricPullback.jacobian Ξ b * Eg b =
      Eh (Ξ b) * FullSpinGroup.vectorMatrix (S 1 * A) := by
  have hb_mem : b ∈ Metric.ball (0 : Point) ρg := by
    have h1 := (hseg 1 ⟨zero_le_one, le_rfl⟩).1
    rw [Complex.ofReal_one, one_smul] at h1
    exact h1
  have hrad := hSP1.2.2.2.2.1 Λ g ρg Eg b hg hEg hb_mem
  have hgeo_g : IsGeodesicSegment g ρg 0 b (fun t => (t : ℂ) • b) (fun _ => b) := hrad.2.1
  have hspin_g : IsSpinTransportAlong g Eg (fun t => (t : ℂ) • b) (fun _ => b) (fun _ => 1) :=
    hrad.2.2.1
  have hpush_geo0 := hPA1.2.1 Λ g h ρg ρh Ξ hg hh (fun t => (t : ℂ) • b) (fun _ => b)
    (by simpa only [Complex.ofReal_zero, zero_smul] using hgeo_g)
    (fun t ht => (hseg t ht).2)
  have hJ0 : ActualNonlinearMetricPullback.jacobian Ξ 0 = Eh (Ξ 0) * FullSpinGroup.vectorMatrix A :=
    gr_jacobian_eq_of_hasFDerivAt Ξ _ 0 hIso.2.2.1
  have hpush_geo : IsGeodesicSegment h ρh (Ξ 0)
      ((Eh (Ξ 0)).mulVec (FullSpinGroup.vectorAction A b))
      (fun t => Ξ ((t : ℂ) • b))
      (fun t => (ActualNonlinearMetricPullback.jacobian Ξ ((t : ℂ) • b)).mulVec b) := by
    have hinit_v : (ActualNonlinearMetricPullback.jacobian Ξ (((0 : ℝ) : ℂ) • b)).mulVec b =
        (Eh (Ξ 0)).mulVec (FullSpinGroup.vectorAction A b) := by
      rw [Complex.ofReal_zero, zero_smul, hJ0]
      change (Eh (Ξ 0) * FullSpinGroup.vectorMatrix A).mulVec b =
        (Eh (Ξ 0)).mulVec ((FullSpinGroup.vectorMatrix A).mulVec b)
      rw [Matrix.mulVec_mulVec]
    rw [Complex.ofReal_zero, zero_smul] at hpush_geo0
    rw [← hinit_v, Complex.ofReal_zero, zero_smul]
    exact hpush_geo0
  have hMg_vec := (hSP1.2.2.1 Λ g ρg Eg (fun t => (t : ℂ) • b) (fun _ => b) hg hEg
    (fun t ht => (hseg t ht).1) continuousOn_const).1 (fun _ => 1) hspin_g
  have hMg_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun s : ℝ => Eg ((s : ℂ) • b) m k)
        (-(∑ p : Index, ∑ q : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            ((t : ℂ) • b) p q m * b p * Eg ((t : ℂ) • b) q k))
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht m k
    have hd := hMg_vec.2 t ht m k
    simpa only [FullSpinGroup.vectorMatrix_one, Matrix.mul_one] using hd
  have hinit_M : ActualNonlinearMetricPullback.jacobian Ξ (((0 : ℝ) : ℂ) • b) *
      Eg (((0 : ℝ) : ℂ) • b) = Eh (Ξ (((0 : ℝ) : ℂ) • b)) * FullSpinGroup.vectorMatrix A := by
    rw [Complex.ofReal_zero, zero_smul, hJ0, hEg.1, Matrix.mul_one]
  have hpar := hPA1.2.2.1 Λ g h ρg ρh Eh Ξ (fun t => (t : ℂ) • b) (fun _ => b)
    (fun t => Eg ((t : ℂ) • b)) S A hg hh hEh
    (fun t ht => ⟨(hseg t ht).1, (hgeo_g.2.2 t ht).2.1, (hseg t ht).2.1,
      (hseg t ht).2.2.1, (hseg t ht).2.2.2⟩)
    continuousOn_const hMg_ode hS_push hinit_M 1 ⟨zero_le_one, le_rfl⟩
  rw [Complex.ofReal_one, one_smul] at hpar
  exact ⟨⟨hIso.2.1, _, _, S, hpush_geo, hS_push, by rw [Complex.ofReal_one, one_smul], rfl⟩, hpar⟩

open ActualNonlinearMetricPullback

private theorem jacComp {F G : Point → Point} {z : Point}
    (h1 : AnalyticAt ℂ F (G z)) (h2 : AnalyticAt ℂ G z) :
    jacobian (F ∘ G) z = jacobian F (G z) * jacobian G z := by
  change LinearMap.toMatrix' (fderiv ℂ (F ∘ G) z).toLinearMap =
    LinearMap.toMatrix' (fderiv ℂ F (G z)).toLinearMap * LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap
  rw [fderiv_comp z h1.differentiableAt h2.differentiableAt]
  exact LinearMap.toMatrix'_comp _ _

private theorem jacGerm {F G : Point → Point} {z : Point} (h : F =ᶠ[𝓝 z] G) :
    jacobian F z = jacobian G z := by
  unfold jacobian
  rw [h.fderiv_eq]

private theorem pathPullbackAnalytic (Ξ : Point → Point) (h : MetricField) (x : Point)
    (hΞ : AnalyticAt ℂ Ξ x) (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (Ξ x)) (i j : Index) :
    AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.pullback Ξ h y i j) x := by
  have hjac_an (p k : Index) :
      AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.jacobian Ξ y p k) x := by
    have hfun : (fun y => ActualNonlinearMetricPullback.jacobian Ξ y p k) =
        fun y => ((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.apply ℂ Point (Pi.single k (1 : ℂ)))) (fderiv ℂ Ξ y) := by
      funext y
      change (LinearMap.toMatrix' (fderiv ℂ Ξ y).toLinearMap) p k = _
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [hfun]
    exact (((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ Point (Pi.single k (1 : ℂ)))).analyticAt (fderiv ℂ Ξ x)).comp
      hΞ.fderiv
  have hfun : (fun y => ActualNonlinearMetricPullback.pullback Ξ h y i j) =
      fun y => ∑ q : Index, ∑ p : Index,
        ActualNonlinearMetricPullback.jacobian Ξ y p i * h (Ξ y) p q *
          ActualNonlinearMetricPullback.jacobian Ξ y q j := by
    funext y
    change ((ActualNonlinearMetricPullback.jacobian Ξ y)ᵀ * h (Ξ y) *
      ActualNonlinearMetricPullback.jacobian Ξ y) i j = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hfun]
  exact Finset.analyticAt_fun_sum Finset.univ fun q _ =>
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      ((hjac_an p i).mul (AnalyticAt.comp (g := fun z => h z p q) (f := Ξ) (x := x)
        (hh p q) hΞ)).mul (hjac_an q j)

private theorem extendAlongSegment {Λ : ℂ} {g h : MetricField} {r t : ℝ}
    {E : Point → Matrix Index Index ℂ} {G : Point → Point} {A : FullSpinGroup.Spin}
    (hg : IsMarkedNormalEinsteinOn Λ g r) (hh : IsMarkedNormalEinsteinOn Λ h t)
    (hG : IsPhysicalSpinIsometry g h t E G A)
    {b : Point} (hb : b ∈ Metric.ball (0 : Point) r)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ G ((s : ℂ) • b) ∧
      G ((s : ℂ) • b) ∈ Metric.ball (0 : Point) t) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (s : ℂ) • b ∈ Metric.ball (0 : Point) r ∧
      AnalyticAt ℂ G ((s : ℂ) • b) ∧
      G ((s : ℂ) • b) ∈ Metric.ball (0 : Point) t ∧
      pullback G h =ᶠ[𝓝 ((s : ℂ) • b)] g := by
  let L := (fun u : ℝ => (u : ℂ) • b) '' Set.Icc (0 : ℝ) 1
  have hL : IsPreconnected L :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.smul continuous_const).continuousOn
  have hL0 : 0 ∈ L := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  let W := {u | u ∈ Metric.ball (0 : Point) r ∧ AnalyticAt ℂ G u ∧ G u ∈ Metric.ball (0 : Point) t}
  have hW : L ⊆ W := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_, hseg u hu⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hu.1]
    rw [Metric.mem_ball, dist_zero_right] at hb
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hb
  intro s hs
  let z := (s : ℂ) • b
  have hz : z ∈ L := ⟨s,hs,rfl⟩
  have hzW := hW hz
  refine ⟨hzW.1, hzW.2.1, hzW.2.2, ?_⟩
  have hn : W ∈ 𝓝 z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzW.1, hzW.2.1.eventually_analyticAt,
      hzW.2.1.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hzW.2.2)] with y hy ha hm
    exact ⟨hy, ha, hm⟩
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let P := L ∪ Metric.ball z d
  have hP : IsPreconnected P :=
    IsPreconnected.union z hz (Metric.mem_ball_self hd) hL (convex_ball z d).isPreconnected
  have hu : P ⊆ W := union_subset hW hsub
  filter_upwards [Metric.ball_mem_nhds z hd] with y hy
  ext i j
  have h1 : AnalyticOnNhd ℂ (fun z => pullback G h z i j) P :=
    fun z hz => pathPullbackAnalytic G h z (hu hz).2.1 (hh.2.2 _ (hu hz).2.2).1 i j
  have h2 : AnalyticOnNhd ℂ (fun z => g z i j) P := fun z hz => (hg.2.2 _ (hu hz).1).1 i j
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hP (Or.inl hL0)
    (hG.2.2.2.mono fun z hz => congrArg (fun m : Matrix Index Index ℂ => m i j) hz) (Or.inr hy)

private theorem conjugateJet {ι κ : Type} {h : CalibratedAffineHom ι κ} {x y : MPt}
    (e f : MPt ≃L[ℂ] MPt)
    {J L V : Matrix Index Index ℂ}
    (he : (e : MPt →L[ℂ] MPt) = (Matrix.toLin' J).toContinuousLinearMap)
    (hf : (f : MPt →L[ℂ] MPt) = (Matrix.toLin' L).toContinuousLinearMap)
    (ha : AnalyticAt ℂ h.base x) (hj : jacobian h.base x * J = L * V) :
    AnalyticAt ℂ (thm912MarkedHomV1 x y e f h).base 0 ∧
    HasFDerivAt (thm912MarkedHomV1 x y e f h).base (Matrix.toLin' V).toContinuousLinearMap 0 := by
  let P := thm912MarkInV1 x e
  let W := thm912MarkOutV1 y f
  have h0 : P 0 = x := by simp [P, thm912MarkInV1]
  have hP : AnalyticAt ℂ P 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hW : AnalyticAt ℂ W (h.base (P 0)) :=
    (f.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hp : HasFDerivAt P e.toContinuousLinearMap 0 := e.toContinuousLinearMap.hasFDerivAt.const_add x
  have hd : HasFDerivAt h.base (Matrix.toLin' (jacobian h.base x)).toContinuousLinearMap (P 0) := by
    rw [h0]
    exact gr_hasFDerivAt_jacobian _ _ ha.differentiableAt
  have hjet := f.symm.toContinuousLinearMap.hasFDerivAt.comp 0 ((hd.comp 0 hp).sub_const y)
  have heq : f.symm.toContinuousLinearMap.comp
      ((Matrix.toLin' (jacobian h.base x)).toContinuousLinearMap.comp e.toContinuousLinearMap) =
      (Matrix.toLin' V).toContinuousLinearMap := by
    ext v : 1
    apply f.injective
    change f (f.symm ((jacobian h.base x).mulVec (e v))) = f (V.mulVec v)
    rw [f.apply_symm_apply]
    have hv : e v = J.mulVec v := DFunLike.congr_fun he v
    have hw : f (V.mulVec v) = L.mulVec (V.mulVec v) := DFunLike.congr_fun hf _
    rw [hv, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hj]
  rw [heq] at hjet
  have hx : AnalyticAt ℂ h.base (P 0) := by rw [h0]; exact ha
  have hxa : AnalyticAt ℂ (h.base ∘ P) 0 := hx.comp hP
  exact ⟨hW.comp (f := h.base ∘ P) hxa, hjet⟩

set_option maxHeartbeats 550000 in
theorem S_9_12_original_spin_step_v1_v1
    (spin : T_8_3_spin_transport_and_lift_v1)
    (iso : T_8_3_physical_isometry_hom_v1) : T_9_12_original_spin_step_v1 := by
  intro ι κ Λ O Q x y M N h A hs e f he hf P R l C D
  obtain ⟨hxy, hp, hG, ⟨W, ho, hx, hw⟩, hseg, S, hS⟩ := hs
  let G := fun z => N.psi (h.base (M.phi z))
  let b := M.psi x
  have hM := M.calibrated.1
  have hN := N.calibrated.1
  have hFull := extendAlongSegment hM.1 hN.1 hG M.inside hseg
  have hrad := gr_radial_pushforward spin iso Λ M.hN N.hN M.r N.r M.E N.E G A b S
    hM.1 hM.2.1 hN.1 hN.2.1 hG hFull hS
  have hG0 : G 0 = N.psi (h.base 0) := by simp only [G, hM.2.2.2.1]
  have hGb : G b = N.psi y := by simp only [G, b, M.inverse, hxy]
  rw [hG0, hGb] at hrad
  have hφ : AnalyticAt ℂ M.phi b := (hM.2.2.2.2.2.2.2.2.2.2 _ M.inside).1
  have hψ : AnalyticAt ℂ N.phi (G b) := by
    rw [hGb]
    exact (hN.2.2.2.2.2.2.2.2.2.2 _ N.inside).1
  have hφb : M.phi b = x := M.inverse
  have hφW : ∀ᶠ u in 𝓝 b, M.phi u ∈ W :=
    hφ.continuousAt.eventually (ho.mem_nhds (hφb.symm ▸ hx))
  have hh : AnalyticAt ℂ h.base (M.phi b) := (hw _ hφW.self_of_nhds).1
  have hGbA : AnalyticAt ℂ G b := by
    have h1 := (hseg 1 ⟨zero_le_one, le_rfl⟩).1
    rw [Complex.ofReal_one, one_smul] at h1
    exact h1
  have hEq : (h.base ∘ M.phi) =ᶠ[𝓝 b] (N.phi ∘ G) :=
    hφW.mono fun _ hu => (hw _ hu).2.1.symm
  have hc := jacGerm hEq
  rw [jacComp hh hφ, jacComp hψ hGbA, hφb, hGb] at hc
  have hj : jacobian h.base x * thm912OriginalFrameV1 M =
      thm912OriginalFrameV1 N * FullSpinGroup.vectorMatrix (S 1 * A) := by
    change jacobian h.base x * (jacobian M.phi b * M.E b) =
      (jacobian N.phi (N.psi y) * N.E (N.psi y)) * _
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hrad.2, Matrix.mul_assoc]
  have hz : l.base 0 = 0 := by
    simp [l, thm912MarkedHomV1, thm912MarkInV1, thm912MarkOutV1, hxy]
  have hr : ∀ z, R (l.base z) = h.base (P z) := by
    intro z
    simp [l, P, R, thm912MarkedHomV1, thm912MarkInV1, thm912MarkOutV1]
  refine ⟨hz, hr, S 1, hrad.1, fun _ => ⟨S 1, hrad.1, rfl⟩, hj, ?_⟩
  intro g hN' r E φ ψ hchart
  have h0 : P 0 = x := by simp [P, thm912MarkInV1]
  have hpa : AnalyticAt ℂ P 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have jet := conjugateJet (y := y) e f he hf (hw x hx).1 hj
  obtain ⟨_, _, _, _, hsrc, htgt, hmap, hinv, h1, h2, hu, hc', htr, _⟩ := hp
  refine ⟨jet.1, ?_, ?_, ?_, ⟨hsrc.1, ?_⟩, ⟨htgt.1, ?_⟩,
    hmap, hinv, h1, h2, hu, hc', htr, ?_⟩
  · rw [hz, hchart.2.2.2.2.2.2.1]
    exact Metric.mem_ball_self hchart.1.1
  · rw [hz, hchart.2.2.2.2.2.2.1, hchart.2.2.2.1]
  · have hJ : jacobian φ 0 = 1 := by
      ext i j
      simp [jacobian, hchart.2.2.2.2.1.fderiv, Matrix.one_apply, Pi.single_apply]
    rw [hz, hchart.2.2.2.2.2.2.1, hJ, hchart.2.1.1, one_mul, one_mul]
    exact jet.2
  · rintro _ ⟨a,b,z,rfl⟩
    obtain ⟨_, _, hforw⟩ := (hw (P 0) (h0.symm ▸ hx)).2.2.1
    obtain ⟨q,hq,hv,_⟩ := (hforw a b z).1
    exact ⟨q,hq,hv⟩
  · rintro _ ⟨a,b,z,rfl⟩
    change AtlasIn Q.OY Q.phiY h.Vtgt (Q.Q (R (l.base 0)) a b z)
    rw [hr]
    obtain ⟨_, _, _, q, hq, hv, _⟩ := (hw (P 0) (h0.symm ▸ hx)).2.2.2 a b z
    exact ⟨q, hq, hv⟩
  · filter_upwards [hpa.continuousAt.eventually (ho.mem_nhds (h0.symm ▸ hx))] with z hz
    change h4c2c_affineSkyMapAt C D l z
    have ht := (hw (P z) hz).2.2.1
    unfold h4c2c_affineSkyMapAt at ht ⊢
    simp only [C, D, opToCalibratedAffine, h4ReindexPointV1, Function.comp_apply, hr] at ht ⊢
    exact ht

end ProjectiveTwistorEinsteinGerms.Cards
end
