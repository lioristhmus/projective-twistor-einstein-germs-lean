module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_spin_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_spin_transport_v1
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

open ActualNonlinearMetricPullback

private theorem gr_jacobian_eq_of_hasFDerivAt (F : Point → Point) (M : Matrix Index Index ℂ)
    (x : Point) (hDF : HasFDerivAt F (Matrix.toLin' M).toContinuousLinearMap x) :
    ActualNonlinearMetricPullback.jacobian F x = M := by
  change LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap = M
  rw [hDF.fderiv]
  exact LinearMap.toMatrix'_toLin' M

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

/- The image of the radial segment is the second geodesic of the
old double shift. Its velocity contains the signed arrow through the
specified initial derivative. -/
private theorem radialImage
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ)
    (Eg Eh : Point → Matrix Index Index ℂ)
    (Ξ : Point → Point) (A : FullSpinGroup.Spin)
    (b : Point)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hEg : IsRadialFrameOn g ρg Eg)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh)
    (hIso : IsPhysicalSpinIsometry g h ρh Eh Ξ A)
    (hb_mem : b ∈ Metric.ball (0 : Point) ρg)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ Ξ ((t : ℂ) • b) ∧
      Ξ ((t : ℂ) • b) ∈ Metric.ball (0 : Point) ρh) :
    IsGeodesicSegment h ρh (Ξ 0) ((Eh (Ξ 0)).mulVec (FullSpinGroup.vectorAction A b))
      (fun t => Ξ ((t : ℂ) • b))
      (fun t => (jacobian Ξ ((t : ℂ) • b)).mulVec b) := by
  have hseg := extendAlongSegment hg hh hIso hb_mem hs
  have hrad := hSP1.2.2.2.2.1 Λ g ρg Eg b hg hEg hb_mem
  have hgeo_g : IsGeodesicSegment g ρg 0 b (fun t => (t : ℂ) • b) (fun _ => b) := hrad.2.1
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
  exact hpush_geo

private theorem originalImage (spin : T_8_3_spin_transport_and_lift_v1)
    (iso : T_8_3_physical_isometry_hom_v1) {ι κ : Type} {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {x y : MPt} {M : Thm912ShortChartV1 Λ O} {N : Thm912ShortChartV1 Λ Q}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hx : x ∈ M.phi '' Metric.ball (0 : MPt) M.r)
    (hs : Thm912PhysicalStepV1 x y M N h A) :
    let G := fun u => N.psi (h.base (M.phi u))
    let b := M.psi x
    let a := N.psi (h.base 0)
    a ∈ Metric.ball (0 : Point) N.r ∧
    IsGeodesicSegment N.hN N.r a ((N.E a).mulVec (FullSpinGroup.vectorAction A b))
      (fun t => G ((t : ℂ) • b))
      (fun t => (jacobian G ((t : ℂ) • b)).mulVec b) ∧
    N.psi y = G (((1 : ℝ) : ℂ) • b) := by
  intro G b a
  obtain ⟨hxy,_,hG,_,hseg⟩ := hs
  have hb : b ∈ Metric.ball (0 : Point) M.r ∧ M.phi b = x := by
    obtain ⟨w, hw, hwx⟩ := hx
    have hbw : b = w := by
      unfold b
      rw [← hwx]
      exact (M.normal.2.2.2.2.2.2.2.2.2.2 w hw).2.2.1
    rw [hbw]
    exact ⟨hw,hwx⟩
  have h0 : G 0 = a := by simp only [G, a, M.normal.2.2.2.1]
  have hg := radialImage spin iso Λ M.hN N.hN M.r N.r M.E N.E G A b
    M.normal.1 M.normal.2.1 N.normal.1 hG hb.1 hseg
  rw [h0] at hg
  refine ⟨?_, hg, ?_⟩
  · rw [← h0]; exact hG.2.1
  simp only [Complex.ofReal_one, one_smul, G, hb.2, hxy]

private theorem sp_frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hGram : (E x)ᵀ * g x * E x = metric) : (E x).det ≠ 0 := by
  have he := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul] at he
  intro hz
  rw [hz, mul_zero] at he
  exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero he.symm

/- A single corrected edge, with no regularity assumption on the chosen
pointwise double shifts. Restrict the joint matrices at time one. -/
private theorem correctedEdge (joint : T_9_12_joint_spin_transport_v1)
    (spin : T_8_3_spin_transport_and_lift_v1) (iso : T_8_3_physical_isometry_hom_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {ι κ : Type} {Λ : P → ℂ}
    {O : P → IndependentOperatorTuple ι} {Q : P → IndependentOperatorTuple κ}
    (p : P) (M : ∀ q, Thm912ShortChartV1 (Λ q) (O q))
    (N : ∀ q, Thm912ShortChartV1 (Λ q) (Q q))
    (x y : P → MPt) (h : P → CalibratedAffineHom ι κ) (A : P → FullSpinGroup.Spin)
    (hs : ∀ᶠ q in 𝓝 p, x q ∈ (M q).phi '' Metric.ball (0 : MPt) (M q).r ∧
      Thm912PhysicalStepV1 (x q) (y q) (M q) (N q) (h q) (A q)) :
    let d := fun q => (M q).psi (x q)
    let G := fun q u => (N q).psi ((h q).base ((M q).phi u))
    let c := fun z : P × ℂ => G z.1 (z.2 • d z.1)
    (∀ t ∈ Icc (0 : ℝ) 1,
      let u := c (p,(t : ℂ))
      AnalyticAt ℂ c (p,(t : ℂ)) ∧
      ∀ j k, AnalyticAt ℂ (fun z : P × Point => (N z.1).hN z.2 j k) (p,u) ∧
        AnalyticAt ℂ (fun z : P × Point => (N z.1).E z.2 j k) (p,u)) →
    ∃ R : P → FullSpinGroup.Spin,
      (∀ᶠ q in 𝓝 p, IsDoubleShift (N q).hN (N q).r (N q).E ((N q).psi ((h q).base 0))
        (FullSpinGroup.vectorAction (A q) (d q)) ((N q).psi (y q)) (R q)) ∧
      ∀ i j, AnalyticAt ℂ (fun q => (R q).1 i j) p ∧
        AnalyticAt ℂ (fun q => (R q).2 i j) p := by
  intro d G c ha
  have hj := joint p (fun q => (N q).hN) (fun q => (N q).E) c
  obtain ⟨Ω,U,V,ho,hp,_,hu,hslice⟩ := hj (by
    intro t ht
    let u := c (p,(t : ℂ))
    have hm : u ∈ Metric.ball (0 : Point) (N p).r :=
      (hs.self_of_nhds.2.2.2.2.2 t ht).2
    have hn := (N p).normal
    exact ⟨(ha t ht).1, (hn.1.2.2 u hm).2.1,
      sp_frame_det_ne_zero _ _ u ((hn.2.1.2 u hm).2.1), (ha t ht).2⟩)
  let F := fun q : P => (q,(1 : ℂ))
  have hf : AnalyticAt ℂ F p := analyticAt_id.prod analyticAt_const
  let W := fun q (K : FullSpinGroup.Spin) =>
    IsDoubleShift (N q).hN (N q).r (N q).E ((N q).psi ((h q).base 0))
      (FullSpinGroup.vectorAction (A q) (d q)) ((N q).psi (y q)) K ∧
    K.1.val = U (F q) ∧ K.2.val = V (F q)
  have hw : ∀ᶠ q in 𝓝 p, ∃ K, W q K := by
    filter_upwards [hs,hf.continuousAt.eventually (ho.mem_nhds hp)] with q hq hΩ
    obtain ⟨h0,hg,hend⟩ := originalImage spin iso hq.1 hq.2
    let v := fun t : ℝ => (jacobian (G q) ((t : ℂ) • d q)).mulVec (d q)
    obtain ⟨S,hS,hSV⟩ := hslice q hΩ (Λ q) (N q).r v (N q).normal.1 (N q).normal.2.1
      (fun t ht => ⟨(hg.2.2 t ht).1, (hg.2.2 t ht).2.1⟩)
    refine ⟨S 1,⟨h0, (fun t : ℝ => c (q,(t : ℂ))), v, S, hg, hS, hend, rfl⟩, ?_⟩
    simpa only [Complex.ofReal_one,F] using hSV 1 ⟨zero_le_one,le_rfl⟩
  let R := fun q => if hq : ∃ K, W q K then hq.choose else 1
  have hR : ∀ᶠ q in 𝓝 p, W q (R q) := by
    filter_upwards [hw] with q hq
    simp only [R, dite_eq_left hq]
    exact hq.choose_spec
  refine ⟨R, hR.mono (fun _ hq => hq.1), ?_⟩
  intro i j
  constructor
  · apply ((hu i j).1 _ hp |>.comp (f := F) (x := p) hf).congr
    filter_upwards [hR] with q hq
    exact congrArg (fun L : SpinConnectionAlgebra.SpinMatrix => L i j) hq.2.1.symm
  · apply ((hu i j).2 _ hp |>.comp (f := F) (x := p) hf).congr
    filter_upwards [hR] with q hq
    exact congrArg (fun L : SpinConnectionAlgebra.SpinMatrix => L i j) hq.2.2.symm

private theorem spinAnalytic {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {n : ℕ} (u : U) (A : U → Fin n → FullSpinGroup.Spin)
    (ha : ∀ i a b, AnalyticAt ℂ (fun p => (A p i).1 a b) u ∧
      AnalyticAt ℂ (fun p => (A p i).2 a b) u) :
    ∀ i a b, AnalyticAt ℂ (fun p => (thm912SpinPrefixV1 (A p) i).1 a b) u ∧
      AnalyticAt ℂ (fun p => (thm912SpinPrefixV1 (A p) i).2 a b) u := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro a b
    change AnalyticAt ℂ (fun _ : U => (1 : FullSpinGroup.Spin).1 a b) u ∧
      AnalyticAt ℂ (fun _ : U => (1 : FullSpinGroup.Spin).2 a b) u
    exact ⟨analyticAt_const, analyticAt_const⟩
  | succ i ih =>
    intro a b
    change AnalyticAt ℂ (fun p => ∑ c, (A p i).1 a c *
        (thm912SpinPrefixV1 (A p) i.castSucc).1 c b) u ∧
      AnalyticAt ℂ (fun p => ∑ c, (A p i).2 a c *
        (thm912SpinPrefixV1 (A p) i.castSucc).2 c b) u
    exact ⟨Finset.analyticAt_fun_sum Finset.univ fun c _ => (ha i a c).1.mul (ih c b).1,
      Finset.analyticAt_fun_sum Finset.univ fun c _ => (ha i a c).2.mul (ih c b).2⟩

private theorem readJet {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {f g : U → ℂ} {u : U} (N : ℕ) (hg : AnalyticAt ℂ g u) (he : f =ᶠ[𝓝 u] g) :
    h5JetEq N u f g :=
  ⟨hg.congr he.symm, hg, fun j _ => (Filter.EventuallyEq.iteratedFDeriv ℂ he j).eq_of_nhds⟩

private theorem correctedProduct {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (p : P) (R A : P → FullSpinGroup.Spin)
    (hr : ∀ i j, AnalyticAt ℂ (fun q => (R q).1 i j) p ∧
      AnalyticAt ℂ (fun q => (R q).2 i j) p)
    (ha : ∀ i j, AnalyticAt ℂ (fun q => (A q).1 i j) p ∧
      AnalyticAt ℂ (fun q => (A q).2 i j) p) :
    ∀ i j, AnalyticAt ℂ (fun q => (R q * A q).1 i j) p ∧
      AnalyticAt ℂ (fun q => (R q * A q).2 i j) p := by
  intro i j
  change AnalyticAt ℂ (fun q => ∑ k, (R q).1 i k * (A q).1 k j) p ∧
    AnalyticAt ℂ (fun q => ∑ k, (R q).2 i k * (A q).2 k j) p
  exact ⟨Finset.analyticAt_fun_sum Finset.univ fun k _ => (hr i k).1.mul (ha k j).1,
    Finset.analyticAt_fun_sum Finset.univ fun k _ => (hr i k).2.mul (ha k j).2⟩

set_option maxHeartbeats 850000 in
/-- Compare to every admissible marked path before differentiating.
The original target normal chart, not a new comparison ball, determines
each correction. The recursion starts with the unit even for the empty path. -/
theorem S_9_12_physical_spin_jets_v1_v1
    (joint : T_9_12_joint_spin_transport_v1)
    (spin : T_8_3_spin_transport_and_lift_v1)
    (iso : T_8_3_physical_isometry_hom_v1) :
    T_9_12_physical_spin_jets_v1 := by
  intro P _ _ _ n ι Λ O p M x h A hs ha d a z c hc shift comp
  have he : ∀ i : Fin n, ∃ R : P → FullSpinGroup.Spin,
      (∀ᶠ q in 𝓝 p, shift q i (R q)) ∧
      ∀ j k, AnalyticAt ℂ (fun q => (R q).1 j k) p ∧
        AnalyticAt ℂ (fun q => (R q).2 j k) p := by
    intro i
    exact correctedEdge joint spin iso (Λ := Λ) (O := fun q => O q i.castSucc)
      (Q := fun q => O q i.succ) p (fun q => M q i.castSucc) (fun q => M q i.succ)
      (fun q => x q i.castSucc) (fun q => x q i.succ) (fun q => h q i) (fun q => A q i)
      (hs.mono fun _ hq => ⟨hq.1 i.castSucc,hq.2 i⟩) (hc i)
  let R := fun q i => (he i).choose q
  have hr : ∀ᶠ q in 𝓝 p, ∀ i, shift q i (R q i) :=
    Filter.eventually_all.mpr fun i => (he i).choose_spec.1
  have har : ∀ i j k, AnalyticAt ℂ (fun q => (R q i).1 j k) p ∧
      AnalyticAt ℂ (fun q => (R q i).2 j k) p :=
    fun i => (he i).choose_spec.2
  let T := fun q => thm912SpinPrefixV1 (fun i => R q i * A q i)
  have ht := spinAnalytic p (fun q i => R q i * A q i)
    (fun i => correctedProduct p (fun q => R q i) (fun q => A q i) (har i) (ha i))
  have identify (q : P) (hq : ∀ i, shift q i (R q i))
      (K : Fin n → FullSpinGroup.Spin) (S : Fin (n+1) → FullSpinGroup.Spin)
      (h0 : S 0 = 1)
      (hstep : ∀ i : Fin n, shift q i (K i) ∧ S i.succ = K i * A q i * S i.castSucc) :
      K = R q ∧ S = T q := by
    have hk : K = R q := by
      funext i
      have hn := (M q i.succ).normal
      exact ((spin.2.2.2.2.2.1 (Λ q) _ _ _ hn.1 hn.2.1).1 _ _ _ _ _ _
        (hstep i).1 (hq i)).2
    subst K
    refine ⟨rfl,?_⟩
    funext i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      exact (hstep i).2.trans (congrArg (fun s => R q i * A q i * s) ih)
  refine ⟨R, ?_,har,ht,?_⟩
  · filter_upwards [hr] with q hq
    refine ⟨fun i => ⟨hq i,rfl,R q i,hq i,rfl⟩, ?_⟩
    intro e C N r l K H S path step
    obtain ⟨hk,hs'⟩ := identify q hq K S path.2.1 (fun i => ⟨(step i).1,(step i).2.1⟩)
    refine ⟨hk,hs',?_⟩
    rw [hk,hs'] at path
    exact path
  · intro K S hstep
    have heq : ∀ᶠ q in 𝓝 p, K q = R q ∧ S q = T q := by
      filter_upwards [hr,hstep] with q hq hqq
      exact identify q hq (K q) (S q) hqq.1 hqq.2
    have hk : K =ᶠ[𝓝 p] R := heq.mono fun _ hq => hq.1
    have hS : S =ᶠ[𝓝 p] T := heq.mono fun _ hq => hq.2
    refine ⟨hk,hS,?_,?_⟩
    · intro i j k m
      exact ⟨readJet m (har i j k).1
          (hk.mono fun _ hq => congrArg (fun u : Fin n → FullSpinGroup.Spin => (u i).1 j k) hq),
        readJet m (har i j k).2
          (hk.mono fun _ hq => congrArg (fun u : Fin n → FullSpinGroup.Spin => (u i).2 j k) hq)⟩
    · intro i j k m
      exact ⟨readJet m (ht i j k).1
          (hS.mono fun _ hq => congrArg (fun u : Fin (n+1) → FullSpinGroup.Spin => (u i).1 j k) hq),
        readJet m (ht i j k).2
          (hS.mono fun _ hq => congrArg (fun u : Fin (n+1) → FullSpinGroup.Spin => (u i).2 j k) hq)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
