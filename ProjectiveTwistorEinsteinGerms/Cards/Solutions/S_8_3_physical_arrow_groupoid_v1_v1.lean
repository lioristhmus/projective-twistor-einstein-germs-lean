module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_isometry_hom_v1
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_8_3_physical_arrow_groupoid_v1` (Section 8.3, Block PA Part 2)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Algebraic, continuity, and radial pushforward helpers -/

private theorem gr_vectorAction_mul (A B : FullSpinGroup.Spin) (v : Point) :
    FullSpinGroup.vectorAction (A * B) v =
      FullSpinGroup.vectorAction A (FullSpinGroup.vectorAction B v) := by
  change (FullSpinGroup.vectorMatrix (A * B)).mulVec v =
    (FullSpinGroup.vectorMatrix A).mulVec ((FullSpinGroup.vectorMatrix B).mulVec v)
  rw [FullSpinGroup.vectorMatrix_mul, Matrix.mulVec_mulVec]

private theorem gr_vectorAction_one (v : Point) :
    FullSpinGroup.vectorAction 1 v = v := by
  change (FullSpinGroup.vectorMatrix 1).mulVec v = v
  rw [FullSpinGroup.vectorMatrix_one, Matrix.one_mulVec]

private theorem gr_vectorAction_central (hSP1 : T_8_3_spin_transport_and_lift_v1) (v : Point) :
    FullSpinGroup.vectorAction FullSpinGroup.central v = v := by
  change (FullSpinGroup.vectorMatrix FullSpinGroup.central).mulVec v = v
  rw [hSP1.2.2.2.2.2.2.2.1, Matrix.one_mulVec]

private theorem gr_vectorAction_neg (A : FullSpinGroup.Spin) (v : Point) :
    FullSpinGroup.vectorAction A (-v) = -(FullSpinGroup.vectorAction A v) := by
  change (FullSpinGroup.vectorMatrix A).mulVec (-v) = -((FullSpinGroup.vectorMatrix A).mulVec v)
  exact Matrix.mulVec_neg _ _

private theorem gr_vectorAction_zero (A : FullSpinGroup.Spin) :
    FullSpinGroup.vectorAction A 0 = 0 := by
  change (FullSpinGroup.vectorMatrix A).mulVec 0 = 0
  exact Matrix.mulVec_zero _

private theorem gr_vectorAction_smul (A : FullSpinGroup.Spin) (z : ℂ) (v : Point) :
    FullSpinGroup.vectorAction A (z • v) = z • FullSpinGroup.vectorAction A v :=
  (FullSpinGroup.vectorAction A).map_smul z v

private theorem gr_vectorAction_continuous (A : FullSpinGroup.Spin) :
    Continuous (FullSpinGroup.vectorAction A) :=
  (Matrix.toLin' (FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.continuous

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

private theorem gr_pullback_comp_at (Ξ₁ Ξ₂ : Point → Point) (h : MetricField) (y : Point)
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

private theorem gr_frame_det_ne_zero (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) ρ) :
    (E x).det ≠ 0 := by
  have hsym : ∀ᶠ y in 𝓝 x, ∀ i j, h y i j = h y j i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hgram : ∀ᶠ y in 𝓝 x, (E y)ᵀ * h y * E y = metric := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hE.2 y hy).2.1
  exact (hSP1.1 h E x 0 (hh.2.2 x hx).1 hsym (hh.2.2 x hx).2.1 (hE.2 x hx).1 hgram).1

private theorem gr_continuousAt_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun u => ∑ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert a s ha ih =>
    have hfun : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
      funext u
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem gr_continuousOn_mul_spin {S₁ S₂ : ℝ → FullSpinGroup.Spin} {s : Set ℝ}
    (h₁ : ∀ i j, ContinuousOn (fun t => (S₁ t).1.val i j) s)
    (h₂ : ∀ i j, ContinuousOn (fun t => (S₂ t).1.val i j) s) :
    ∀ i j, ContinuousOn (fun t => (S₁ t * S₂ t).1.val i j) s := by
  intro i j
  have hfun : (fun t => (S₁ t * S₂ t).1.val i j) =
      fun t => (S₁ t).1.val i 0 * (S₂ t).1.val 0 j + (S₁ t).1.val i 1 * (S₂ t).1.val 1 j := by
    funext t
    change ((S₁ t).1.val * (S₂ t).1.val) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  exact ((h₁ i 0).mul (h₂ 0 j)).add ((h₁ i 1).mul (h₂ 1 j))

private theorem gr_radial_pushforward
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ)
    (Eg Eh : Point → Matrix Index Index ℂ)
    (Ξ : Point → Point) (A : FullSpinGroup.Spin)
    (b c : Point) (K : FullSpinGroup.Spin)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hEg : IsRadialFrameOn g ρg Eg)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (hIso : IsPhysicalSpinIsometry g h ρh Eh Ξ A)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) • b ∈ Metric.ball (0 : Point) ρg ∧
      AnalyticAt ℂ Ξ ((t : ℂ) • b) ∧
      Ξ ((t : ℂ) • b) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ h =ᶠ[𝓝 ((t : ℂ) • b)] g)
    (hDS : IsDoubleShift h ρh Eh (Ξ 0) (FullSpinGroup.vectorAction A b) c K) :
    Ξ b = c ∧
    ActualNonlinearMetricPullback.jacobian Ξ b * Eg b =
      Eh c * FullSpinGroup.vectorMatrix (K * A) := by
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
  rcases hDS with ⟨_, γ, vel, S, hgeo_h, hS_h, hc_eq, hK_eq⟩
  have huniq := hSP1.2.2.2.1 Λ h ρh (Ξ 0) ((Eh (Ξ 0)).mulVec (FullSpinGroup.vectorAction A b))
    (fun t => Ξ ((t : ℂ) • b))
    (fun t => (ActualNonlinearMetricPullback.jacobian Ξ ((t : ℂ) • b)).mulVec b)
    γ vel hh hpush_geo hgeo_h
  have hΞb : Ξ b = c := by
    have h1 := (huniq 1 ⟨zero_le_one, le_rfl⟩).1
    rw [Complex.ofReal_one, one_smul] at h1
    exact h1.trans hc_eq.symm
  have hS_push : IsSpinTransportAlong h Eh (fun t => Ξ ((t : ℂ) • b))
      (fun t => (ActualNonlinearMetricPullback.jacobian Ξ ((t : ℂ) • b)).mulVec b) S := by
    refine ⟨hS_h.1, fun t ht => (hpush_geo.2.2 t ht).2.1, ?_, ?_⟩
    · intro t ht i j
      have hd := hS_h.2.2.1 t ht i j
      rw [← (huniq t ht).1, ← (huniq t ht).2] at hd
      exact hd
    · intro t ht i j
      have hd := hS_h.2.2.2 t ht i j
      rw [← (huniq t ht).1, ← (huniq t ht).2] at hd
      exact hd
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
  rw [Complex.ofReal_one, one_smul, hΞb, ← hK_eq] at hpar
  exact ⟨hΞb, hpar⟩

/-! ### Part 1: Uniqueness and identity / central unit laws of `IsArrowComposite` -/

private theorem gr_composite_laws (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E) :
    (∀ a A b B c₁ C₁ c₂ C₂,
      IsArrowComposite h ρ E a A b B c₁ C₁ →
      IsArrowComposite h ρ E a A b B c₂ C₂ →
      c₁ = c₂ ∧ C₁ = C₂) ∧
    (∀ a ∈ Metric.ball (0 : Point) ρ, ∀ A : FullSpinGroup.Spin,
      IsArrowComposite h ρ E a A 0 1 a A ∧
      IsArrowComposite h ρ E a A 0 FullSpinGroup.central a (A * FullSpinGroup.central) ∧
      IsArrowComposite h ρ E 0 1 a A a A ∧
      IsArrowComposite h ρ E 0 FullSpinGroup.central a A a (FullSpinGroup.central * A)) := by
  refine ⟨?_, ?_⟩
  · rintro a A b B c₁ C₁ c₂ C₂ ⟨K₁, hDS₁, rfl⟩ ⟨K₂, hDS₂, rfl⟩
    have hu := (hSP1.2.2.2.2.2.1 Λ h ρ E hh hE).1 a (FullSpinGroup.vectorAction A b) c₁ c₂ K₁ K₂
      hDS₁ hDS₂
    exact ⟨hu.1, by rw [hu.2]⟩
  · intro a ha A
    have hrad := hSP1.2.2.2.2.1 Λ h ρ E a hh hE ha
    have h0_ds : IsDoubleShift h ρ E a (FullSpinGroup.vectorAction A 0) a 1 := by
      rw [gr_vectorAction_zero]
      exact hrad.2.2.2.2.2.2.2
    have hfwd_1 : IsDoubleShift h ρ E 0 (FullSpinGroup.vectorAction 1 a) a 1 := by
      rw [gr_vectorAction_one]
      exact hrad.2.2.2.1
    have hfwd_c : IsDoubleShift h ρ E 0 (FullSpinGroup.vectorAction FullSpinGroup.central a) a 1 := by
      rw [gr_vectorAction_central hSP1]
      exact hrad.2.2.2.1
    exact ⟨⟨1, h0_ds, by rw [one_mul, mul_one]⟩,
      ⟨1, h0_ds, by rw [one_mul]⟩,
      ⟨1, hfwd_1, by rw [one_mul, one_mul]⟩,
      ⟨1, hfwd_c, by rw [one_mul]⟩⟩

/-! ### Part 2: Source-dependent composition law -/

private theorem gr_comp_segment
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (h g₁ g₂ : MetricField) (ρh ρ₁ ρ₂ : ℝ)
    (Eh E₁ : Point → Matrix Index Index ℂ)
    (Ξ₁ Ξ₂ : Point → Point) (A B : FullSpinGroup.Spin) (c : Point) (K : FullSpinGroup.Spin)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (hg₁ : IsMarkedNormalEinsteinOn Λ g₁ ρ₁) (hE₁ : IsRadialFrameOn g₁ ρ₁ E₁)
    (hg₂ : IsMarkedNormalEinsteinOn Λ g₂ ρ₂)
    (hIso₁ : IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A)
    (hIso₂ : IsPhysicalSpinIsometry g₂ g₁ ρ₁ E₁ Ξ₂ B)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) • Ξ₂ 0 ∈ Metric.ball (0 : Point) ρ₁ ∧
      AnalyticAt ℂ Ξ₁ ((t : ℂ) • Ξ₂ 0) ∧
      Ξ₁ ((t : ℂ) • Ξ₂ 0) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 ((t : ℂ) • Ξ₂ 0)] g₁)
    (hDS : IsDoubleShift h ρh Eh (Ξ₁ 0) (FullSpinGroup.vectorAction A (Ξ₂ 0)) c K) :
    Ξ₁ (Ξ₂ 0) = c ∧
    IsPhysicalSpinIsometry g₂ h ρh Eh (fun y => Ξ₁ (Ξ₂ y)) (K * A * B) ∧
    IsArrowComposite h ρh Eh (Ξ₁ 0) A (Ξ₂ 0) B c (K * A * B) ∧
    IsSourceArrow Λ (germRecordPair Λ h) c (K * A * B) (germRecordPair Λ g₂) := by
  obtain ⟨hΞ₁b, hJE⟩ := gr_radial_pushforward hSP1 hPA1 Λ g₁ h ρ₁ ρh E₁ Eh Ξ₁ A (Ξ₂ 0) c K
    hg₁ hE₁ hh hEh hIso₁ hseg hDS
  have h1 := hseg 1 ⟨zero_le_one, le_rfl⟩
  rw [Complex.ofReal_one, one_smul] at h1
  rcases h1 with ⟨_, hΞ₁_an_b, hΞ₁b_mem, hpull₁_b⟩
  have hcomp_an : AnalyticAt ℂ (fun y => Ξ₁ (Ξ₂ y)) 0 :=
    AnalyticAt.comp (g := Ξ₁) (f := Ξ₂) (x := (0 : Point)) hΞ₁_an_b hIso₂.1
  have hDcomp : HasFDerivAt (fun y => Ξ₁ (Ξ₂ y))
      (Matrix.toLin' (Eh (Ξ₁ (Ξ₂ 0)) * FullSpinGroup.vectorMatrix (K * A * B))).toContinuousLinearMap
      0 := by
    have hD₁ := gr_hasFDerivAt_jacobian Ξ₁ (Ξ₂ 0) hΞ₁_an_b.differentiableAt
    have hd := hD₁.comp (0 : Point) hIso₂.2.2.1
    have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ 0))).toContinuousLinearMap.comp
          (Matrix.toLin' (E₁ (Ξ₂ 0) * FullSpinGroup.vectorMatrix B)).toContinuousLinearMap =
        (Matrix.toLin' (Eh (Ξ₁ (Ξ₂ 0)) * FullSpinGroup.vectorMatrix (K * A * B))).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      change (ActualNonlinearMetricPullback.jacobian Ξ₁ (Ξ₂ 0)).mulVec
          ((E₁ (Ξ₂ 0) * FullSpinGroup.vectorMatrix B).mulVec v) =
        (Eh (Ξ₁ (Ξ₂ 0)) * FullSpinGroup.vectorMatrix (K * A * B)).mulVec v
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJE, hΞ₁b, Matrix.mul_assoc,
        ← FullSpinGroup.vectorMatrix_mul]
    rw [hclm] at hd
    exact hd
  have hpull_comp : ActualNonlinearMetricPullback.pullback (fun y => Ξ₁ (Ξ₂ y)) h =ᶠ[𝓝 (0 : Point)] g₂ := by
    have hT : Tendsto Ξ₂ (𝓝 (0 : Point)) (𝓝 (Ξ₂ 0)) := hIso₂.1.continuousAt.tendsto
    filter_upwards [hT.eventually hΞ₁_an_b.eventually_analyticAt, hT.eventually hpull₁_b,
      hIso₂.1.eventually_analyticAt, hIso₂.2.2.2] with y hy1 hy2 hy3 hy4
    rw [gr_pullback_comp_at Ξ₁ Ξ₂ h y hy1.differentiableAt hy3.differentiableAt]
    change (ActualNonlinearMetricPullback.jacobian Ξ₂ y)ᵀ *
        ActualNonlinearMetricPullback.pullback Ξ₁ h (Ξ₂ y) *
        ActualNonlinearMetricPullback.jacobian Ξ₂ y = g₂ y
    rw [hy2]
    exact hy4
  have hIso_comp : IsPhysicalSpinIsometry g₂ h ρh Eh (fun y => Ξ₁ (Ξ₂ y)) (K * A * B) :=
    ⟨hcomp_an, hΞ₁b_mem, hDcomp, hpull_comp⟩
  have hArr_comp : IsSourceArrow Λ (germRecordPair Λ h) c (K * A * B) (germRecordPair Λ g₂) := by
    have ha := ((hPA1.2.2.2.1 Λ g₂ h ρ₂ ρh Eh hg₂ hh hEh).1 (fun y => Ξ₁ (Ξ₂ y)) (K * A * B)
      hIso_comp).2
    rw [hΞ₁b] at ha
    exact ha
  exact ⟨hΞ₁b, hIso_comp, ⟨K, hDS, rfl⟩, hArr_comp⟩

private theorem gr_comp_small_ball
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (h g₁ : MetricField) (ρh ρ₁ : ℝ)
    (Eh E₁ : Point → Matrix Index Index ℂ)
    (Ξ₁ : Point → Point) (A : FullSpinGroup.Spin)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (hg₁ : IsMarkedNormalEinsteinOn Λ g₁ ρ₁) (hE₁ : IsRadialFrameOn g₁ ρ₁ E₁)
    (hIso₁ : IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A) :
    ∃ δ > 0, δ ≤ ρ₁ ∧
      ∀ (g₂ : MetricField) (ρ₂ : ℝ) (Ξ₂ : Point → Point) (B : FullSpinGroup.Spin),
        IsMarkedNormalEinsteinOn Λ g₂ ρ₂ →
        IsPhysicalSpinIsometry g₂ g₁ ρ₁ E₁ Ξ₂ B →
        Ξ₂ 0 ∈ Metric.ball (0 : Point) δ →
        ∃! p : Point × FullSpinGroup.Spin,
          IsArrowComposite h ρh Eh (Ξ₁ 0) A (Ξ₂ 0) B p.1 p.2 ∧
          p.1 = Ξ₁ (Ξ₂ 0) ∧
          IsPhysicalSpinIsometry g₂ h ρh Eh (fun y => Ξ₁ (Ξ₂ y)) p.2 ∧
          IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g₂) := by
  have hΞ₁_ball : ∀ᶠ x in 𝓝 (0 : Point), Ξ₁ x ∈ Metric.ball (0 : Point) ρh :=
    hIso₁.1.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hIso₁.2.1)
  have hgood : ∀ᶠ x in 𝓝 (0 : Point),
      x ∈ Metric.ball (0 : Point) ρ₁ ∧
      AnalyticAt ℂ Ξ₁ x ∧
      Ξ₁ x ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 x] g₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hg₁.1, hIso₁.1.eventually_analyticAt,
      hΞ₁_ball, hIso₁.2.2.2.eventually_nhds] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨r_iso, hr_iso_pos, hr_iso⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨δ_h, hMap, KMap, hδh_pos, _, _, _, _, hDS_h⟩ :=
    (hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).2 (Ξ₁ 0) hIso₁.2.1
  have hA_small : ∀ᶠ b in 𝓝 (0 : Point), FullSpinGroup.vectorAction A b ∈ Metric.ball (0 : Point) δ_h := by
    have ht := (gr_vectorAction_continuous A).continuousAt (x := (0 : Point)) |>.tendsto
    rw [gr_vectorAction_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
  obtain ⟨δ_A, hδA_pos, hδA⟩ := Metric.eventually_nhds_iff.mp hA_small
  let δ : ℝ := min ρ₁ (min r_iso δ_A)
  have hδ_pos : 0 < δ := lt_min hg₁.1 (lt_min hr_iso_pos hδA_pos)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun g₂ ρ₂ Ξ₂ B hg₂ hIso₂ hb_mem => ?_⟩
  have hb_lt : ‖Ξ₂ 0‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hb_mem
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) • Ξ₂ 0 ∈ Metric.ball (0 : Point) ρ₁ ∧
      AnalyticAt ℂ Ξ₁ ((t : ℂ) • Ξ₂ 0) ∧
      Ξ₁ ((t : ℂ) • Ξ₂ 0) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 ((t : ℂ) • Ξ₂ 0)] g₁ := by
    intro t ht
    have hlt : dist ((t : ℂ) • Ξ₂ 0) 0 < r_iso := by
      rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hb_lt).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    exact hr_iso hlt
  have hAb_mem : FullSpinGroup.vectorAction A (Ξ₂ 0) ∈ Metric.ball (0 : Point) δ_h := by
    have hlt : dist (Ξ₂ 0) 0 < δ_A := by
      rw [dist_zero_right]
      exact hb_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hδA hlt
  have hDS := hDS_h (Ξ₁ 0) (Metric.mem_ball_self hδh_pos) (FullSpinGroup.vectorAction A (Ξ₂ 0)) hAb_mem
  obtain ⟨hΞ₁b, hIso_comp, hComp, hArr⟩ :=
    gr_comp_segment hSP1 hPA1 Λ h g₁ g₂ ρh ρ₁ ρ₂ Eh E₁ Ξ₁ Ξ₂ A B
      (hMap (Ξ₁ 0, FullSpinGroup.vectorAction A (Ξ₂ 0)))
      (KMap (Ξ₁ 0, FullSpinGroup.vectorAction A (Ξ₂ 0)))
      hh hEh hg₁ hE₁ hg₂ hIso₁ hIso₂ hseg hDS
  refine ⟨(hMap (Ξ₁ 0, FullSpinGroup.vectorAction A (Ξ₂ 0)),
      KMap (Ξ₁ 0, FullSpinGroup.vectorAction A (Ξ₂ 0)) * A * B),
    ⟨hComp, hΞ₁b.symm, hIso_comp, hArr⟩, ?_⟩
  rintro ⟨c', C'⟩ ⟨hComp', _, _, _⟩
  have hu := (gr_composite_laws hSP1 Λ h ρh Eh hh hEh).1
    (Ξ₁ 0) A (Ξ₂ 0) B c' C' _ _ hComp' hComp
  exact Prod.ext hu.1 hu.2

/-! ### Part 3: Inverse law `(-A⁻¹ a, A⁻¹)` -/

private theorem gr_inverse_cancel (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρh) (A : FullSpinGroup.Spin) :
    IsArrowComposite h ρh Eh a A (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 := by
  have hvec : FullSpinGroup.vectorAction A (inverseInstruction a A).1 = -a := by
    change FullSpinGroup.vectorAction A (-(FullSpinGroup.vectorAction A⁻¹ a)) = -a
    rw [gr_vectorAction_neg, ← gr_vectorAction_mul, mul_inv_cancel, gr_vectorAction_one]
  refine ⟨1, ?_, ?_⟩
  · rw [hvec]
    exact (hSP1.2.2.2.2.1 Λ h ρh Eh a hh hEh ha).2.2.2.2.2.2.1
  · change 1 = 1 * A * A⁻¹
    rw [one_mul, mul_inv_cancel]

private theorem gr_inverse_law
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (h g : MetricField) (ρh ρg : ℝ)
    (Eh Eg : Point → Matrix Index Index ℂ)
    (Ξ : Point → Point) (A : FullSpinGroup.Spin)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (hg : IsMarkedNormalEinsteinOn Λ g ρg) (hEg : IsRadialFrameOn g ρg Eg)
    (hIso : IsPhysicalSpinIsometry g h ρh Eh Ξ A) :
    IsSourceArrow Λ (germRecordPair Λ g)
      (inverseInstruction (Ξ 0) A).1 (inverseInstruction (Ξ 0) A).2 (germRecordPair Λ h) ∧
    ((inverseInstruction (Ξ 0) A).1 ∈ Metric.ball (0 : Point) ρg →
      ∃ Ψ : Point → Point,
        IsPhysicalExpMap g ρg Eg
          (inverseInstruction (Ξ 0) A).1 (inverseInstruction (Ξ 0) A).2 Ψ ∧
        IsPhysicalSpinIsometry h g ρg Eg Ψ A⁻¹ ∧
        Ψ 0 = (inverseInstruction (Ξ 0) A).1 ∧
        ((∀ t ∈ Set.Icc (0 : ℝ) 1,
            (t : ℂ) • Ψ 0 ∈ Metric.ball (0 : Point) ρg ∧
            AnalyticAt ℂ Ξ ((t : ℂ) • Ψ 0) ∧
            Ξ ((t : ℂ) • Ψ 0) ∈ Metric.ball (0 : Point) ρh ∧
            ActualNonlinearMetricPullback.pullback Ξ h =ᶠ[𝓝 ((t : ℂ) • Ψ 0)] g) →
          IsPhysicalSpinIsometry h h ρh Eh (fun y => Ξ (Ψ y)) 1 ∧
          (fun y => Ξ (Ψ y)) =ᶠ[𝓝 (0 : Point)] id) ∧
        ((∀ t ∈ Set.Icc (0 : ℝ) 1,
            (t : ℂ) • Ξ 0 ∈ Metric.ball (0 : Point) ρh ∧
            AnalyticAt ℂ Ψ ((t : ℂ) • Ξ 0) ∧
            Ψ ((t : ℂ) • Ξ 0) ∈ Metric.ball (0 : Point) ρg ∧
            ActualNonlinearMetricPullback.pullback Ψ g =ᶠ[𝓝 ((t : ℂ) • Ξ 0)] h) →
          IsPhysicalSpinIsometry g g ρg Eg (fun y => Ψ (Ξ y)) 1 ∧
          (fun y => Ψ (Ξ y)) =ᶠ[𝓝 (0 : Point)] id)) := by
  have hArr : IsSourceArrow Λ (germRecordPair Λ h) (Ξ 0) A (germRecordPair Λ g) :=
    ((hPA1.2.2.2.1 Λ g h ρg ρh Eh hg hh hEh).1 Ξ A hIso).2
  have hArr_inv : IsSourceArrow Λ (germRecordPair Λ g)
      (inverseInstruction (Ξ 0) A).1 (inverseInstruction (Ξ 0) A).2 (germRecordPair Λ h) :=
    hSP2.2.2.2.2.2.2.1 Λ (germRecordPair Λ h) (germRecordPair Λ g) (Ξ 0) A hArr
  refine ⟨hArr_inv, fun hinv_mem => ?_⟩
  obtain ⟨Ψ, _, hΨ_exp, _, _, _, _, _⟩ :=
    (hPA1.1 Λ g ρg Eg hg hEg (inverseInstruction (Ξ 0) A).1 hinv_mem A⁻¹).1
  have hIsoΨ : IsPhysicalSpinIsometry h g ρg Eg Ψ A⁻¹ :=
    (hPA1.2.2.2.1 Λ h g ρh ρg Eg hh hg hEg).2.2
      (inverseInstruction (Ξ 0) A).1 hinv_mem A⁻¹ hArr_inv Ψ hΨ_exp
  have hΨ0 : Ψ 0 = (inverseInstruction (Ξ 0) A).1 := hΨ_exp.2.1
  refine ⟨Ψ, hΨ_exp, hIsoΨ, hΨ0, ?_, ?_⟩
  · intro hseg₁
    have hDS₁ : IsDoubleShift h ρh Eh (Ξ 0) (FullSpinGroup.vectorAction A (Ψ 0)) 0 1 := by
      rw [hΨ0]
      change IsDoubleShift h ρh Eh (Ξ 0)
        (FullSpinGroup.vectorAction A (-(FullSpinGroup.vectorAction A⁻¹ (Ξ 0)))) 0 1
      rw [gr_vectorAction_neg, ← gr_vectorAction_mul, mul_inv_cancel, gr_vectorAction_one]
      exact (hSP1.2.2.2.2.1 Λ h ρh Eh (Ξ 0) hh hEh hIso.2.1).2.2.2.2.2.2.1
    obtain ⟨h0_eq, hIso_comp, _, _⟩ :=
      gr_comp_segment hSP1 hPA1 Λ h g h ρh ρg ρh Eh Eg Ξ Ψ A A⁻¹ 0 1
        hh hEh hg hEg hh hIso hIsoΨ hseg₁ hDS₁
    rw [one_mul, mul_inv_cancel] at hIso_comp
    have hrig := (hPA1.2.2.2.1 Λ h h ρh ρh Eh hh hh hEh).2.1
      (fun y => Ξ (Ψ y)) id 1 hIso_comp (hPA1.2.2.2.2.2 Λ h ρh Eh hh hEh).1 h0_eq
    exact ⟨hIso_comp, hrig⟩
  · intro hseg₂
    have hDS₂ : IsDoubleShift g ρg Eg (Ψ 0) (FullSpinGroup.vectorAction A⁻¹ (Ξ 0)) 0 1 := by
      have hneg : FullSpinGroup.vectorAction A⁻¹ (Ξ 0) = -(Ψ 0) := by
        rw [hΨ0]
        change FullSpinGroup.vectorAction A⁻¹ (Ξ 0) = -(-(FullSpinGroup.vectorAction A⁻¹ (Ξ 0)))
        rw [neg_neg]
      rw [hneg]
      have hΨ0_mem : Ψ 0 ∈ Metric.ball (0 : Point) ρg := by rw [hΨ0]; exact hinv_mem
      exact (hSP1.2.2.2.2.1 Λ g ρg Eg (Ψ 0) hg hEg hΨ0_mem).2.2.2.2.2.2.1
    obtain ⟨h0_eq, hIso_comp, _, _⟩ :=
      gr_comp_segment hSP1 hPA1 Λ g h g ρg ρh ρg Eg Eh Ψ Ξ A⁻¹ A 0 1
        hg hEg hh hEh hg hIsoΨ hIso hseg₂ hDS₂
    rw [one_mul, inv_mul_cancel] at hIso_comp
    have hrig := (hPA1.2.2.2.1 Λ g g ρg ρg Eg hg hg hEg).2.1
      (fun y => Ψ (Ξ y)) id 1 hIso_comp (hPA1.2.2.2.2.2 Λ g ρg Eg hg hEg).1 h0_eq
    exact ⟨hIso_comp, hrig⟩

/-! ### Part 4: Exact `SL_2 × SL_2` associativity -/

private theorem gr_geodesic_scale
    (g : MetricField) (ρ : ℝ) (x₀ v₀ : Point) (γ vel : ℝ → Point)
    (hgeo : IsGeodesicSegment g ρ x₀ v₀ γ vel)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsGeodesicSegment g ρ x₀ ((s : ℂ) • v₀)
      (fun u => γ (s * u)) (fun u => (s : ℂ) • vel (s * u)) := by
  have hsmul_eq (w : Point) : s • w = (s : ℂ) • w := by
    funext m
    exact Complex.real_smul
  refine ⟨by dsimp only; rw [mul_zero]; exact hgeo.1,
    by dsimp only; rw [mul_zero, hgeo.2.1], fun u hu => ?_⟩
  have hmaps : Set.MapsTo (fun w : ℝ => s * w) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun w hw => ⟨mul_nonneg hs.1 hw.1, (mul_le_of_le_one_left hw.1 hs.2).trans hw.2⟩
  have hsu : s * u ∈ Set.Icc (0 : ℝ) 1 := hmaps hu
  have hlin : HasDerivWithinAt (fun w : ℝ => s * w) s (Set.Icc (0 : ℝ) 1) u := by
    have h1 := (hasDerivAt_id u).const_mul s
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  rcases hgeo.2.2 (s * u) hsu with ⟨hmem, hγd, hveld⟩
  refine ⟨hmem, ?_, ?_⟩
  · have hd := hγd.scomp u hlin hmaps
    rw [hsmul_eq] at hd
    exact hd
  · have hd := (hveld.scomp u hlin hmaps).const_smul (s : ℂ)
    apply hd.congr_deriv
    rw [hsmul_eq]
    funext m
    change (s : ℂ) * ((s : ℂ) * (-(∑ p : Index, ∑ q : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (γ (s * u))
          p q m * vel (s * u) p * vel (s * u) q))) =
      -(∑ p : Index, ∑ q : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (γ (s * u))
          p q m * ((s : ℂ) * vel (s * u) p) * ((s : ℂ) * vel (s * u) q))
    simp only [mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    ring

private theorem gr_associativity
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1)
    (Λ : ℂ) (h g₁ : MetricField) (ρh ρ₁ : ℝ)
    (Eh E₁ : Point → Matrix Index Index ℂ)
    (Ξ₁ : Point → Point) (A B C : FullSpinGroup.Spin)
    (hh : IsMarkedNormalEinsteinOn Λ h ρh) (hEh : IsRadialFrameOn h ρh Eh)
    (hg₁ : IsMarkedNormalEinsteinOn Λ g₁ ρ₁) (hE₁ : IsRadialFrameOn g₁ ρ₁ E₁)
    (hIso₁ : IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A) :
    ∃ δ > 0, δ ≤ ρ₁ ∧
      ∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
        ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
          IsArrowComposite h ρh Eh (Ξ₁ 0) A b B ab AB ∧
          IsArrowComposite h ρh Eh ab AB c C dL LL ∧
          IsArrowComposite g₁ ρ₁ E₁ b B c C bc BC ∧
          IsArrowComposite h ρh Eh (Ξ₁ 0) A bc BC dR LR ∧
          dL = dR ∧ LL = LR := by
  let a : Point := Ξ₁ 0
  have ha_mem : a ∈ Metric.ball (0 : Point) ρh := hIso₁.2.1
  -- Step 1: Small ball around 0 on g₁ where Ξ₁ is an analytic local isometry into ball 0 ρh
  have hΞ₁_ball : ∀ᶠ x in 𝓝 (0 : Point), Ξ₁ x ∈ Metric.ball (0 : Point) ρh :=
    hIso₁.1.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds ha_mem)
  have hgood_iso : ∀ᶠ x in 𝓝 (0 : Point),
      x ∈ Metric.ball (0 : Point) ρ₁ ∧
      AnalyticAt ℂ Ξ₁ x ∧
      Ξ₁ x ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 x] g₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hg₁.1, hIso₁.1.eventually_analyticAt,
      hΞ₁_ball, hIso₁.2.2.2.eventually_nhds] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨r_iso, hr_iso_pos, hr_iso⟩ := Metric.eventually_nhds_iff.mp hgood_iso
  -- Step 2: Local analytic double-shift maps on h around (a, 0) and on g₁ around (0, 0)
  obtain ⟨δ_h, hMap_h, KMap_h, hδh_pos, hδh_sub, hhMap_an, hKh1_an, hKh2_an, hDS_h⟩ :=
    (hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).2 a ha_mem
  obtain ⟨δ_g, hMap_g, KMap_g, hδg_pos, hδg_sub, hgMap_an, hKg1_an, _, hDS_g⟩ :=
    (hSP1.2.2.2.2.2.1 Λ g₁ ρ₁ E₁ hg₁ hE₁).2 0 (Metric.mem_ball_self hg₁.1)
  have hhMap_0 : hMap_h (a, 0) = a := by
    have h1 := hDS_h a (Metric.mem_ball_self hδh_pos) 0 (Metric.mem_ball_self hδh_pos)
    have h2 := (hSP1.2.2.2.2.1 Λ h ρh Eh a hh hEh ha_mem).2.2.2.2.2.2.2
    exact ((hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).1 a 0 _ _ _ _ h1 h2).1
  have hgMap_0 : hMap_g (0, 0) = 0 := by
    have h1 := hDS_g 0 (Metric.mem_ball_self hδg_pos) 0 (Metric.mem_ball_self hδg_pos)
    have h2 := (hSP1.2.2.2.2.1 Λ g₁ ρ₁ E₁ 0 hg₁ hE₁ (Metric.mem_ball_self hg₁.1)).2.2.2.2.2.2.2
    exact ((hSP1.2.2.2.2.2.1 Λ g₁ ρ₁ E₁ hg₁ hE₁).1 0 0 _ _ _ _ h1 h2).1
  -- Step 3: Joint continuity at ((0 : Point), (0 : Point)) of all 6 target expressions
  have h1_ev : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      FullSpinGroup.vectorAction A p.1 ∈ Metric.ball (0 : Point) δ_h := by
    have hcont : ContinuousAt (fun p : Point × Point => FullSpinGroup.vectorAction A p.1) (0, 0) :=
      ContinuousAt.comp (g := FullSpinGroup.vectorAction A) (f := Prod.fst) (x := ((0 : Point), (0 : Point)))
        (gr_vectorAction_continuous A).continuousAt continuous_fst.continuousAt
    have ht := hcont.tendsto
    rw [gr_vectorAction_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
  have hpair_h_cont : ContinuousAt (fun p : Point × Point => (a, FullSpinGroup.vectorAction A p.1))
      ((0 : Point), (0 : Point)) :=
    continuousAt_const.prodMk (ContinuousAt.comp (g := FullSpinGroup.vectorAction A) (f := Prod.fst)
      (x := ((0 : Point), (0 : Point))) (gr_vectorAction_continuous A).continuousAt continuous_fst.continuousAt)
  have h2_ev : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      hMap_h (a, FullSpinGroup.vectorAction A p.1) ∈ Metric.ball a δ_h := by
    have hdom : (a, (0 : Point)) ∈ Metric.ball a δ_h ×ˢ Metric.ball (0 : Point) δ_h :=
      ⟨Metric.mem_ball_self hδh_pos, Metric.mem_ball_self hδh_pos⟩
    have hcont : ContinuousAt (fun p : Point × Point => hMap_h (a, FullSpinGroup.vectorAction A p.1))
        ((0 : Point), (0 : Point)) :=
      ContinuousAt.comp (g := hMap_h) (f := fun p : Point × Point => (a, FullSpinGroup.vectorAction A p.1))
        (x := ((0 : Point), (0 : Point)))
        (by rw [gr_vectorAction_zero]; exact (hhMap_an _ hdom).continuousAt) hpair_h_cont
    have ht := hcont.tendsto
    rw [gr_vectorAction_zero, hhMap_0] at ht
    exact ht.eventually (Metric.ball_mem_nhds a hδh_pos)
  have h3_ev : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      FullSpinGroup.vectorAction B p.2 ∈ Metric.ball (0 : Point) δ_g := by
    have hcont : ContinuousAt (fun p : Point × Point => FullSpinGroup.vectorAction B p.2) (0, 0) :=
      ContinuousAt.comp (g := FullSpinGroup.vectorAction B) (f := Prod.snd) (x := ((0 : Point), (0 : Point)))
        (gr_vectorAction_continuous B).continuousAt continuous_snd.continuousAt
    have ht := hcont.tendsto
    rw [gr_vectorAction_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδg_pos)
  have h4_ev : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      FullSpinGroup.vectorAction (KMap_h (a, FullSpinGroup.vectorAction A p.1) * A * B) p.2 ∈
        Metric.ball (0 : Point) δ_h := by
    have hdom : (a, (0 : Point)) ∈ Metric.ball a δ_h ×ˢ Metric.ball (0 : Point) δ_h :=
      ⟨Metric.mem_ball_self hδh_pos, Metric.mem_ball_self hδh_pos⟩
    have hcont : ContinuousAt (fun p : Point × Point =>
        FullSpinGroup.vectorAction (KMap_h (a, FullSpinGroup.vectorAction A p.1) * A * B) p.2)
        ((0 : Point), (0 : Point)) := by
      apply continuousAt_pi.mpr; intro m
      have hfun : (fun p : Point × Point =>
          FullSpinGroup.vectorAction (KMap_h (a, FullSpinGroup.vectorAction A p.1) * A * B) p.2 m) =
          fun p => ∑ n : Index,
            ((KMap_h (a, FullSpinGroup.vectorAction A p.1)).1.val m.1 n.1 *
              (KMap_h (a, FullSpinGroup.vectorAction A p.1)).2.val m.2 n.2) *
              FullSpinGroup.vectorAction (A * B) p.2 n := by
        funext p
        rw [mul_assoc, gr_vectorAction_mul]
        rfl
      rw [hfun]
      apply gr_continuousAt_sum Finset.univ
      intro n _
      have hc1 : ContinuousAt (fun p : Point × Point =>
          (KMap_h (a, FullSpinGroup.vectorAction A p.1)).1.val m.1 n.1) (0, 0) :=
        ContinuousAt.comp (g := fun q => (KMap_h q).1.val m.1 n.1)
          (f := fun p : Point × Point => (a, FullSpinGroup.vectorAction A p.1)) (x := ((0 : Point), (0 : Point)))
          (by rw [gr_vectorAction_zero]; exact (hKh1_an m.1 n.1 _ hdom).continuousAt) hpair_h_cont
      have hc2 : ContinuousAt (fun p : Point × Point =>
          (KMap_h (a, FullSpinGroup.vectorAction A p.1)).2.val m.2 n.2) (0, 0) :=
        ContinuousAt.comp (g := fun q => (KMap_h q).2.val m.2 n.2)
          (f := fun p : Point × Point => (a, FullSpinGroup.vectorAction A p.1)) (x := ((0 : Point), (0 : Point)))
          (by rw [gr_vectorAction_zero]; exact (hKh2_an m.2 n.2 _ hdom).continuousAt) hpair_h_cont
      have hcv : ContinuousAt (fun p : Point × Point =>
          FullSpinGroup.vectorAction (A * B) p.2 n) (0, 0) :=
        (continuousAt_pi.mp (ContinuousAt.comp (g := FullSpinGroup.vectorAction (A * B))
          (f := Prod.snd) (x := ((0 : Point), (0 : Point)))
          (gr_vectorAction_continuous (A * B)).continuousAt continuous_snd.continuousAt)) n
      exact (hc1.mul hc2).mul hcv
    have ht := hcont.tendsto
    rw [gr_vectorAction_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
  have hpair_g_cont : ContinuousAt (fun p : Point × Point => (p.1, FullSpinGroup.vectorAction B p.2))
      ((0 : Point), (0 : Point)) :=
    continuous_fst.continuousAt.prodMk (ContinuousAt.comp (g := FullSpinGroup.vectorAction B)
      (f := Prod.snd) (x := ((0 : Point), (0 : Point)))
      (gr_vectorAction_continuous B).continuousAt continuous_snd.continuousAt)
  have hhMap_g_cont : ContinuousAt (fun p : Point × Point => hMap_g (p.1, FullSpinGroup.vectorAction B p.2))
      ((0 : Point), (0 : Point)) := by
    have hdom : ((0 : Point), (0 : Point)) ∈ Metric.ball (0 : Point) δ_g ×ˢ Metric.ball (0 : Point) δ_g :=
      ⟨Metric.mem_ball_self hδg_pos, Metric.mem_ball_self hδg_pos⟩
    exact ContinuousAt.comp (g := hMap_g)
      (f := fun p : Point × Point => (p.1, FullSpinGroup.vectorAction B p.2)) (x := ((0 : Point), (0 : Point)))
      (by rw [gr_vectorAction_zero]; exact (hgMap_an _ hdom).continuousAt) hpair_g_cont
  have h5_ev : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      hMap_g (p.1, FullSpinGroup.vectorAction B p.2) ∈ Metric.ball (0 : Point) r_iso := by
    have ht := hhMap_g_cont.tendsto
    rw [gr_vectorAction_zero, hgMap_0] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hr_iso_pos)
  have h6_ev : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      FullSpinGroup.vectorAction A (hMap_g (p.1, FullSpinGroup.vectorAction B p.2)) ∈
        Metric.ball (0 : Point) δ_h := by
    have hcont : ContinuousAt (fun p : Point × Point =>
        FullSpinGroup.vectorAction A (hMap_g (p.1, FullSpinGroup.vectorAction B p.2))) (0, 0) :=
      ContinuousAt.comp (g := FullSpinGroup.vectorAction A)
        (f := fun p : Point × Point => hMap_g (p.1, FullSpinGroup.vectorAction B p.2))
        (x := ((0 : Point), (0 : Point)))
        (gr_vectorAction_continuous A).continuousAt hhMap_g_cont
    have ht := hcont.tendsto
    rw [gr_vectorAction_zero, hgMap_0, gr_vectorAction_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds (0 : Point) hδh_pos)
  have hall : ∀ᶠ p : Point × Point in 𝓝 (0, 0),
      FullSpinGroup.vectorAction A p.1 ∈ Metric.ball (0 : Point) δ_h ∧
      hMap_h (a, FullSpinGroup.vectorAction A p.1) ∈ Metric.ball a δ_h ∧
      FullSpinGroup.vectorAction B p.2 ∈ Metric.ball (0 : Point) δ_g ∧
      FullSpinGroup.vectorAction (KMap_h (a, FullSpinGroup.vectorAction A p.1) * A * B) p.2 ∈
        Metric.ball (0 : Point) δ_h ∧
      hMap_g (p.1, FullSpinGroup.vectorAction B p.2) ∈ Metric.ball (0 : Point) r_iso ∧
      FullSpinGroup.vectorAction A (hMap_g (p.1, FullSpinGroup.vectorAction B p.2)) ∈
        Metric.ball (0 : Point) δ_h := by
    filter_upwards [h1_ev, h2_ev, h3_ev, h4_ev, h5_ev, h6_ev] with p hp1 hp2 hp3 hp4 hp5 hp6
    exact ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hall
  let δ : ℝ := min ρ₁ (min r_iso (min δ_g δ₀))
  have hδ_pos : 0 < δ := lt_min hg₁.1 (lt_min hr_iso_pos (lt_min hδg_pos hδ₀_pos))
  refine ⟨δ, hδ_pos, min_le_left _ _, fun b hb c hc => ?_⟩
  have hb_lt : ‖b‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hb
  have hc_lt : ‖c‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hc
  have hb_dg : b ∈ Metric.ball (0 : Point) δ_g := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb_riso : b ∈ Metric.ball (0 : Point) r_iso := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hb_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpair_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist (b, (t : ℂ) • c) ((0 : Point), (0 : Point)) < δ₀ := by
    rw [dist_eq_norm]
    change max ‖b - 0‖ ‖(t : ℂ) • c - 0‖ < δ₀
    rw [sub_zero, sub_zero]
    have hb0 : ‖b‖ < δ₀ := hb_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have htc0 : ‖(t : ℂ) • c‖ < δ₀ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ((mul_le_of_le_one_left (norm_nonneg c) ht.2).trans_lt hc_lt).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact max_lt hb0 htc0
  have hprop (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := hδ₀ (hpair_mem t ht)
  -- Define the 1-parameter family along t ↦ (t : ℂ) • c
  let ab : Point := hMap_h (a, FullSpinGroup.vectorAction A b)
  let K_ab : FullSpinGroup.Spin := KMap_h (a, FullSpinGroup.vectorAction A b)
  let AB : FullSpinGroup.Spin := K_ab * A * B
  let bc : ℝ → Point := fun t => hMap_g (b, FullSpinGroup.vectorAction B ((t : ℂ) • c))
  let K_V : ℝ → FullSpinGroup.Spin := fun t => KMap_g (b, FullSpinGroup.vectorAction B ((t : ℂ) • c))
  let BC : ℝ → FullSpinGroup.Spin := fun t => K_V t * B * C
  let dL : ℝ → Point := fun t => hMap_h (ab, FullSpinGroup.vectorAction AB ((t : ℂ) • c))
  let K_L : ℝ → FullSpinGroup.Spin := fun t => KMap_h (ab, FullSpinGroup.vectorAction AB ((t : ℂ) • c))
  let LL : ℝ → FullSpinGroup.Spin := fun t => K_L t * AB * C
  let dR : ℝ → Point := fun t => hMap_h (a, FullSpinGroup.vectorAction A (bc t))
  let K_R : ℝ → FullSpinGroup.Spin := fun t => KMap_h (a, FullSpinGroup.vectorAction A (bc t))
  let LR : ℝ → FullSpinGroup.Spin := fun t => K_R t * A * BC t
  -- Basic double-shift facts
  have hDS_ab : IsDoubleShift h ρh Eh a (FullSpinGroup.vectorAction A b) ab K_ab :=
    hDS_h a (Metric.mem_ball_self hδh_pos) (FullSpinGroup.vectorAction A b)
      (hprop 0 ⟨le_rfl, zero_le_one⟩).1
  have hab_ball_a : ab ∈ Metric.ball a δ_h := (hprop 0 ⟨le_rfl, zero_le_one⟩).2.1
  have hDS_L (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IsDoubleShift h ρh Eh ab (FullSpinGroup.vectorAction AB ((t : ℂ) • c)) (dL t) (K_L t) :=
    hDS_h ab hab_ball_a (FullSpinGroup.vectorAction AB ((t : ℂ) • c)) (hprop t ht).2.2.2.1
  have hDS_V (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IsDoubleShift g₁ ρ₁ E₁ b (FullSpinGroup.vectorAction B ((t : ℂ) • c)) (bc t) (K_V t) :=
    hDS_g b hb_dg (FullSpinGroup.vectorAction B ((t : ℂ) • c)) (hprop t ht).2.2.1
  have hDS_R (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IsDoubleShift h ρh Eh a (FullSpinGroup.vectorAction A (bc t)) (dR t) (K_R t) :=
    hDS_h a (Metric.mem_ball_self hδh_pos) (FullSpinGroup.vectorAction A (bc t))
      (hprop t ht).2.2.2.2.2
  -- Helper: radial segment condition for any x ∈ ball 0 r_iso
  have hseg_of_riso (x : Point) (hx : x ∈ Metric.ball (0 : Point) r_iso) :
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (s : ℂ) • x ∈ Metric.ball (0 : Point) ρ₁ ∧
        AnalyticAt ℂ Ξ₁ ((s : ℂ) • x) ∧
        Ξ₁ ((s : ℂ) • x) ∈ Metric.ball (0 : Point) ρh ∧
        ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 ((s : ℂ) • x)] g₁ := by
    intro s hs
    have hlt : dist ((s : ℂ) • x) 0 < r_iso := by
      rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have hx' : ‖x‖ < r_iso := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt hx'
    exact hr_iso hlt
  -- Radial pushforward at b gives Ξ₁ b = ab and J_{Ξ₁}(b) * E₁ b = Eh ab * vectorMatrix (K_ab * A)
  obtain ⟨hΞ₁b, hJE_b⟩ := gr_radial_pushforward hSP1 hPA1 Λ g₁ h ρ₁ ρh E₁ Eh Ξ₁ A b ab K_ab
    hg₁ hE₁ hh hEh hIso₁ (hseg_of_riso b hb_riso) hDS_ab
  -- Step 4: Pointwise equality dL t = dR t and vectorMatrix (LL t) = vectorMatrix (LR t) on [0, 1]
  have hpointwise (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dL t = dR t ∧ FullSpinGroup.vectorMatrix (LL t) = FullSpinGroup.vectorMatrix (LR t) := by
    -- Radial pushforward at bc t
    have hbc_riso : bc t ∈ Metric.ball (0 : Point) r_iso := (hprop t ht).2.2.2.2.1
    obtain ⟨hΞ₁bc_R, hJE_bc⟩ := gr_radial_pushforward hSP1 hPA1 Λ g₁ h ρ₁ ρh E₁ Eh Ξ₁ A (bc t)
      (dR t) (K_R t) hg₁ hE₁ hh hEh hIso₁ (hseg_of_riso (bc t) hbc_riso) (hDS_R t ht)
    -- Unpack double-shift geodesic (γ_g, vel_g, S_V) on g₁ from b to bc t
    rcases hDS_V t ht with ⟨_, γ_g, vel_g, S_V, hgeo_g, hS_V, hbc_eq, hKV_eq⟩
    -- Every point γ_g s stays inside ball 0 r_iso (by geodesic rescaling + uniqueness)
    have hγg_riso (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        γ_g s ∈ Metric.ball (0 : Point) r_iso := by
      have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
      have hsc_geo := gr_geodesic_scale g₁ ρ₁ b
        ((E₁ b).mulVec (FullSpinGroup.vectorAction B ((t : ℂ) • c))) γ_g vel_g hgeo_g s hs
      have hv_eq : (s : ℂ) • ((E₁ b).mulVec (FullSpinGroup.vectorAction B ((t : ℂ) • c))) =
          (E₁ b).mulVec (FullSpinGroup.vectorAction B (((s * t : ℝ) : ℂ) • c)) := by
        rw [← Matrix.mulVec_smul, ← gr_vectorAction_smul, smul_smul, Complex.ofReal_mul]
      rw [hv_eq] at hsc_geo
      rcases hDS_V (s * t) hst with ⟨_, γ_s, vel_s, _, hgeo_s, _, hbc_s, _⟩
      have hu := hSP1.2.2.2.1 Λ g₁ ρ₁ b
        ((E₁ b).mulVec (FullSpinGroup.vectorAction B (((s * t : ℝ) : ℂ) • c)))
        (fun u => γ_g (s * u)) (fun u => (s : ℂ) • vel_g (s * u)) γ_s vel_s hg₁ hsc_geo hgeo_s
        1 ⟨zero_le_one, le_rfl⟩
      have hγs : γ_g s = bc (s * t) := by
        have h1 := hu.1
        rw [mul_one] at h1
        exact h1.trans hbc_s.symm
      rw [hγs]
      exact (hprop (s * t) hst).2.2.2.2.1
    have hF_along (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        AnalyticAt ℂ Ξ₁ (γ_g s) ∧
        Ξ₁ (γ_g s) ∈ Metric.ball (0 : Point) ρh ∧
        ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 (γ_g s)] g₁ := by
      have hlt : dist (γ_g s) 0 < r_iso := by
        simpa only [Metric.mem_ball] using hγg_riso s hs
      exact (hr_iso hlt).2
    -- Pushforward geodesic Ξ₁ ∘ γ_g on h
    have hpush_geo0 := hPA1.2.1 Λ g₁ h ρ₁ ρh Ξ₁ hg₁ hh γ_g vel_g
      (by rw [hgeo_g.1, hgeo_g.2.1]; exact hgeo_g) hF_along
    have hpush_geo : IsGeodesicSegment h ρh ab
        ((Eh ab).mulVec (FullSpinGroup.vectorAction AB ((t : ℂ) • c)))
        (fun s => Ξ₁ (γ_g s))
        (fun s => (ActualNonlinearMetricPullback.jacobian Ξ₁ (γ_g s)).mulVec (vel_g s)) := by
      have hx0 : Ξ₁ (γ_g 0) = ab := by rw [hgeo_g.1, hΞ₁b]
      have hv0 : (ActualNonlinearMetricPullback.jacobian Ξ₁ (γ_g 0)).mulVec (vel_g 0) =
          (Eh ab).mulVec (FullSpinGroup.vectorAction AB ((t : ℂ) • c)) := by
        rw [hgeo_g.1, hgeo_g.2.1, Matrix.mulVec_mulVec, hJE_b, ← Matrix.mulVec_mulVec]
        congr 1
        change (FullSpinGroup.vectorMatrix (K_ab * A)).mulVec
            (FullSpinGroup.vectorAction B ((t : ℂ) • c)) =
          FullSpinGroup.vectorAction (K_ab * A * B) ((t : ℂ) • c)
        exact (gr_vectorAction_mul (K_ab * A) B ((t : ℂ) • c)).symm
      rw [hx0, hv0] at hpush_geo0
      exact hpush_geo0
    -- Compare against double-shift geodesic (γ_L, vel_L, S_L) on h from ab to dL t
    rcases hDS_L t ht with ⟨_, γ_L, vel_L, S_L, hgeo_L, hS_L, hdL_eq, hKL_eq⟩
    have huniq_L := hSP1.2.2.2.1 Λ h ρh ab
      ((Eh ab).mulVec (FullSpinGroup.vectorAction AB ((t : ℂ) • c)))
      (fun s => Ξ₁ (γ_g s))
      (fun s => (ActualNonlinearMetricPullback.jacobian Ξ₁ (γ_g s)).mulVec (vel_g s))
      γ_L vel_L hh hpush_geo hgeo_L
    have hΞ₁bc_L : Ξ₁ (bc t) = dL t := by
      have h1 := (huniq_L 1 ⟨zero_le_one, le_rfl⟩).1
      rw [← hbc_eq] at h1
      exact h1.trans hdL_eq.symm
    have hd_eq : dL t = dR t := hΞ₁bc_L.symm.trans hΞ₁bc_R
    -- Transfer S_L to IsSpinTransportAlong along Ξ₁ ∘ γ_g
    have hS_L_push : IsSpinTransportAlong h Eh (fun s => Ξ₁ (γ_g s))
        (fun s => (ActualNonlinearMetricPullback.jacobian Ξ₁ (γ_g s)).mulVec (vel_g s)) S_L := by
      refine ⟨hS_L.1, fun s hs => (hpush_geo.2.2 s hs).2.1, ?_, ?_⟩
      · intro s hs i j
        have hd := hS_L.2.2.1 s hs i j
        rw [← (huniq_L s hs).1, ← (huniq_L s hs).2] at hd
        exact hd
      · intro s hs i j
        have hd := hS_L.2.2.2 s hs i j
        rw [← (huniq_L s hs).1, ← (huniq_L s hs).2] at hd
        exact hd
    -- Parallel frame ODE for Mg s := E₁ (γ_g s) * vectorMatrix (S_V s) along γ_g
    have hvelg_cont : ContinuousOn vel_g (Set.Icc (0 : ℝ) 1) :=
      fun s hs => (hgeo_g.2.2 s hs).2.2.continuousWithinAt
    have hMg_vec := (hSP1.2.2.1 Λ g₁ ρ₁ E₁ γ_g vel_g hg₁ hE₁
      (fun s hs => (hgeo_g.2.2 s hs).1) hvelg_cont).1 S_V hS_V
    have hinit_M : ActualNonlinearMetricPullback.jacobian Ξ₁ (γ_g 0) *
        (E₁ (γ_g 0) * FullSpinGroup.vectorMatrix (S_V 0)) =
        Eh (Ξ₁ (γ_g 0)) * FullSpinGroup.vectorMatrix (K_ab * A) := by
      rw [hMg_vec.1, hgeo_g.1, hΞ₁b, hJE_b]
    have hpar := hPA1.2.2.1 Λ g₁ h ρ₁ ρh Eh Ξ₁ γ_g vel_g
      (fun s => E₁ (γ_g s) * FullSpinGroup.vectorMatrix (S_V s)) S_L (K_ab * A)
      hg₁ hh hEh
      (fun s hs => ⟨(hgeo_g.2.2 s hs).1, (hgeo_g.2.2 s hs).2.1,
        (hF_along s hs).1, (hF_along s hs).2.1, (hF_along s hs).2.2⟩)
      hvelg_cont hMg_vec.2 hS_L_push hinit_M 1 ⟨zero_le_one, le_rfl⟩
    rw [← hbc_eq, ← hKV_eq, ← hKL_eq, hΞ₁bc_L] at hpar
    -- Compare the two expressions for J_{Ξ₁}(bc t) * E₁ (bc t) * vectorMatrix (K_V t)
    have hmat_eq : Eh (dL t) * FullSpinGroup.vectorMatrix (K_L t * (K_ab * A)) =
        Eh (dL t) * FullSpinGroup.vectorMatrix (K_R t * A * K_V t) := by
      calc Eh (dL t) * FullSpinGroup.vectorMatrix (K_L t * (K_ab * A))
          = ActualNonlinearMetricPullback.jacobian Ξ₁ (bc t) *
              (E₁ (bc t) * FullSpinGroup.vectorMatrix (K_V t)) := hpar.symm
        _ = (ActualNonlinearMetricPullback.jacobian Ξ₁ (bc t) * E₁ (bc t)) *
              FullSpinGroup.vectorMatrix (K_V t) := (Matrix.mul_assoc _ _ _).symm
        _ = (Eh (dR t) * FullSpinGroup.vectorMatrix (K_R t * A)) *
              FullSpinGroup.vectorMatrix (K_V t) := by rw [hJE_bc]
        _ = Eh (dL t) * FullSpinGroup.vectorMatrix (K_R t * A * K_V t) := by
              rw [← hd_eq, Matrix.mul_assoc, ← FullSpinGroup.vectorMatrix_mul]
    have hdL_mem : dL t ∈ Metric.ball (0 : Point) ρh := by
      rw [← hΞ₁bc_L, hbc_eq]
      exact (hF_along 1 ⟨zero_le_one, le_rfl⟩).2.1
    have hdet_Eh : (Eh (dL t)).det ≠ 0 := gr_frame_det_ne_zero hSP1 Λ h ρh Eh hh hEh (dL t) hdL_mem
    have hcancel := congrArg (fun M : Matrix Index Index ℂ => (Eh (dL t))⁻¹ * M) hmat_eq
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_Eh),
      Matrix.one_mul] at hcancel
    have hvec_eq : FullSpinGroup.vectorMatrix (LL t) = FullSpinGroup.vectorMatrix (LR t) := by
      have hmul := congrArg (fun M : Matrix Index Index ℂ =>
        M * FullSpinGroup.vectorMatrix (B * C)) hcancel
      rw [← FullSpinGroup.vectorMatrix_mul, ← FullSpinGroup.vectorMatrix_mul] at hmul
      dsimp only [LL, LR, AB, BC]
      have hL_assoc : K_L t * (K_ab * A) * (B * C) = K_L t * (K_ab * A * B) * C := by
        simp only [mul_assoc]
      have hR_assoc : K_R t * A * K_V t * (B * C) = K_R t * A * (K_V t * B * C) := by
        simp only [mul_assoc]
      rw [← hL_assoc, ← hR_assoc]
      exact hmul
    exact ⟨hd_eq, hvec_eq⟩
  -- Step 5: Equality at t = 0 and continuity on [0, 1] → exact SL_2 × SL_2 lift equality LL 1 = LR 1
  have h0_eq : LL 0 = LR 0 := by
    have hKL0 : K_L 0 = 1 := by
      have h1 := hDS_L 0 ⟨le_rfl, zero_le_one⟩
      rw [Complex.ofReal_zero, zero_smul, gr_vectorAction_zero] at h1
      have h2 := (hSP1.2.2.2.2.1 Λ h ρh Eh ab hh hEh (hδh_sub hab_ball_a)).2.2.2.2.2.2.2
      exact ((hSP1.2.2.2.2.2.1 Λ h ρh Eh hh hEh).1 ab 0 _ _ _ _ h1 h2).2
    have hbc0_KV0 : bc 0 = b ∧ K_V 0 = 1 := by
      have h1 := hDS_V 0 ⟨le_rfl, zero_le_one⟩
      rw [Complex.ofReal_zero, zero_smul, gr_vectorAction_zero] at h1
      have h2 := (hSP1.2.2.2.2.1 Λ g₁ ρ₁ E₁ b hg₁ hE₁ (hδg_sub hb_dg)).2.2.2.2.2.2.2
      exact (hSP1.2.2.2.2.2.1 Λ g₁ ρ₁ E₁ hg₁ hE₁).1 b 0 _ _ _ _ h1 h2
    have hKR0 : K_R 0 = K_ab := by
      dsimp only [K_R, K_ab]
      rw [hbc0_KV0.1]
    dsimp only [LL, LR, AB, BC]
    rw [hKL0, hbc0_KV0.2, hKR0, one_mul, one_mul]
    simp only [mul_assoc]
  have htc_cont : Continuous (fun t : ℝ => (t : ℂ) • c) :=
    Complex.continuous_ofReal.smul continuous_const
  have hKL_cont : ∀ i j, ContinuousOn (fun t => (K_L t).1.val i j) (Set.Icc (0 : ℝ) 1) := by
    intro i j t ht
    have harg_cont : ContinuousAt
        (fun s : ℝ => (ab, FullSpinGroup.vectorAction AB ((s : ℂ) • c))) t :=
      continuousAt_const.prodMk (ContinuousAt.comp (g := FullSpinGroup.vectorAction AB)
        (f := fun s : ℝ => (s : ℂ) • c) (x := t)
        (gr_vectorAction_continuous AB).continuousAt htc_cont.continuousAt)
    have hmem : (ab, FullSpinGroup.vectorAction AB ((t : ℂ) • c)) ∈
        Metric.ball a δ_h ×ˢ Metric.ball (0 : Point) δ_h :=
      ⟨hab_ball_a, (hprop t ht).2.2.2.1⟩
    exact (ContinuousAt.comp (g := fun p => (KMap_h p).1.val i j)
      (f := fun s : ℝ => (ab, FullSpinGroup.vectorAction AB ((s : ℂ) • c))) (x := t)
      (hKh1_an i j _ hmem).continuousAt harg_cont).continuousWithinAt
  have hLL_cont : ∀ i j, ContinuousOn (fun t => (LL t).1.val i j) (Set.Icc (0 : ℝ) 1) := by
    have h1 := gr_continuousOn_mul_spin hKL_cont (fun _ _ => continuousOn_const) (S₂ := fun _ => AB)
    exact gr_continuousOn_mul_spin h1 (fun _ _ => continuousOn_const) (S₂ := fun _ => C)
  have hbc_cont : ContinuousOn bc (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have harg_cont : ContinuousAt
        (fun s : ℝ => (b, FullSpinGroup.vectorAction B ((s : ℂ) • c))) t :=
      continuousAt_const.prodMk (ContinuousAt.comp (g := FullSpinGroup.vectorAction B)
        (f := fun s : ℝ => (s : ℂ) • c) (x := t)
        (gr_vectorAction_continuous B).continuousAt htc_cont.continuousAt)
    have hmem : (b, FullSpinGroup.vectorAction B ((t : ℂ) • c)) ∈
        Metric.ball (0 : Point) δ_g ×ˢ Metric.ball (0 : Point) δ_g :=
      ⟨hb_dg, (hprop t ht).2.2.1⟩
    exact (ContinuousAt.comp (g := hMap_g)
      (f := fun s : ℝ => (b, FullSpinGroup.vectorAction B ((s : ℂ) • c))) (x := t)
      (hgMap_an _ hmem).continuousAt harg_cont).continuousWithinAt
  have hKV_cont : ∀ i j, ContinuousOn (fun t => (K_V t).1.val i j) (Set.Icc (0 : ℝ) 1) := by
    intro i j t ht
    have harg_cont : ContinuousAt
        (fun s : ℝ => (b, FullSpinGroup.vectorAction B ((s : ℂ) • c))) t :=
      continuousAt_const.prodMk (ContinuousAt.comp (g := FullSpinGroup.vectorAction B)
        (f := fun s : ℝ => (s : ℂ) • c) (x := t)
        (gr_vectorAction_continuous B).continuousAt htc_cont.continuousAt)
    have hmem : (b, FullSpinGroup.vectorAction B ((t : ℂ) • c)) ∈
        Metric.ball (0 : Point) δ_g ×ˢ Metric.ball (0 : Point) δ_g :=
      ⟨hb_dg, (hprop t ht).2.2.1⟩
    exact (ContinuousAt.comp (g := fun p => (KMap_g p).1.val i j)
      (f := fun s : ℝ => (b, FullSpinGroup.vectorAction B ((s : ℂ) • c))) (x := t)
      (hKg1_an i j _ hmem).continuousAt harg_cont).continuousWithinAt
  have hKR_cont : ∀ i j, ContinuousOn (fun t => (K_R t).1.val i j) (Set.Icc (0 : ℝ) 1) := by
    intro i j t ht
    have harg_cont : ContinuousWithinAt
        (fun s : ℝ => (a, FullSpinGroup.vectorAction A (bc s))) (Set.Icc (0 : ℝ) 1) t :=
      continuousWithinAt_const.prodMk (ContinuousAt.comp_continuousWithinAt
        (g := FullSpinGroup.vectorAction A) (f := bc) (x := t)
        (gr_vectorAction_continuous A).continuousAt (hbc_cont t ht))
    have hmem : (a, FullSpinGroup.vectorAction A (bc t)) ∈
        Metric.ball a δ_h ×ˢ Metric.ball (0 : Point) δ_h :=
      ⟨Metric.mem_ball_self hδh_pos, (hprop t ht).2.2.2.2.2⟩
    exact ContinuousAt.comp_continuousWithinAt (g := fun p => (KMap_h p).1.val i j)
      (f := fun s : ℝ => (a, FullSpinGroup.vectorAction A (bc s))) (x := t)
      (hKh1_an i j _ hmem).continuousAt harg_cont
  have hLR_cont : ∀ i j, ContinuousOn (fun t => (LR t).1.val i j) (Set.Icc (0 : ℝ) 1) := by
    have hBC_cont : ∀ i j, ContinuousOn (fun t => (BC t).1.val i j) (Set.Icc (0 : ℝ) 1) := by
      have h1 := gr_continuousOn_mul_spin hKV_cont (fun _ _ => continuousOn_const) (S₂ := fun _ => B)
      exact gr_continuousOn_mul_spin h1 (fun _ _ => continuousOn_const) (S₂ := fun _ => C)
    have hKRA_cont := gr_continuousOn_mul_spin hKR_cont (fun _ _ => continuousOn_const) (S₂ := fun _ => A)
    exact gr_continuousOn_mul_spin hKRA_cont hBC_cont
  have hLL_eq_LR : LL 1 = LR 1 :=
    hSP1.2.1 LL LR hLL_cont hLR_cont h0_eq (fun t ht => (hpointwise t ht).2) 1 ⟨zero_le_one, le_rfl⟩
  -- Step 6: Evaluate at t = 1 where ((1 : ℝ) : ℂ) • c = c
  have hDS_L1 : IsDoubleShift h ρh Eh ab (FullSpinGroup.vectorAction AB c) (dL 1) (K_L 1) := by
    have h1 := hDS_L 1 ⟨zero_le_one, le_rfl⟩
    rw [Complex.ofReal_one, one_smul] at h1
    exact h1
  have hDS_V1 : IsDoubleShift g₁ ρ₁ E₁ b (FullSpinGroup.vectorAction B c) (bc 1) (K_V 1) := by
    have h1 := hDS_V 1 ⟨zero_le_one, le_rfl⟩
    rw [Complex.ofReal_one, one_smul] at h1
    exact h1
  have hDS_R1 : IsDoubleShift h ρh Eh a (FullSpinGroup.vectorAction A (bc 1)) (dR 1) (K_R 1) :=
    hDS_R 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨ab, bc 1, dL 1, dR 1, AB, BC 1, LL 1, LR 1,
    ⟨K_ab, hDS_ab, rfl⟩,
    ⟨K_L 1, hDS_L1, rfl⟩,
    ⟨K_V 1, hDS_V1, rfl⟩,
    ⟨K_R 1, hDS_R1, rfl⟩,
    (hpointwise 1 ⟨zero_le_one, le_rfl⟩).1,
    hLL_eq_LR⟩

/-! ### Part 5: Central element in the physical spin arrow groupoid -/

private theorem gr_central_groupoid
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1) :
    (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
      ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρ →
        IsRadialFrameOn h ρ E →
          IsSourceArrow Λ (germRecordPair Λ h) 0 FullSpinGroup.central (germRecordPair Λ h) ∧
          IsPhysicalSpinIsometry h h ρ E id FullSpinGroup.central ∧
          ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1)) := by
  refine ⟨fun heq => hSP1.2.2.2.2.2.2.1 (congrArg Prod.snd heq), fun Λ h ρ E hh hE => ?_⟩
  have hpa := hPA1.2.2.2.2.2 Λ h ρ E hh hE
  exact ⟨(hSP2.2.2.2.1 Λ (germRecordPair Λ h)).2, hpa.2.1, hpa.2.2⟩

/-! ### Main Theorem Assembly -/

theorem S_8_3_physical_arrow_groupoid_v1_v1
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (hSP2 : T_8_3_record_flow_readout_v1)
    (hPA1 : T_8_3_physical_isometry_hom_v1) :
    T_8_3_physical_arrow_groupoid_v1 :=
  ⟨gr_composite_laws hSP1,
    gr_comp_segment hSP1 hPA1,
    gr_comp_small_ball hSP1 hPA1,
    gr_inverse_cancel hSP1,
    gr_inverse_law hSP1 hSP2 hPA1,
    gr_associativity hSP1 hPA1,
    gr_central_groupoid hSP1 hSP2 hPA1⟩

end ProjectiveTwistorEinsteinGerms.Cards
