module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeSixVerticalGenerators
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
The actual six native solution maps extend the horizontal four-slice to a
ten-dimensional analytic map with marked derivative I. Its local analytic
inverse is constructed, and the actual six-step domain is retained.
This is not yet a descended quotient metric theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeSixFlowChart

open FixedTangent PlaneWaves SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators
open scoped Topology BigOperators

def verticalOrder : List VerticalIndex :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2]

def composite (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ)) :
    List VerticalIndex → (Fin 10 → ℂ) → (Fin 10 → ℂ)
  | [] => horizontalProjection
  | s :: ss => fun x => Φ s (composite Φ ss x, x (verticalSlot s))

def compositeDifferential : List VerticalIndex → End
  | [] => horizontalProjection
  | s :: ss => compositeDifferential ss +
      (ContinuousLinearMap.proj (verticalSlot s)).smulRight (Pi.single (verticalSlot s) (1 : ℂ))

def stepDifferential (s : VerticalIndex) : ((Fin 10 → ℂ) × ℂ) →L[ℂ] (Fin 10 → ℂ) :=
  (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ) +
    (ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ).smulRight (Pi.single (verticalSlot s) (1 : ℂ))

theorem composite_zero (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ))
    (hZero : ∀ s, Φ s (0, 0) = 0) (ss : List VerticalIndex) : composite Φ ss 0 = 0 := by
  induction ss with
  | nil => exact horizontalProjection.map_zero
  | cons s ss ih => simpa only [composite, ih, Pi.zero_apply] using hZero s

theorem analyticAt_composite (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ))
    (hA : ∀ s, AnalyticAt ℂ (Φ s) (0, 0)) (hZero : ∀ s, Φ s (0, 0) = 0)
    (ss : List VerticalIndex) : AnalyticAt ℂ (composite Φ ss) 0 := by
  induction ss with
  | nil => exact horizontalProjection.analyticAt 0
  | cons s ss ih =>
    have hStep : AnalyticAt ℂ (Φ s) (composite Φ ss 0, (0 : ℂ)) := by
      rw [composite_zero Φ hZero ss]
      exact hA s
    exact hStep.comp (f := fun x : Fin 10 → ℂ => (composite Φ ss x, x (verticalSlot s)))
      (x := 0) (ih.prod ((ContinuousLinearMap.proj (verticalSlot s) :
        (Fin 10 → ℂ) →L[ℂ] ℂ).analyticAt 0))

theorem hasFDerivAt_composite (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ))
    (hA : ∀ s, AnalyticAt ℂ (Φ s) (0, 0)) (hZero : ∀ s, Φ s (0, 0) = 0)
    (hD : ∀ s (u : Fin 10 → ℂ) (t : ℂ), fderiv ℂ (Φ s) (0, 0) (u, t) =
      u + t • Pi.single (verticalSlot s) 1)
    (ss : List VerticalIndex) :
    HasFDerivAt (composite Φ ss) (compositeDifferential ss) 0 := by
  have hStep (s : VerticalIndex) : HasFDerivAt (Φ s) (stepDifferential s) (0, 0) := by
    have heq : fderiv ℂ (Φ s) (0, 0) = stepDifferential s := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, t⟩
      exact hD s u t
    rw [← heq]
    exact (hA s).differentiableAt.hasFDerivAt
  induction ss with
  | nil => exact horizontalProjection.hasFDerivAt
  | cons s ss ih =>
    have hs : HasFDerivAt (Φ s) (stepDifferential s) (composite Φ ss 0, (0 : ℂ)) := by
      rw [composite_zero Φ hZero ss]
      exact hStep s
    have hInput := ih.prodMk (ContinuousLinearMap.proj (verticalSlot s) :
      (Fin 10 → ℂ) →L[ℂ] ℂ).hasFDerivAt
    have hComp := hs.comp (f := fun x : Fin 10 → ℂ =>
      (composite Φ ss x, x (verticalSlot s))) 0 hInput
    have heq : (stepDifferential s).comp
        ((compositeDifferential ss).prod (ContinuousLinearMap.proj (verticalSlot s))) =
        compositeDifferential (s :: ss) := by
      apply ContinuousLinearMap.ext
      intro u
      rfl
    rw [heq] at hComp
    simpa only [composite, Function.comp_def] using hComp

variable {A R M : ℝ} {X₀ : Record R}

theorem compositeDifferential_verticalOrder (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    compositeDifferential verticalOrder = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change compositeDifferential verticalOrder x = x
  calc
    _ = horizontalProjection x + ∑ s : VerticalIndex, x (verticalSlot s) •
        verticalField C (generator s) 0 := by
      simp [verticalOrder, compositeDifferential, Fin.sum_univ_three, verticalField_mark]
      abel
    _ = x := marked_parameter_decomposition C x

def Admissible (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ)) (ε : ℝ) :
    List VerticalIndex → (Fin 10 → ℂ) → Prop
  | [] => fun _ => True
  | s :: ss => fun x => Admissible Φ ε ss x ∧
      (composite Φ ss x, x (verticalSlot s)) ∈ Metric.ball (0, 0) ε

theorem eventually_admissible (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ))
    (hA : ∀ s, AnalyticAt ℂ (Φ s) (0, 0)) (hZero : ∀ s, Φ s (0, 0) = 0)
    (ε : ℝ) (hε : 0 < ε) (ss : List VerticalIndex) :
    ∀ᶠ x in nhds (0 : Fin 10 → ℂ), Admissible Φ ε ss x := by
  induction ss with
  | nil => exact Filter.Eventually.of_forall (fun _ => True.intro)
  | cons s ss ih =>
    have hc : ContinuousAt
        (fun x : Fin 10 → ℂ => (composite Φ ss x, x (verticalSlot s))) 0 :=
      (analyticAt_composite Φ hA hZero ss).continuousAt.prodMk
        (ContinuousLinearMap.proj (verticalSlot s) : (Fin 10 → ℂ) →L[ℂ] ℂ).continuous.continuousAt
    have hm : (composite Φ ss 0, (0 : ℂ)) = (0, 0) := by rw [composite_zero Φ hZero ss]
    have hn : ∀ᶠ x in nhds (0 : Fin 10 → ℂ),
        (composite Φ ss x, x (verticalSlot s)) ∈ Metric.ball (0, 0) ε :=
      hc (by
        change Metric.ball (0, 0) ε ∈ nhds (composite Φ ss 0, (0 : ℂ))
        rw [hm]
        exact Metric.ball_mem_nhds (0, 0) hε)
    filter_upwards [ih, hn] with x hTail hSeed
    exact ⟨hTail, hSeed⟩

/-- The inverse is the actual inverse-function construction, not an input field. -/
theorem exists_actual_analytic_chart (F : (Fin 10 → ℂ) → (Fin 10 → ℂ))
    (hA : AnalyticAt ℂ F 0) (hZero : F 0 = 0) (hD : fderiv ℂ F 0 = 1) :
    ∃ e : OpenPartialHomeomorph (Fin 10 → ℂ) (Fin 10 → ℂ),
      (∀ x, e x = F x) ∧ (0 : Fin 10 → ℂ) ∈ e.source ∧
      (0 : Fin 10 → ℂ) ∈ e.target ∧ AnalyticAt ℂ e.symm 0 ∧
      (∀ x ∈ e.source, e.symm (F x) = x) ∧
      ∀ y ∈ e.target, F (e.symm y) = y := by
  have hStrict : HasStrictFDerivAt F
      (ContinuousLinearEquiv.refl ℂ (Fin 10 → ℂ) : (Fin 10 → ℂ) →L[ℂ] (Fin 10 → ℂ)) 0 := by
    have h := hA.hasStrictFDerivAt
    rw [hD] at h
    exact h
  let e := hStrict.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℂ (Fin 10 → ℂ)) F
  have hApply : ∀ x, e x = F x := fun _ => rfl
  have hs : (0 : Fin 10 → ℂ) ∈ e.source :=
    hStrict.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℂ (Fin 10 → ℂ))
  have ht : (0 : Fin 10 → ℂ) ∈ e.target := by
    simpa only [hApply, hZero] using e.map_source hs
  have hInv : AnalyticAt ℂ e.symm (0 : Fin 10 → ℂ) := by
    have h := e.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℂ (Fin 10 → ℂ)) hs hA hD
    simpa only [hApply, hZero] using h
  exact ⟨e, hApply, hs, ht, hInv, (fun x hx => e.left_inv hx), (fun y hy => e.right_inv hy)⟩

/-- Original-input six-solution coordinates with a constructed analytic inverse
and actual source/target balls where every native solution step is admissible. -/
theorem exists_original_native_six_solution_chart
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      (∀ x ∈ Metric.ball (0 : Fin 10 → ℂ) r, Function.Surjective (theta C x) ∧
        Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 ∧
        ∀ u : Fin 10 → ℂ, (∀ v : Fin 10 → ℂ, nativeMetric C x u v = 0) ↔ theta C x u = 0) ∧
      ∃ (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ)) (ε : ℝ), 0 < ε ∧
        (∀ s : VerticalIndex, AnalyticOnNhd ℂ (Φ s) (Metric.ball (0, 0) ε) ∧
          (∀ q ∈ Metric.ball (0 : Fin 10 → ℂ) ε, Φ s (q, 0) = q) ∧
          ∀ y ∈ Metric.ball (0, 0) ε,
            Φ s y ∈ Metric.ball (0 : Fin 10 → ℂ) r ∧
            HasDerivAt (fun t : ℂ => Φ s (y.1, t)) (verticalField C (generator s) (Φ s y)) y.2 ∧
            (∀ u v : Fin 10 → ℂ, nativeMetric C (Φ s y) (spatialDerivative (Φ s) y u)
              (spatialDerivative (Φ s) y v) = nativeMetric C y.1 u v) ∧
            ∀ u : Fin 10 → ℂ, theta C (Φ s y) (spatialDerivative (Φ s) y u) = 0 ↔
              theta C y.1 u = 0) ∧
        fderiv ℂ (composite Φ verticalOrder) 0 = 1 ∧
        ∃ e : OpenPartialHomeomorph (Fin 10 → ℂ) (Fin 10 → ℂ),
          (∀ x, e x = composite Φ verticalOrder x) ∧ e 0 = 0 ∧
          (0 : Fin 10 → ℂ) ∈ e.source ∧ (0 : Fin 10 → ℂ) ∈ e.target ∧
          AnalyticAt ℂ e.symm 0 ∧
          (∀ x ∈ e.source, e.symm (composite Φ verticalOrder x) = x) ∧
          (∀ y ∈ e.target, composite Φ verticalOrder (e.symm y) = y) ∧
          ∃ σ τ : ℝ, 0 < σ ∧ 0 < τ ∧
            (∀ x ∈ Metric.ball (0 : Fin 10 → ℂ) σ,
              x ∈ e.source ∧ Admissible Φ ε verticalOrder x ∧ e x ∈ Metric.ball (0 : Fin 10 → ℂ) r) ∧
            ∀ y ∈ Metric.ball (0 : Fin 10 → ℂ) τ,
              y ∈ e.target ∧ e.symm y ∈ Metric.ball (0 : Fin 10 → ℂ) σ ∧
                y ∈ Metric.ball (0 : Fin 10 → ℂ) r := by
  obtain ⟨C, hConstructed, hC, r, hr, hrC, hRank, Φ, ε, hε, hSix⟩ :=
    exists_original_six_native_solution_packet R M hR hM X₀ hX₀
  have hA (s : VerticalIndex) : AnalyticAt ℂ (Φ s) (0, 0) :=
    (hSix s).1 (0, 0) (Metric.mem_ball_self hε)
  have hZero (s : VerticalIndex) : Φ s (0, 0) = 0 :=
    ((hSix s).2.2.1 0 (Metric.mem_ball_self hε)).1
  have hD := fun s : VerticalIndex => (hSix s).2.2.2.1
  have hCompA := analyticAt_composite Φ hA hZero verticalOrder
  have hCompZero := composite_zero Φ hZero verticalOrder
  have hFD : fderiv ℂ (composite Φ verticalOrder) 0 = 1 := by
    rw [(hasFDerivAt_composite Φ hA hZero hD verticalOrder).fderiv,
      compositeDifferential_verticalOrder C]
  obtain ⟨e, hApply, hs, ht, hInv, hLeft, hRight⟩ :=
    exists_actual_analytic_chart (composite Φ verticalOrder) hCompA hCompZero hFD
  have hEZero : e 0 = 0 := (hApply 0).trans hCompZero
  have hInvZero : e.symm 0 = 0 := by simpa only [hCompZero] using hLeft 0 hs
  have hNear : ∀ᶠ x in nhds (0 : Fin 10 → ℂ), x ∈ e.source ∧
      Admissible Φ ε verticalOrder x ∧ e x ∈ Metric.ball (0 : Fin 10 → ℂ) r := by
    filter_upwards [e.open_source.mem_nhds hs, eventually_admissible Φ hA hZero ε hε verticalOrder]
      with x hSource hAdmissible
    have hPair : (composite Φ [Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2] x,
        x (verticalSlot (Sum.inl 0))) ∈ Metric.ball (0, 0) ε := hAdmissible.2
    have hImage := ((hSix (Sum.inl 0)).2.2.2.2 _ hPair).1
    exact ⟨hSource, hAdmissible, by simpa only [hApply, composite, verticalOrder] using hImage⟩
  obtain ⟨σ, hσ, hSource⟩ := Metric.eventually_nhds_iff.mp hNear
  have hBack : ∀ᶠ y in nhds (0 : Fin 10 → ℂ),
      e.symm y ∈ Metric.ball (0 : Fin 10 → ℂ) σ :=
    hInv.continuousAt (by rw [hInvZero]; exact Metric.ball_mem_nhds 0 hσ)
  have hTargetNear : ∀ᶠ y in nhds (0 : Fin 10 → ℂ), y ∈ e.target ∧
      e.symm y ∈ Metric.ball (0 : Fin 10 → ℂ) σ ∧ y ∈ Metric.ball (0 : Fin 10 → ℂ) r := by
    filter_upwards [e.open_target.mem_nhds ht, hBack] with y hTarget hBackSource
    have hImage := (hSource hBackSource).2.2
    rw [hApply, hRight y hTarget] at hImage
    exact ⟨hTarget, hBackSource, hImage⟩
  obtain ⟨τ, hτ, hTarget⟩ := Metric.eventually_nhds_iff.mp hTargetNear
  refine ⟨C, hConstructed, hC, r, hr, hrC, hRank, Φ, ε, hε, ?_, hFD,
    e, hApply, hEZero, hs, ht, hInv, hLeft, hRight, σ, τ, hσ, hτ, hSource, hTarget⟩
  intro s
  refine ⟨(hSix s).1, (fun q hq => ((hSix s).2.2.1 q hq).1), ?_⟩
  intro y hy
  obtain ⟨hImage, hODE, _hVar, hMetric, _hSmall, _hMul, _hInvMul, _hSurj, _hNorm,
    _hInvNorm, hKernel⟩ := (hSix s).2.2.2.2 y hy
  exact ⟨hImage, hODE, hMetric, hKernel⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeSixFlowChart
