module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeSpatialIsomorphisms

/-!
The six generators are the original eta-skew coefficient generators, in the
fixed tenSlotEquiv coordinates. Their actual native fields at the mark are
the six vertical coordinate vectors; no alternative Lie algebra or tangent
model is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeSixVerticalGenerators

open FixedTangent PlaneWaves SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanInverse OriginalNativeVerticalBasicness AnalyticLocalFlow
open OriginalNativeCartanCoframe OriginalNativeCartanForms OriginalNativeSpatialIsomorphisms
open OriginalTracefreeSpinCoefficientBasisR1 OriginalIndexSpinTenCoefficientBasisR1
open scoped Topology BigOperators

abbrev VerticalIndex := Fin 3 ⊕ Fin 3

def verticalSlot (s : VerticalIndex) : Fin 10 := tenSlotEquiv (Sum.inr s)

def generator (s : VerticalIndex) : Matrix Index Index ℂ := (tenBasis (verticalSlot s)).2

theorem generator_eq_original_coefficients (s : VerticalIndex) :
    generator s = etaMatrixOfCoefficients (Pi.single s 1) := by
  change etaMatrixOfCoefficients (fun t =>
    (Pi.single (verticalSlot s) (1 : ℂ) : Fin 10 → ℂ) (tenSlotEquiv (Sum.inr t))) = _
  apply congrArg etaMatrixOfCoefficients
  funext t
  simp [verticalSlot, Pi.single_apply]

theorem generator_etaSkew (s : VerticalIndex) : EtaSkew (generator s) :=
  etaSkew_tenObject (Pi.single (verticalSlot s) 1 : Fin 10 → ℂ)

theorem horizontal_component_zero (s : VerticalIndex) : (tenBasis (verticalSlot s)).1 = 0 := by
  funext a
  change (Pi.single (verticalSlot s) (1 : ℂ) : Fin 10 → ℂ) (tenSlotEquiv (Sum.inl a)) = 0
  simp [verticalSlot]

theorem tenCoordinates_generator (s : VerticalIndex) :
    tenCoordinates 0 (generator s) = Pi.single (verticalSlot s) 1 := by
  have h := tenCoordinates_tenBasis (verticalSlot s)
  rw [horizontal_component_zero s] at h
  exact h

variable {A R M : ℝ} {X₀ : Record R}

theorem verticalField_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) (s : VerticalIndex) :
    verticalField C (generator s) 0 = Pi.single (verticalSlot s) 1 := by
  rw [verticalField, inverseCoframe_mark]
  change tenCoordinates 0 (generator s) = Pi.single (verticalSlot s) 1
  exact tenCoordinates_generator s

def horizontalProjection : End :=
  ∑ a : Index, (ContinuousLinearMap.proj (tenSlotEquiv (Sum.inl a))).smulRight
    (Pi.single (tenSlotEquiv (Sum.inl a)) (1 : ℂ))

/-- The actual marked horizontal and six vertical columns reconstruct every native parameter. -/
theorem marked_parameter_decomposition (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Fin 10 → ℂ) :
    horizontalProjection x + ∑ s : VerticalIndex, x (verticalSlot s) •
      verticalField C (generator s) 0 = x := by
  simp_rw [verticalField_mark]
  ext k
  obtain ⟨i, rfl⟩ := tenSlotEquiv.surjective k
  cases i with
  | inl a => simp [horizontalProjection, verticalSlot, Pi.single_apply]
  | inr s =>
    cases s with
    | inl i => simp [horizontalProjection, verticalSlot, Pi.single_apply]
    | inr i => simp [horizontalProjection, verticalSlot, Pi.single_apply]

/-- The true full marked derivative of a native solution, including its time column. -/
theorem marked_joint_derivative (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (s : VerticalIndex) (Φ : (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ))
    (hΦ : DifferentiableAt ℂ Φ (0, 0)) (hZero : Φ (0, 0) = 0)
    (hInit : ∀ u : Fin 10 → ℂ, fderiv ℂ Φ (0, 0) (u, 0) = u)
    (hODE : HasDerivAt (fun t : ℂ => Φ (0, t)) (verticalField C (generator s) (Φ (0, 0))) 0)
    (u : Fin 10 → ℂ) (t : ℂ) :
    fderiv ℂ Φ (0, 0) (u, t) = u + t • Pi.single (verticalSlot s) 1 := by
  have hTime := time_fderiv_eq Φ (verticalField C (generator s)) (0, 0) hΦ hODE
  rw [hZero, verticalField_mark] at hTime
  have hArg : (u, t) = (u, 0) + t • ((0 : Fin 10 → ℂ), (1 : ℂ)) := by
    apply Prod.ext <;> simp
  rw [hArg, map_add, map_smul, hInit, hTime]

/-- Choose the six ACTUAL native solution families on one positive joint
domain. Finiteness is used only for this six-element neighborhood intersection. -/
theorem exists_original_six_native_solution_packet
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      (∀ x ∈ Metric.ball (0 : Fin 10 → ℂ) r, Function.Surjective (theta C x) ∧
        Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 ∧
        ∀ u : Fin 10 → ℂ, (∀ v : Fin 10 → ℂ, nativeMetric C x u v = 0) ↔ theta C x u = 0) ∧
      ∃ (Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ)) (ε : ℝ), 0 < ε ∧
        ∀ s : VerticalIndex,
          AnalyticOnNhd ℂ (Φ s) (Metric.ball (0, 0) ε) ∧
          AnalyticOnNhd ℂ (fun y => Ring.inverse (spatialDerivative (Φ s) y))
            (Metric.ball (0, 0) ε) ∧
          (∀ q ∈ Metric.ball (0 : Fin 10 → ℂ) ε, Φ s (q, 0) = q ∧
            fderiv ℂ (fun p => Φ s (p, 0)) q = ContinuousLinearMap.id ℂ (Fin 10 → ℂ) ∧
            ∀ u : Fin 10 → ℂ, fderiv ℂ (Φ s) (q, 0) (u, 0) = u) ∧
          (∀ (u : Fin 10 → ℂ) (t : ℂ), fderiv ℂ (Φ s) (0, 0) (u, t) =
            u + t • Pi.single (verticalSlot s) 1) ∧
          ∀ y ∈ Metric.ball (0, 0) ε,
            Φ s y ∈ Metric.ball (0 : Fin 10 → ℂ) r ∧
            HasDerivAt (fun t : ℂ => Φ s (y.1, t)) (verticalField C (generator s) (Φ s y)) y.2 ∧
            (∀ u : Fin 10 → ℂ, HasDerivAt (fun t : ℂ => fderiv ℂ (Φ s) (y.1, t) (u, 0))
              (fderiv ℂ (verticalField C (generator s)) (Φ s y)
                (fderiv ℂ (Φ s) y (u, 0))) y.2) ∧
            (∀ u v : Fin 10 → ℂ, nativeMetric C (Φ s y) (spatialDerivative (Φ s) y u)
              (spatialDerivative (Φ s) y v) = nativeMetric C y.1 u v) ∧
            ‖1 - spatialDerivative (Φ s) y‖ < (1 / 2 : ℝ) ∧
            spatialDerivative (Φ s) y * Ring.inverse (spatialDerivative (Φ s) y) = 1 ∧
            Ring.inverse (spatialDerivative (Φ s) y) * spatialDerivative (Φ s) y = 1 ∧
            Function.Surjective (spatialDerivative (Φ s) y) ∧
            ‖spatialDerivative (Φ s) y‖ ≤ 2 ∧ ‖Ring.inverse (spatialDerivative (Φ s) y)‖ ≤ 2 ∧
            ∀ u : Fin 10 → ℂ, theta C (Φ s y) (spatialDerivative (Φ s) y u) = 0 ↔
              theta C y.1 u = 0 := by
  obtain ⟨C, hConstructed, hC, r, hr, hrC, hRank, hSolutions⟩ :=
    exists_original_native_vertical_spatial_isomorphisms R M hR hM X₀ hX₀
  have hEach := fun s : VerticalIndex =>
    hSolutions (generator s) (generator_etaSkew s) 0 (Metric.mem_ball_self hr)
  let Φ : VerticalIndex → (Fin 10 → ℂ) × ℂ → (Fin 10 → ℂ) :=
    fun s => Classical.choose (hEach s)
  let δ : VerticalIndex → ℝ := fun s => Classical.choose (Classical.choose_spec (hEach s))
  have hSelected (s : VerticalIndex) := Classical.choose_spec (Classical.choose_spec (hEach s))
  have hNear : ∀ᶠ y in nhds (0 : (Fin 10 → ℂ) × ℂ),
      ∀ s : VerticalIndex, y ∈ Metric.ball (0, 0) (δ s) :=
    Filter.eventually_all.mpr (fun s => Metric.ball_mem_nhds (0, 0) (hSelected s).1)
  obtain ⟨ε, hε, hDomain⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨C, hConstructed, hC, r, hr, hrC, hRank, Φ, ε, hε, ?_⟩
  intro s
  have hA := (hSelected s).2.1
  have hInv := (hSelected s).2.2.1
  have hInit := (hSelected s).2.2.2.1
  have hSol := (hSelected s).2.2.2.2
  refine ⟨(fun y hy => hA y (hDomain hy s)), (fun y hy => hInv y (hDomain hy s)), ?_, ?_,
    (fun y hy => hSol y (hDomain hy s))⟩
  · intro q hq
    have hPair := hDomain (zero_section_mem_ball (0 : Fin 10 → ℂ) q ε hq) s
    have hqδ : q ∈ Metric.ball 0 (δ s) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_fst_le ((q, (0 : ℂ)) - ((0 : Fin 10 → ℂ), 0))).trans_lt
        (show ‖(q, (0 : ℂ)) - ((0 : Fin 10 → ℂ), 0)‖ < δ s from by
          simpa only [Metric.mem_ball, dist_eq_norm] using hPair)
    exact hInit q hqδ
  · have hBase : ((0 : Fin 10 → ℂ), (0 : ℂ)) ∈ Metric.ball (0, 0) (δ s) :=
      Metric.mem_ball_self (hSelected s).1
    have hInitial := hInit 0 (Metric.mem_ball_self (hSelected s).1)
    exact marked_joint_derivative C s (Φ s) (hA (0, 0) hBase).differentiableAt
      hInitial.1 hInitial.2.2 (hSol (0, 0) hBase).2.1

end ProjectiveTwistorEinsteinGerms.OriginalNativeSixVerticalGenerators
