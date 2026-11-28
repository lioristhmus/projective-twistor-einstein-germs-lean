module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanStructure
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualBilinearMetricDerivative

/-!
Actual infinitesimal basicness on the original native ten-chart. Lie
derivatives include the derivative of the varying vertical field. No quotient
or flow-preservation conclusion is inserted as an assumption or claimed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeVerticalBasicness

open FixedTangent PlaneWaves SpinConnectionAlgebra FiniteCurvature MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeCartanStructure OriginalIndexSpinTenCoefficientBasisR1
open OriginalRecordTenCoordinateRoundtripR1 OriginalConstantBasisDataJacobiR1
open ActualBilinearMetricDerivative Filter
open Matrix
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

theorem matrixAction_eq_mulVec (B : Matrix Index Index ℂ) (u : Point) :
    matrixAction B u = B *ᵥ u := rfl

def verticalField (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (x : Column) : Column :=
  inverseCoframe C x (tenCoordinates 0 B)

def nativeMetric (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u v : Column) : ℂ := pair metric (theta C x u) (theta C x v)

/-- Coordinate expression of the Lie derivative of a one-form on constant u. -/
def lieTheta (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (Z : Column → Column) (x u : Column) : Point :=
  (fderiv ℂ (theta C) x (Z x)) u + theta C x (fderiv ℂ Z x u)

/-- Actual Lie derivative of the covariant metric, retaining both DZ terms. -/
def lieMetric (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (Z : Column → Column) (x u v : Column) : ℂ :=
  fderiv ℂ (fun y => nativeMetric C y u v) x (Z x) +
    nativeMetric C x (fderiv ℂ Z x u) v + nativeMetric C x u (fderiv ℂ Z x v)

theorem split_vertical (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (x : Column)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    (theta C x (verticalField C B x), omega C x (verticalField C B x)) = (0, B) := by
  rw [split_apply]
  have he := congrArg (fun T : End => T (tenCoordinates 0 B)) (coframe_inverse C x h)
  change coframe C x (verticalField C B x) = tenCoordinates 0 B at he
  rw [he]
  exact tenObject_tenCoordinates 0 B hB

theorem theta_vertical (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (x : Column)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) : theta C x (verticalField C B x) = 0 :=
  congrArg Prod.fst (split_vertical C B hB x h)

theorem omega_vertical (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (x : Column)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) : omegaMatrix C x (verticalField C B x) = B := by
  ext i j
  exact congrFun (congrFun (congrArg Prod.snd (split_vertical C B hB x h)) i) j

theorem analyticAt_verticalField (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) : AnalyticAt ℂ (verticalField C B) x := by
  exact ((ContinuousLinearMap.apply ℂ Column (tenCoordinates 0 B)).analyticAt
    (inverseCoframe C x)).comp (analyticAt_inverseCoframe C x hx h)

theorem theta_kernel_iff (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    theta C x u = 0 ↔ ∃ B : Matrix Index Index ℂ, EtaSkew B ∧ u = verticalField C B x := by
  constructor
  · intro hu
    let B := omegaMatrix C x u
    have hB : EtaSkew B := omega_etaSkew C x u
    have hr : tenCoordinates (theta C x u) B = coframe C x u := split_roundtrip C x u
    rw [hu] at hr
    have hi := congrArg (fun T : End => T u) (inverse_coframe C x h)
    refine ⟨B, hB, ?_⟩
    change u = inverseCoframe C x (tenCoordinates 0 B)
    rw [hr]
    exact hi.symm
  · rintro ⟨B, hB, rfl⟩
    exact theta_vertical C B hB x h

/-- Derive the varying-field Lie identity from the actual torsion equation. -/
theorem lieTheta_vertical (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (B : Matrix Index Index ℂ) (hB : EtaSkew B)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) (u : Column) :
    lieTheta C (verticalField C B) x u = -matrixAction B (theta C x u) := by
  have hθ := analyticAt_theta C x hx
  have hZ := analyticAt_verticalField C B x hx h
  have hnear : ∀ᶠ y in 𝓝 x, ‖1 - coframe C y‖ < (1 / 2 : ℝ) :=
    ((continuousAt_const.sub (analyticAt_coframe C x hx).continuousAt).norm).eventually
      (gt_mem_nhds h)
  have he : (fun y => theta C y (verticalField C B y)) =ᶠ[𝓝 x] (fun _ => (0 : Point)) :=
    hnear.mono (fun y hy => theta_vertical C B hB y hy)
  have hd := (he.fderiv (𝕜 := ℂ)).self_of_nhds
  rw [fderiv_clm_apply hθ.differentiableAt hZ.differentiableAt] at hd
  have hconst : fderiv ℂ (fun _ : Column => (0 : Point)) x = 0 := by simp
  rw [hconst] at hd
  have hp := congrArg (fun L : Column →L[ℂ] Point => L u) hd
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply] at hp
  have hp' : (fderiv ℂ (theta C) x u) (verticalField C B x) +
      theta C x (fderiv ℂ (verticalField C B) x u) = 0 := by
    simpa only [add_comm] using hp
  have ht := torsion_equation C hC x hx (verticalField C B x) u
  rw [exterior_eq (theta C) x (verticalField C B x) u hθ,
    omega_vertical C B hB x h, theta_vertical C B hB x h] at ht
  have hz (N : Matrix Index Index ℂ) : matrixAction N (0 : Point) = 0 := by
    change N *ᵥ (0 : Point) = 0
    exact Matrix.mulVec_zero N
  rw [hz, sub_zero] at ht
  apply eq_neg_of_add_eq_zero_left
  change (fderiv ℂ (theta C) x (verticalField C B x)) u +
      theta C x (fderiv ℂ (verticalField C B) x u) + matrixAction B (theta C x u) = 0
  calc
    _ = ((fderiv ℂ (theta C) x (verticalField C B x)) u -
        (fderiv ℂ (theta C) x u) (verticalField C B x) + matrixAction B (theta C x u)) +
        ((fderiv ℂ (theta C) x u) (verticalField C B x) +
          theta C x (fderiv ℂ (verticalField C B) x u)) := by abel
    _ = 0 := by rw [ht, hp', add_zero]

theorem lieMetric_leibniz (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (Z : Column → Column) (x : Column) (hx : x ∈ Metric.ball 0 C.radius) (u v : Column) :
    lieMetric C Z x u v =
      pair metric (lieTheta C Z x u) (theta C x v) +
        pair metric (theta C x u) (lieTheta C Z x v) := by
  have hθ := analyticAt_theta C x hx
  have hu := hθ.differentiableAt.clm_apply (differentiableAt_const u)
  have hv := hθ.differentiableAt.clm_apply (differentiableAt_const v)
  unfold lieMetric nativeMetric
  rw [fderiv_pair metric _ _ x (Z x) hu hv,
    fderiv_eval_const (theta C) x (Z x) u hθ, fderiv_eval_const (theta C) x (Z x) v hθ]
  simp only [lieTheta, pair_add_left, pair_add_right]
  abel

theorem lieMetric_vertical_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (B : Matrix Index Index ℂ) (hB : EtaSkew B)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) (u v : Column) :
    lieMetric C (verticalField C B) x u v = 0 := by
  rw [lieMetric_leibniz C (verticalField C B) x hx u v,
    lieTheta_vertical C hC B hB x hx h u, lieTheta_vertical C hC B hB x hx h v,
    pair_neg_left, pair_neg_right, ← neg_add, matrixAction_eq_mulVec, matrixAction_eq_mulVec,
    eta_skew_pair B hB (theta C x u) (theta C x v), neg_zero]

theorem nativeMetric_vertical_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (x v : Column)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    nativeMetric C x (verticalField C B x) v = 0 := by
  simp only [nativeMetric, theta_vertical C B hB x h, pair, Pi.zero_apply, mul_zero,
    zero_mul, Finset.sum_const_zero]

/-- Original-input endpoint with a constructed coframe and positive domain.
This is actual infinitesimal basicness, not yet a flow quotient theorem. -/
theorem exists_original_infinitesimal_basicness (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      ∀ x ∈ Metric.ball (0 : Column) r, ∀ B : Matrix Index Index ℂ, EtaSkew B →
        AnalyticAt ℂ (verticalField C B) x ∧ theta C x (verticalField C B x) = 0 ∧
        omegaMatrix C x (verticalField C B x) = B ∧
        (∀ u : Column, lieTheta C (verticalField C B) x u = -matrixAction B (theta C x u)) ∧
        (∀ u v : Column, lieMetric C (verticalField C B) x u v = 0) ∧
        (∀ v : Column, nativeMetric C x (verticalField C B x) v = 0) := by
  obtain ⟨C, hConstructed, hC⟩ := exists_original_ten_coframe_chart R M hR hM X₀ hX₀
  obtain ⟨r, hr, hrC, _, hInv⟩ := exists_inverse_radius C
  refine ⟨C, hConstructed, hC, r, hr, hrC, ?_⟩
  intro x hx B hB
  have hxC := Metric.ball_subset_ball hrC hx
  have hs := (hInv x hx).1
  exact ⟨analyticAt_verticalField C B x hxC hs, theta_vertical C B hB x hs,
    omega_vertical C B hB x hs, lieTheta_vertical C hC B hB x hxC hs,
    lieMetric_vertical_zero C hC B hB x hxC hs,
    (fun v => nativeMetric_vertical_zero C B hB x v hs)⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeVerticalBasicness
