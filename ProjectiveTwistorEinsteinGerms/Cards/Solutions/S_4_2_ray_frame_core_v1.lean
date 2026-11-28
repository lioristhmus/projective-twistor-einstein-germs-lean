module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_pointwise
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_fiber

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_ray_frame_core_v1.mp_diff (g : MetricField) (x v μ : Point)
    (hg : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x) :
    DifferentiableAt ℂ (fun y => metricPair (g y) v μ) x := by
  simp only [metricPair, dotProduct, Matrix.mulVec]
  exact DifferentiableAt.fun_sum fun p _ =>
    (DifferentiableAt.fun_sum fun q _ => (hg p q).mul_const (μ q)).const_mul (v p)

theorem S_4_2_ray_frame_core_v1.chr_diff (g : MetricField) (x v μ : Point) (m : Index)
    (hc : ∀ a b, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x) :
    DifferentiableAt ℂ (fun y => christoffelAction g y v μ m) x := by
  simp only [christoffelAction]
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    ((hc a b).mul_const (v a)).mul_const (μ b)

theorem S_4_2_ray_frame_core_v1.trVec_diff {σ ρ : Point → ℂ} {μ : Point → Point}
    {x : Point} (hσ : DifferentiableAt ℂ σ x)
    (hμ : ∀ m, DifferentiableAt ℂ (fun y => μ y m) x) (hρ : DifferentiableAt ℂ ρ x)
    (l : Fin 6) : DifferentiableAt ℂ (fun y => trVec (σ y) (μ y) (ρ y) l) x := by
  by_cases h0 : l = 0
  · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = σ := by
      funext y
      simp [trVec, h0]
    rw [h]
    exact hσ
  · by_cases h5 : l = 5
    · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = ρ := by
        funext y
        simp [trVec, h5]
      rw [h]
      exact hρ
    · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = fun y => μ y (trUnIdx l) := by
        funext y
        simp [trVec, h0, h5]
      rw [h]
      exact hμ _

/-- The connection matrix `trConnCLM Λ g` is complex differentiable where `g` is analytic and
nondegenerate. -/
theorem S_4_2_ray_frame_core_v1.connCLM_diff (Λ : ℂ) (g : MetricField) (x : Point)
    (hgan : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hdet : (g x).det ≠ 0) (l k : Fin 6) :
    DifferentiableAt ℂ (fun y => trConnCLM Λ g y l k) x := by
  have hgd : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x :=
    fun p q => (hgan p q).differentiableAt
  have hcd : ∀ a b m, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x :=
    fun a b m =>
      (ActualMetricCovariantSlotCommutator.analyticAt_connection g x hgan hdet a b
        m).differentiableAt
  have hconn : ∀ (v : Point) (u : Fin 6 → ℂ) (l : Fin 6),
      DifferentiableAt ℂ (fun y => trConn Λ g y v u l) x := fun v u l =>
    S_4_2_ray_frame_core_v1.trVec_diff
      (σ := fun y => -metricPair (g y) v (trMu u))
      (μ := fun y => christoffelAction g y v (trMu u) + ((Λ / 6) * u 0 + u 5) • v)
      (ρ := fun y => -(Λ / 6) * metricPair (g y) v (trMu u))
      (S_4_2_ray_frame_core_v1.mp_diff g x v (trMu u) hgd).fun_neg
      (fun m => (S_4_2_ray_frame_core_v1.chr_diff g x v (trMu u) m
        (fun a b => hcd a b m)).add_const _)
      ((S_4_2_ray_frame_core_v1.mp_diff g x v (trMu u) hgd).const_mul _) l
  unfold trConnCLM
  exact DifferentiableAt.fun_sum fun a _ => (hconn (Pi.single a 1) (Pi.single k 1) l).smul_const _

/-- Assembly of the frame conditions from the pointwise algebra, the section property and the
`q`-fiber condition; `ξ` is constant and `A` is differentiable since `g` is analytic and
nondegenerate on the ball of radius `ρ₀ > r/5`. -/
theorem S_4_2_ray_frame_core_v1 (hPw : T_4_2_ray_frame_pointwise)
    (hSe : T_4_2_ray_frame_section) (hFi : T_4_2_ray_frame_fiber) : T_4_2_ray_frame_core := by
  unfold T_4_2_ray_frame_core
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx
  obtain ⟨hsec, hdiff⟩ := hSe Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx
  have hxρ : ‖x‖ < ρ₀ := by
    have := hD.2.2.1
    linarith
  obtain ⟨hgan, -, hdet⟩ := hD.2.2.2.2.1 x hxρ
  refine ⟨hsec, differentiableAt_const _,
    fun l k => S_4_2_ray_frame_core_v1.connCLM_diff Λ g x hgan hdet l k,
    fun a b z i hi => ?_⟩
  obtain ⟨hli, hI, hX, hH⟩ := hPw Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx
    a b z i hi
  exact ⟨hli, hdiff a b z i hi, hI, hX, hH,
    hFi Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx a b z i hi⟩

end ProjectiveTwistorEinsteinGerms.Cards
