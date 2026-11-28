module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_canonical_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_regular_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_flow_exists

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_tractor_normal_core_v1.mp_diff (g : MetricField) (x v μ : Point)
    (hg : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x) :
    DifferentiableAt ℂ (fun y => metricPair (g y) v μ) x := by
  simp only [metricPair, dotProduct, Matrix.mulVec]
  exact DifferentiableAt.fun_sum fun p _ =>
    (DifferentiableAt.fun_sum fun q _ => (hg p q).mul_const (μ q)).const_mul (v p)

theorem S_4_2_tractor_normal_core_v1.chr_diff (g : MetricField) (x v μ : Point) (m : Index)
    (hc : ∀ a b, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x) :
    DifferentiableAt ℂ (fun y => christoffelAction g y v μ m) x := by
  simp only [christoffelAction]
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    ((hc a b).mul_const (v a)).mul_const (μ b)

theorem S_4_2_tractor_normal_core_v1.trVec_diff {σ ρ : Point → ℂ} {μ : Point → Point}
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

theorem S_4_2_tractor_normal_core_v1.conn_diff (Λ : ℂ) (g : MetricField) (x v : Point)
    (u : Fin 6 → ℂ) (l : Fin 6)
    (hg : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x)
    (hc : ∀ a b m, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x) :
    DifferentiableAt ℂ (fun y => trConn Λ g y v u l) x :=
  S_4_2_tractor_normal_core_v1.trVec_diff
    (σ := fun y => -metricPair (g y) v (trMu u))
    (μ := fun y => christoffelAction g y v (trMu u) + ((Λ / 6) * u 0 + u 5) • v)
    (ρ := fun y => -(Λ / 6) * metricPair (g y) v (trMu u))
    (S_4_2_tractor_normal_core_v1.mp_diff g x v (trMu u) hg).fun_neg
    (fun m => (S_4_2_tractor_normal_core_v1.chr_diff g x v (trMu u) m
      (fun a b => hc a b m)).add_const _)
    ((S_4_2_tractor_normal_core_v1.mp_diff g x v (trMu u) hg).const_mul _) l

theorem S_4_2_tractor_normal_core_v1 (hL : T_4_2_tractor_linear)
    (hC : T_4_2_tractor_const_data) (hA : T_4_tractor_canonical_algebra)
    (hR : T_4_tractor_regular_normal) (hG : T_4_2_geodesic_flow_exists) :
    T_4_2_tractor_normal_core := by
  unfold T_4_2_tractor_normal_core
  intro Λ g hE
  have hG' := hG
  unfold T_4_2_geodesic_flow_exists at hG'
  obtain ⟨ρ₀, hρ₀, hball, -⟩ := hG' Λ g hE
  obtain ⟨-, -, -, hric⟩ := hE
  obtain ⟨-, hB, -, -, hExp, hCLM⟩ := hL
  obtain ⟨hcomp, -⟩ := hC
  have hA' := hA
  unfold T_4_tractor_canonical_algebra at hA'
  have hR' := hR
  unfold T_4_tractor_regular_normal at hR'
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ₀, hric] with x hx hricx
  have hxn : ‖x‖ < ρ₀ := mem_ball_zero_iff.mp hx
  obtain ⟨hgan, -, hdet⟩ := hball x hxn
  have hsymN : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hball y (mem_ball_zero_iff.mp hy)).2.1
  have hgd : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x :=
    fun p q => (hgan p q).differentiableAt
  have hcd : ∀ a b m, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x :=
    fun a b m =>
      (ActualMetricCovariantSlotCommutator.analyticAt_connection g x hgan hdet a b m).differentiableAt
  have hAd : ∀ l k, DifferentiableAt ℂ (fun y => trConnCLM Λ g y l k) x := by
    intro l k
    unfold trConnCLM
    exact DifferentiableAt.fun_sum fun a _ =>
      (S_4_2_tractor_normal_core_v1.conn_diff Λ g x (Pi.single a 1) (Pi.single k 1) l hgd
        hcd).smul_const _
  have hAeq : ∀ᶠ y in 𝓝 x, ∀ (l k : Fin 6) (v : Point),
      trConnCLM Λ g y l k v = trConn Λ g y v (Pi.single k 1) l :=
    Filter.Eventually.of_forall fun y l k v => hCLM Λ g y v l k
  refine ⟨hR' Λ g x (trConnCLM Λ g) (fun y => trFormMatAt (g y)) hdet hsymN hricx hAeq hAd
    (fun u u' => hB (g x) u u'), ?_⟩
  have hθ : ∀ v : Point, rayTheta (trConnCLM Λ g) (fun _ => trX) x v = trVec 0 v 0 := by
    intro v
    funext l
    simp only [rayTheta, fderiv_const_apply, _root_.zero_apply, Pi.zero_apply,
      zero_add, hCLM]
    rw [← hExp Λ g x v trX l]
    exact congrFun (hA' Λ g x v 0 0 0).2.1 l
  refine Matrix.ext fun a b => ?_
  simp only [rayMetric, Matrix.of_apply, hθ, hB]
  obtain ⟨ha0, ha5, haμ⟩ := hcomp 0 0 (Pi.single a 1)
  obtain ⟨hb0, hb5, hbμ⟩ := hcomp 0 0 (Pi.single b 1)
  rw [trFormAt, ha0, ha5, haμ, hb0, hb5, hbμ, metricPair, Matrix.mulVec_single_one,
    single_dotProduct, one_mul, Matrix.col_apply]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
