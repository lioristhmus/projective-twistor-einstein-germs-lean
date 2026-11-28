module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_transition_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- `η(A u, A v)` for `g` with `Aᵀ m A = η` is `η(u, v)`. -/
theorem S_4_2_ray_transition_theta_v1.pair_frame (m A : Matrix Index Index ℂ)
    (h : A.transpose * m * A = metric) (u v : Point) :
    metricPair m (A.mulVec u) (A.mulVec v) = metricPair metric u v := by
  rw [← h]
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u A.transpose,
    Matrix.vecMul_transpose]

/-- A matrix with nonzero determinant is injective on vectors. -/
theorem S_4_2_ray_transition_theta_v1.mulVec_inj (M : Matrix (Fin 6) (Fin 6) ℂ) (h : M.det ≠ 0)
    (u v : Fin 6 → ℂ) (huv : M.mulVec u = M.mulVec v) : u = v := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  calc u = (M⁻¹ * M).mulVec u := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
    _ = (M⁻¹ * M).mulVec v := by rw [← Matrix.mulVec_mulVec, huv, Matrix.mulVec_mulVec]
    _ = v := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]

/-- `θ(a v) = a θ(v)`. -/
theorem S_4_2_ray_transition_theta_v1.theta_smul (a : ℂ) (v : Point) :
    trTheta (a • v) = a • trTheta v := by
  funext l
  simp only [trTheta, trVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Read in the frame of the chart `j`, both sides are `θ(γ'(τ))`: the left one by the transition
formula of the bundle core and the transport of `θ(k)` along a null geodesic, the right one by the
velocity of the hit. The frame matrix is invertible. -/
theorem S_4_2_ray_transition_theta_v1 (hTB : T_4_2_tractor_bundle_core)
    (hTN : T_4_2_tractor_transport_null) (hFM : T_4_2_tractor_frame_matrix)
    (hCD : T_4_2_tractor_const_data) (hTL : T_4_2_tractor_linear) (hNR : T_4_2_null_readout) :
    T_4_2_ray_transition_theta := by
  unfold T_4_2_ray_transition_theta
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ i j w hw
  obtain ⟨-, -, -, -, -, -, hG⟩ := hTB Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ
  obtain ⟨τ, ⟨hτ, -, hvel⟩, hGu⟩ := hG i j w hw
  obtain ⟨-, -, -, -, hball, hFr, hGf, hKb, hρb, -⟩ := id hD
  obtain ⟨-, -, hCD3, -⟩ := hCD
  obtain ⟨-, -, hlin3, -⟩ := hTL
  have hwU : w ∈ canonChart r (e i) := hw.1
  have hφU : φ i j w ∈ canonChart r (e j) := (hφ i j w hw).1
  have hyi : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hwU.1 hrR
  have hyj : ‖hitBase (e j) (φ i j w)‖ < R := lt_of_lt_of_le hφU.1 hrR
  have hki : ‖canonDir F (e i) w‖ < K := hKb (e i) _ (hitDir w) hyi hwU.2.1 hwU.2.2
  have hFi : (F (hitBase (e i) w)).transpose * g (hitBase (e i) w) * F (hitBase (e i) w) =
      metric := (hFr.2 _ (mem_ball_zero_iff.mpr hyi)).2.1
  have hFj : (F (hitBase (e j) (φ i j w))).transpose * g (hitBase (e j) (φ i j w)) *
      F (hitBase (e j) (φ i j w)) = metric := (hFr.2 _ (mem_ball_zero_iff.mpr hyj)).2.1
  have hnull : metricPair (g (hitBase (e i) w)) (canonDir F (e i) w) (canonDir F (e i) w) = 0 := by
    rw [canonDir, S_4_2_ray_transition_theta_v1.pair_frame _ _ hFi]
    exact hNR.1 _ _
  obtain ⟨-, hPθ, -⟩ := hTN Λ g γ P ρ₀ R K T hball hGf hP hρb (hitBase (e i) w)
    (canonDir F (e i) w) hyi hki hnull τ (lt_of_lt_of_le hτ hTm)
  have hM : (trFrameMat (F (hitBase (e j) (φ i j w)))).det ≠ 0 := (hFM _ _ hFj).2
  have hL : trFrame (F (hitBase (e j) (φ i j w)))
      ((tractorTransition F γ P Tm e φ i j w).mulVec (tractorT e i w)) =
      trTheta (deriv (γ (hitBase (e i) w) (canonDir F (e i) w)) τ) := by
    rw [hGu]
    have h1 : trFrame (F (hitBase (e i) w)) (tractorT e i w) = trTheta (canonDir F (e i) w) :=
      hCD3 _ _ _ _
    rw [h1]
    exact hPθ
  have hR : trFrame (F (hitBase (e j) (φ i j w)))
      ((hitContactScale F γ Tm e φ i j w)⁻¹ • tractorT e j (φ i j w)) =
      trTheta (deriv (γ (hitBase (e i) w) (canonDir F (e i) w)) τ) := by
    rw [hvel, ← hlin3, Matrix.mulVec_smul, hlin3]
    have h2 : trFrame (F (hitBase (e j) (φ i j w))) (tractorT e j (φ i j w)) =
        trTheta (canonDir F (e j) (φ i j w)) := hCD3 _ _ _ _
    rw [h2, S_4_2_ray_transition_theta_v1.theta_smul]
  exact S_4_2_ray_transition_theta_v1.mulVec_inj _ hM _ _ (by rw [hlin3, hlin3, hL, hR])

end ProjectiveTwistorEinsteinGerms.Cards
