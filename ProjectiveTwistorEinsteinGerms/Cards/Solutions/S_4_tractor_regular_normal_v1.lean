module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_regular_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_canonical_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_ricci_trace
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_tractor_regular_normal_v1.idx (p : Index) :
    trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem S_4_tractor_regular_normal_v1.mu_vec (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trMu (trVec σ μ ρ) = μ := by
  funext p
  obtain ⟨h0, h5, hu⟩ := S_4_tractor_regular_normal_v1.idx p
  simp [trMu, trVec, h0, h5, hu]

theorem S_4_tractor_regular_normal_v1.vz (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 0 = σ := by
  simp [trVec]

theorem S_4_tractor_regular_normal_v1.v5 (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 5 = ρ := by
  simp [trVec]

theorem S_4_tractor_regular_normal_v1.x_single : trVec 0 0 1 = (Pi.single 5 1 : Fin 6 → ℂ) := by
  funext k
  fin_cases k <;> simp [trVec]

/-- The middle curvature endomorphism `v ↦ R(v, w)u - (Λ/3)(g(w, u) v - g(v, u) w)`. -/
def S_4_tractor_regular_normal_v1.Lmap (Λ : ℂ) (g : MetricField) (x w u : Point) :
    Point →ₗ[ℂ] Point where
  toFun v := fun m => (∑ a, ∑ b, ∑ c, v a * w b * u c * raisedCurvature g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c m) -
    Λ / 3 * (metricPair (g x) w u * v m - metricPair (g x) v u * w m)
  map_add' v v' := by
    funext m
    have hmp : metricPair (g x) (v + v') u = metricPair (g x) v u + metricPair (g x) v' u := by
      simp [metricPair, add_dotProduct]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hmp]
    ring
  map_smul' c v := by
    funext m
    have hmp : metricPair (g x) (c • v) u = c * metricPair (g x) v u := by
      simp [metricPair, smul_dotProduct]
    have hs : (∑ a, ∑ b, ∑ d, c * v a * w b * u d * raisedCurvature g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b d m) =
        c * ∑ a, ∑ b, ∑ d, v a * w b * u d * raisedCurvature g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b d m := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => by ring)))
    simp only [hmp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hs]
    ring

theorem S_4_tractor_regular_normal_v1 (h₁ : T_4_tractor_canonical_algebra)
    (h₂ : T_4_tractor_curvature) (h₃ : T_4_ricci_trace) : T_4_tractor_regular_normal := by
  intro Λ g x A Hm hdet hsym hEin hA hAd hHm
  have hgi : g x * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hmv := S_4_tractor_regular_normal_v1.mu_vec
  have hvz := S_4_tractor_regular_normal_v1.vz
  have hv5 := S_4_tractor_regular_normal_v1.v5
  have hAx := hA.self_of_nhds
  -- `θ(v) = (0, v, 0)`
  have hθ : ∀ v : MPt, rayTheta A (fun _ => trVec 0 0 1) x v = trVec 0 v 0 := by
    intro v
    funext l
    have h0 : fderiv ℂ (fun _ : MPt => trVec 0 0 1) x = 0 := fderiv_const_apply _
    have hs : ∑ k, A x l k v * trVec 0 0 1 k = A x l 5 v := by
      rw [S_4_tractor_regular_normal_v1.x_single]
      simp [Pi.single_apply]
    simp only [rayTheta, h0, _root_.zero_apply, Pi.zero_apply, zero_add]
    rw [hs, hAx, ← S_4_tractor_regular_normal_v1.x_single, (h₁ Λ g x v v v v).2.1]
  -- the coordinate form vanishes between `I`, `X` and `θ`
  have hIθ : ∀ z : Point, bundleForm (Hm x) (trVec 1 0 (-Λ / 6)) (trVec 0 z 0) = 0 := by
    intro z
    rw [hHm, hvz, hvz, hv5, hv5, hmv]
    simp [metricPair]
  have hXθ : ∀ z : Point, bundleForm (Hm x) (trVec 0 0 1) (trVec 0 z 0) = 0 := by
    intro z
    rw [hHm, hvz, hvz, hv5, hv5, hmv]
    simp [metricPair]
  have hpr : ∀ z : Point, rayProj Λ (Hm x) (trVec 1 0 (-Λ / 6)) (trVec 0 0 1) (trVec 0 z 0) =
      trVec 0 z 0 := by
    intro z
    unfold rayProj
    rw [hIθ, hXθ]
    simp
  have hcurv := h₂ Λ g x A hdet hsym hA hAd
  have hRic : ∀ b c, (∑ a, raisedCurvature g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c a) = Λ * g x b c :=
    fun b c => (h₃ g _ x hgi b c).symm.trans (hEin b c)
  simp only [IsRegularNormalAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v v' h
    rw [hθ, hθ] at h
    have h' := congrArg trMu h
    rwa [hmv, hmv] at h'
  · intro v
    rw [hθ]
    exact ⟨hIθ v, hXθ v⟩
  · intro v w
    exact (hcurv v w v).1
  · intro w u
    refine ⟨LinearMap.toMatrix' (S_4_tractor_regular_normal_v1.Lmap Λ g x w u),
      fun v => ?_, ?_⟩
    · rw [LinearMap.toMatrix'_mulVec, hθ, hθ, (hcurv v w u).2, hpr]
      rfl
    · have hR : (∑ a, ∑ a', ∑ b, ∑ c, (Pi.single a 1 : Point) a' * w b * u c * raisedCurvature g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a' b c a) =
          Λ * metricPair (g x) w u := by
        have h1 : ∀ a, (∑ a', ∑ b, ∑ c, (Pi.single a 1 : Point) a' * w b * u c *
            raisedCurvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              x a' b c a) = ∑ b, ∑ c, w b * u c * raisedCurvature g
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c a := by
          intro a
          simp [Pi.single_apply]
        calc _ = ∑ a, ∑ b, ∑ c, w b * u c * raisedCurvature g
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c a :=
              Finset.sum_congr rfl (fun a _ => h1 a)
          _ = ∑ b, ∑ c, w b * u c * ∑ a, raisedCurvature g
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum])
          _ = ∑ b, ∑ c, w b * u c * (Λ * g x b c) := by simp only [hRic]
          _ = Λ * metricPair (g x) w u := by
              simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      have hmpe : ∀ a, metricPair (g x) (Pi.single a 1) u = ∑ b, g x a b * u b := by
        intro a
        simp [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hM2 : (∑ a, metricPair (g x) (Pi.single a 1) u * w a) = metricPair (g x) w u := by
        show _ = ∑ a, w a * ∑ b, g x a b * u b
        exact Finset.sum_congr rfl (fun a _ => by rw [hmpe]; ring)
      have hM1 : (∑ a, metricPair (g x) w u * (Pi.single a 1 : Point) a) =
          4 * metricPair (g x) w u := by
        simp
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix'_apply,
        S_4_tractor_regular_normal_v1.Lmap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hR, hM1, hM2]
      ring

end ProjectiveTwistorEinsteinGerms.Cards
