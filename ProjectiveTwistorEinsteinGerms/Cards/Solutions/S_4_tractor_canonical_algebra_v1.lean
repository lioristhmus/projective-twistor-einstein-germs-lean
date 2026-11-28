module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_canonical_algebra

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_tractor_canonical_algebra_v1.idx (p : Index) :
    trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem S_4_tractor_canonical_algebra_v1.vec_zero (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trVec σ μ ρ 0 = σ := by
  simp [trVec]

theorem S_4_tractor_canonical_algebra_v1.vec_five (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trVec σ μ ρ 5 = ρ := by
  simp [trVec]

theorem S_4_tractor_canonical_algebra_v1.mu_vec (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trMu (trVec σ μ ρ) = μ := by
  funext p
  obtain ⟨h0, h5, hu⟩ := S_4_tractor_canonical_algebra_v1.idx p
  simp [trMu, trVec, h0, h5, hu]

theorem S_4_tractor_canonical_algebra_v1.vec_zero_all : trVec 0 0 0 = 0 := by
  funext l
  simp [trVec]

theorem S_4_tractor_canonical_algebra_v1 : T_4_tractor_canonical_algebra := by
  intro Λ g x v w μ μ'
  have hmp0 : ∀ (m : Matrix Index Index ℂ) (u : Point), metricPair m u 0 = 0 := by
    intro m u
    simp [metricPair]
  have hmp0' : ∀ (m : Matrix Index Index ℂ) (u : Point), metricPair m 0 u = 0 := by
    intro m u
    simp [metricPair]
  have hc0 : christoffelAction g x v 0 = 0 := by
    funext m
    simp [christoffelAction]
  have hz := S_4_tractor_canonical_algebra_v1.vec_zero
  have hf := S_4_tractor_canonical_algebra_v1.vec_five
  have hm := S_4_tractor_canonical_algebra_v1.mu_vec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold trConn
    rw [hm, hz, hf, hmp0, hc0]
    have h : Λ / 6 * 1 + -Λ / 6 = 0 := by ring
    rw [h, zero_smul, add_zero, neg_zero, mul_zero]
    exact S_4_tractor_canonical_algebra_v1.vec_zero_all
  · unfold trConn
    rw [hm, hz, hf, hmp0, hc0]
    congr 1 <;> simp
  · unfold trConn
    rw [hm, hz, hf]
    congr 1
    simp
  · simp only [trForm, hz, hf, hm, hmp0]
    ring
  · simp only [trForm, hz, hf, hm, hmp0]
    ring
  · simp only [trForm, hz, hf, hm, hmp0]
    ring
  · simp only [trForm, hz, hf, hm, hmp0]
    ring
  · simp only [trForm, hz, hf, hm, hmp0']
    ring
  · simp only [trForm, hz, hf, hm, hmp0']
    ring
  · simp only [trForm, hz, hf, hm]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
