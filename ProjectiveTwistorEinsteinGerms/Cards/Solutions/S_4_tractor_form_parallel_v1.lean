module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_form_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_christoffel_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_tractor_form_parallel_v1.idx (p : Index) :
    trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem S_4_tractor_form_parallel_v1.mu_vec (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trMu (trVec σ μ ρ) = μ := by
  funext p
  obtain ⟨h0, h5, hu⟩ := S_4_tractor_form_parallel_v1.idx p
  simp [trMu, trVec, h0, h5, hu]

theorem S_4_tractor_form_parallel_v1.mp_split (G B : Matrix Index Index ℂ) (u z : Point) :
    metricPair (B.transpose * G + G * B) u z =
      metricPair G (B.mulVec u) z + metricPair G u (B.mulVec z) := by
  simp only [metricPair, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec u B.transpose, Matrix.vecMul_transpose]

theorem S_4_tractor_form_parallel_v1.mp_expand (G : Matrix Index Index ℂ) (u z : Point) :
    metricPair G u z = ∑ a, ∑ b, u a * G a b * z b := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem S_4_tractor_form_parallel_v1 (h₁ : T_4_christoffel_levi_civita)
    (h₂ : T_4_coord_partial_fderiv) : T_4_tractor_form_parallel := by
  intro Λ g x hdet hsym hgd v u u'
  have hgi : g x * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hsx : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  obtain ⟨-, hcompat⟩ := h₁ g _ x hgi hsym
  obtain ⟨B, hB⟩ : ∃ B : Matrix Index Index ℂ,
      B = Matrix.of fun m b => ∑ a, connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m * v a := ⟨_, rfl⟩
  have hΓ : ∀ μ : Point, christoffelAction g x v μ = B.mulVec μ := by
    intro μ
    funext m
    simp only [christoffelAction, hB, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdG : ∀ a b, fderiv ℂ (fun y => g y a b) x v = (B.transpose * g x + g x * B) a b := by
    intro a b
    rw [(h₂ _ x (hgd a b)).2 v]
    have hfirst : ∀ i, coordPartial i (fun y => g y a b) x = metricFirst g x i a b :=
      fun i => rfl
    simp only [hfirst, hcompat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hB, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hterm : ∀ a b, DifferentiableAt ℂ (fun y => trMu u a * g y a b * trMu u' b) x :=
    fun a b => ((hgd a b).const_mul (trMu u a)).mul_const (trMu u' b)
  have hrow : ∀ a, DifferentiableAt ℂ (fun y => ∑ b, trMu u a * g y a b * trMu u' b) x :=
    fun a => DifferentiableAt.fun_sum (fun b _ => hterm a b)
  have hL : fderiv ℂ (fun y => u 0 * u' 5 + u 5 * u' 0 + metricPair (g y) (trMu u) (trMu u'))
      x v = metricPair (B.transpose * g x + g x * B) (trMu u) (trMu u') := by
    rw [fderiv_const_add]
    have hf : (fun y => metricPair (g y) (trMu u) (trMu u')) =
        fun y => ∑ a, ∑ b, trMu u a * g y a b * trMu u' b := by
      funext y
      exact S_4_tractor_form_parallel_v1.mp_expand _ _ _
    rw [hf, fderiv_fun_sum (fun a _ => hrow a), _root_.sum_apply,
      S_4_tractor_form_parallel_v1.mp_expand]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [fderiv_fun_sum (fun b _ => hterm a b), _root_.sum_apply]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [fderiv_mul_const ((hgd a b).const_mul (trMu u a)), fderiv_const_mul (hgd a b),
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, hdG a b]
    ring
  rw [hL, S_4_tractor_form_parallel_v1.mp_split, ← hΓ, ← hΓ]
  have hmv := S_4_tractor_form_parallel_v1.mu_vec
  have hz : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trVec σ μ ρ 0 = σ := by
    intro σ μ ρ
    simp [trVec]
  have hf5 : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trVec σ μ ρ 5 = ρ := by
    intro σ μ ρ
    simp [trVec]
  have hmpsym : ∀ p q : Point, metricPair (g x) p q = metricPair (g x) q p := by
    intro p q
    rw [S_4_tractor_form_parallel_v1.mp_expand, S_4_tractor_form_parallel_v1.mp_expand,
      Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
      rw [hsx]
      ring))
  have hadd : ∀ p q r : Point, metricPair (g x) (p + q) r =
      metricPair (g x) p r + metricPair (g x) q r := by
    intro p q r
    simp [metricPair, add_dotProduct]
  have hsm : ∀ (c : ℂ) (p r : Point), metricPair (g x) (c • p) r = c * metricPair (g x) p r := by
    intro c p r
    simp [metricPair, smul_dotProduct]
  unfold trConn
  rw [hz, hz, hf5, hf5, hmv, hmv, hmpsym (trMu u) (christoffelAction g x v (trMu u') +
      ((Λ / 6) * u' 0 + u' 5) • v), hadd, hadd, hsm, hsm,
    hmpsym (christoffelAction g x v (trMu u')) (trMu u)]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
