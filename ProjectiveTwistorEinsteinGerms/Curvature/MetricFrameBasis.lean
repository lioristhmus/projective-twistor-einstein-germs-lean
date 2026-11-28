module

public import ProjectiveTwistorEinsteinGerms.Curvature.AnalyticMetricFrame
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The constructed indefinite frame is an actual basis

Linear independence follows from its genuine Gram matrix. The original
physical basis proves the exact dimension; no invertibility witness is added.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MetricFrameBasis

open FixedTangent PlaneWaves MetricFrameOperations IndefiniteMetricFrame Module
open scoped BigOperators

def pairLeftLinear (M : Matrix Index Index ℂ) (w : Point) : Point →ₗ[ℂ] ℂ where
  toFun v := pair M v w
  map_add' v u := by simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simpa only [smul_eq_mul, RingHom.id_apply] using pair_smul_left M c v w

theorem linearIndependent_frame (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) : LinearIndependent ℂ (frameVector M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun v : Point => pairLeftLinear M (frameVector M j) v) hc
  simp only [map_sum, map_smul, LinearMap.map_zero, smul_eq_mul] at h
  change (∑ i, c i * pair M (frameVector M i) (frameVector M j)) = 0 at h
  simp only [IndefiniteMetricFrame.frame_gram M hD hM] at h
  have he : c j * (if j = 0 then 1 else -1) = 0 := by
    simpa only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  exact (mul_eq_zero.mp he).resolve_right (by split_ifs <;> norm_num)

theorem card_eq_finrank_point : Fintype.card (Fin 4) = Module.finrank ℂ Point :=
  (Module.finrank_eq_card_basis PhysicalFrame.complexFrameBasis).symm

def basis (M : Matrix Index Index ℂ) (hD : Admissible M) (hM : ∀ a b, M a b = M b a) :
    Basis (Fin 4) ℂ Point :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_frame M hD hM) card_eq_finrank_point

theorem basis_apply (M : Matrix Index Index ℂ) (hD : Admissible M) (hM : ∀ a b, M a b = M b a)
    (j : Fin 4) : basis M hD hM j = frameVector M j :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (linearIndependent_frame M hD hM)
    card_eq_finrank_point) j

def frameEquiv (M : Matrix Index Index ℂ) (hD : Admissible M) (hM : ∀ a b, M a b = M b a) :
    Point ≃ₗ[ℂ] Point :=
  PhysicalFrame.complexFrameBasis.equiv (basis M hD hM) (Equiv.refl (Fin 4))

theorem frameEquiv_on_seed (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (j : Fin 4) :
    frameEquiv M hD hM (PhysicalFrame.frame j) = frameVector M j := by
  rw [← PhysicalFrame.complexFrameBasis_apply]
  exact (PhysicalFrame.complexFrameBasis.equiv_apply j (basis M hD hM) (Equiv.refl (Fin 4))).trans
    (basis_apply M hD hM j)

end ProjectiveTwistorEinsteinGerms.MetricFrameBasis
