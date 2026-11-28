module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_ricci_trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The trace of the middle-curvature endomorphism
`v ↦ R(v, e_b)e_c - (Λ/3)(g_bc v - g(v, e_c) e_b)`. -/
theorem S_4_3_frame_einstein_v1.trace (G : Matrix Index Index ℂ)
    (R : Index → Index → Index → Index → ℂ) (Λ : ℂ) (b c : Index) :
    ∑ a, ((∑ a', ∑ b', ∑ c', (Pi.single a 1 : Point) a' * (Pi.single b 1 : Point) b' *
        (Pi.single c 1 : Point) c' * R a' b' c' a) -
      Λ / 3 * (metricPair G (Pi.single b 1) (Pi.single c 1) * (Pi.single a 1 : Point) a -
        metricPair G (Pi.single a 1) (Pi.single c 1) * (Pi.single b 1 : Point) a)) =
      (∑ a, R a b c a) - Λ * G b c := by
  have hmp : ∀ p q : Index, metricPair G (Pi.single p 1) (Pi.single q 1) = G p q := by
    intro p q
    simp [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [hmp, Finset.sum_sub_distrib]
  have h1 : ∀ a, (∑ a', ∑ b', ∑ c', (Pi.single a 1 : Point) a' * (Pi.single b 1 : Point) b' *
      (Pi.single c 1 : Point) c' * R a' b' c' a) = R a b c a := by
    intro a
    simp [Pi.single_apply]
  have h2 : ∑ a, Λ / 3 * (G b c * (Pi.single a 1 : Point) a - G a c * (Pi.single b 1 : Point) a)
      = Λ / 3 * (4 * G b c - G b c) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    simp [Pi.single_apply]
  simp only [h1, h2]
  ring

theorem S_4_3_frame_einstein_v1 (h₁ : T_4_ricci_trace) : T_4_3_frame_einstein := by
  intro Λ A ιI ξ Hm x hdet hcurv hN b c
  have hgi : rayMetric A ξ Hm x *
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm) x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨hinj, -, -, hN3⟩ := hN
  obtain ⟨L, hL, htr⟩ := hN3 (Pi.single b 1) (Pi.single c 1)
  have hLv : ∀ v : MPt, L.mulVec v = fun m =>
      (∑ a, ∑ b', ∑ c', v a * (Pi.single b 1 : MPt) b' * (Pi.single c 1 : MPt) c' *
        raisedCurvature (rayMetric A ξ Hm)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
          x a b' c' m) -
      (Λ / 3) * (metricPair (rayMetric A ξ Hm x) (Pi.single b 1) (Pi.single c 1) * v m -
        metricPair (rayMetric A ξ Hm x) v (Pi.single c 1) * (Pi.single b 1 : MPt) m) := by
    intro v
    apply hinj
    rw [hL v, hcurv v (Pi.single b 1) (Pi.single c 1)]
  have htrace : L.trace = ∑ a, (L.mulVec (Pi.single a 1)) a := by
    simp [Matrix.trace, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [htrace] at htr
  simp only [hLv] at htr
  rw [S_4_3_frame_einstein_v1.trace] at htr
  rw [h₁ _ _ x hgi b c]
  linear_combination htr

end ProjectiveTwistorEinsteinGerms.Cards
