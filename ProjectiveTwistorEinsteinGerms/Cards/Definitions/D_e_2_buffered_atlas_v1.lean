module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient

/-!
# Appendix E.2. Two angular charts of a buffered short-leaf atlas

The input data are an initialized graph and hit in each chart, a working
spacetime radius r and a hit bound M. The graph domain is the Euclidean
spacetime sublevel in the free-coordinate parent of radius 2r.
For distinct charts the transition is evaluated at the first transversal.
Its agreement with every other hit on an overlap is a theorem.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Transverse values in the buffered box whose graph meets the working ball. -/
def e2BufferedUV1 (r M : ℝ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) : Set (Fin 3 → ℂ) :=
  {z | ‖z 0‖ < (M + 1) * r ∧ ‖z 1‖ < (M + 1) * r ∧ ‖z 2‖ < 3 / 2 ∧
    ∃ y ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a y z).1 : EuclideanSpace ℂ Index)‖ < r}

/-- On a genuine overlap a single graph point in the working ball is also
in the other angular parent and yields an admissible hit there. -/
def e2BufferedOV1 (r M : ℝ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a b : Bool) : Set (Fin 3 → ℂ) :=
  if a = b then e2BufferedUV1 r M Γ a
  else {z ∈ e2BufferedUV1 r M Γ a | ∃ y ∈ ball (0 : Fin 2 → ℂ) (2 * r),
    ‖(WithLp.toLp 2 (Γ a y z).1 : EuclideanSpace ℂ Index)‖ < r ∧
    (Γ a y z).2 ≠ 0 ∧ (Γ a y z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
    H b (alphaChartSwap (Γ a y z)) ∈ e2BufferedUV1 r M Γ b}

/-- The finite hit on the opposite transversal, initialized at free coordinate zero. -/
def e2BufferedPhiV1 (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (a b : Bool) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if a = b then z else H b (alphaChartSwap (alphaSection a z))

end ProjectiveTwistorEinsteinGerms.Cards
