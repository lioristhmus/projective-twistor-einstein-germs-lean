module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_O11_jet_span
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A jet-vanishing coefficient vector at `p` is `u₃ (p₁p₂, -p₂, -p₁, 1)` with `u₃ ≠ 0`. -/
theorem S_p1p1_O11_jet_span_v1.form (u : Fin 4 → ℂ) (p : ℂ × ℂ) (hu : u ≠ 0)
    (h0 : u 0 + u 1 * p.1 + u 2 * p.2 + u 3 * (p.1 * p.2) = 0) (h1 : u 1 + u 3 * p.2 = 0)
    (h2 : u 2 + u 3 * p.1 = 0) :
    u 3 ≠ 0 ∧ u = u 3 • ![p.1 * p.2, -p.2, -p.1, 1] := by
  have e : u = u 3 • ![p.1 * p.2, -p.2, -p.1, 1] := by
    funext i
    fin_cases i
    · simp
      linear_combination h0 - p.1 * h1 - p.2 * h2
    · simp
      linear_combination h1
    · simp
      linear_combination h2
    · simp
  refine ⟨fun h3 => hu ?_, e⟩
  rw [e, h3, zero_smul]

/-- The vectors at `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)` already span. -/
theorem S_p1p1_O11_jet_span_v1 : T_p1p1_O11_jet_span := by
  intro S hS
  have hw : ∀ p : ℂ × ℂ, ![p.1 * p.2, -p.2, -p.1, 1] ∈ Submodule.span ℂ S := by
    intro p
    obtain ⟨u, huS, hu0, h0, h1, h2⟩ := hS p
    obtain ⟨h3, e⟩ := S_p1p1_O11_jet_span_v1.form u p hu0 h0 h1 h2
    have : ![p.1 * p.2, -p.2, -p.1, 1] = (u 3)⁻¹ • u :=
      calc ![p.1 * p.2, -p.2, -p.1, 1] = ((u 3)⁻¹ * u 3) • ![p.1 * p.2, -p.2, -p.1, 1] := by
            rw [inv_mul_cancel₀ h3, one_smul]
        _ = (u 3)⁻¹ • (u 3 • ![p.1 * p.2, -p.2, -p.1, 1]) := by rw [smul_smul]
        _ = (u 3)⁻¹ • u := by rw [← e]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span huS)
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have hy : y = (y 0 + y 1 + y 2 + y 3) • ![(0 : ℂ) * 0, -0, -0, 1] +
      (-y 2 - y 0) • ![(1 : ℂ) * 0, -0, -1, 1] + (-y 1 - y 0) • ![(0 : ℂ) * 1, -1, -0, 1] +
      y 0 • ![(1 : ℂ) * 1, -1, -1, 1] := by
    funext i
    fin_cases i
    · simp
    · simp
    · simp
    · simp
      ring
  rw [hy]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (hw (0, 0))
  · exact Submodule.smul_mem _ _ (hw (1, 0))
  · exact Submodule.smul_mem _ _ (hw (0, 1))
  · exact Submodule.smul_mem _ _ (hw (1, 1))

end ProjectiveTwistorEinsteinGerms.Cards
