module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_scalar_graph_cech_orientation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_scalar_graph_cech_orientation_v1.main (σ τ : P1P1Chart) (z : P9Pt)
    (valid : z ∈ k5Overlap σ.swap τ.swap)
    (g : P1P1Chart → ℂ × ℂ → ℂ) (H : P9Pt → ℂ) :
    let q := (z 2,z 4)
    let M := p1p1Mult 1 1 σ τ q
    let m := k5Multiplier σ.swap τ.swap z
    let y := k5Transition σ.swap τ.swap z
    M * m = 1 ∧
      (p1p1CechDelta0 1 1 g σ τ q = -M * H y ↔
        g τ (p1p1Coord σ τ q) = m * g σ q - H y) := by
  intro q M m y
  have unit : M * m = 1 := by
    obtain ⟨h₁,h₀⟩ := valid
    by_cases a : σ.1 = τ.1 <;> by_cases b : σ.2 = τ.2 <;>
      simp [M,m,q,Prod.swap,k5Multiplier,p1p1Mult,p1FactorMult,a,b] at *
    all_goals field_simp [*]
  refine ⟨unit,?_⟩
  change M * g τ (p1p1Coord σ τ q) - g σ q = -M * H y ↔ _
  constructor
  · intro h
    calc
      _ = (M * m) * g τ (p1p1Coord σ τ q) := by rw [unit,one_mul]
      _ = m * g σ q - (M * m) * H y := by linear_combination m * h
      _ = _ := by rw [unit,one_mul]
  · intro h
    rw [h,mul_sub,← mul_assoc,unit,one_mul]
    ring

theorem S_5_scalar_graph_cech_orientation_v1 : T_5_scalar_graph_cech_orientation := by
  unfold T_5_scalar_graph_cech_orientation
  exact S_5_scalar_graph_cech_orientation_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
