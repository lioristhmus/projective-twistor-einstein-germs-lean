module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_sky_sections
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

private theorem segre_spin_change (k : Fin 2) (z : ℂ) (hn : z ≠ 0) :
    p1Spinor false z k = z * p1Spinor true z⁻¹ k := by
  fin_cases k <;> simp [p1Spinor,p1Hat,hn]

theorem S_4_3_segre_sky_sections_v1 : T_4_3_segre_sky_sections := by
  intro ι O φ c Q s hs p
  refine ⟨?_,?_,?_,?_⟩
  · intro a b j
    apply (hs.1 a b j).mul
    apply Differentiable.differentiableOn
    have d₁ : Differentiable ℂ (fun z : ℂ × ℂ => p1Spinor a z.1 p.1) := by
      by_cases h : p.1 = p1Hat a <;> simp [p1Spinor,h]
    have d₂ : Differentiable ℂ (fun z : ℂ × ℂ => p1Spinor b z.2 p.2) := by
      by_cases h : p.2 = p1Hat b <;> simp [p1Spinor,h]
    exact d₁.fun_mul d₂
  · intro a b z i j hi hj
    dsimp only
    rw [hs.2.1 a b z i j hi hj,mul_assoc]
  · intro b z j hn hi hj
    dsimp only
    rw [hs.2.2.1 b z j hn hi hj]
    simp only [zpow_neg_one,zpow_zero,one_mul,nullDir]
    rw [segre_spin_change p.1 z.1 hn]
    field_simp
  · intro a z j hn hi hj
    dsimp only
    rw [hs.2.2.2 a z j hn hi hj]
    simp only [zpow_neg_one,zpow_zero,one_mul,nullDir]
    rw [segre_spin_change p.2 z.2 hn]
    field_simp

end ProjectiveTwistorEinsteinGerms.Cards
