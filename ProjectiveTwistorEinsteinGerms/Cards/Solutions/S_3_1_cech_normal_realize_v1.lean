module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_realize
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_uniform_bound
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_normal_realize_v1.zeta_diff (δ ρ : ℝ) (j : ℕ) :
    DifferentiableOn ℂ (fun p : CechPt => p.2 ^ (-(j : ℤ) - 1)) (cechOverlapDomain δ ρ) := by
  refine DifferentiableOn.zpow differentiableOn_snd (Or.inl fun p hp => ?_)
  have hp' : p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ := hp
  exact hp'.2.1

theorem S_3_1_cech_normal_realize_v1.fiber_diff (n a : ℕ) :
    Differentiable ℂ (fun p : CechPt => cechFiberMonomial n a p.1) := by
  unfold cechFiberMonomial
  have h0 : Differentiable ℂ (fun p : CechPt => p.1 0) := by
    intro p
    exact ((differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) 0) p.1).comp p
      (differentiable_fst (𝕜 := ℂ) (E := CechFiber) (F := ℂ) p)
  have h1 : Differentiable ℂ (fun p : CechPt => p.1 1) := by
    intro p
    exact ((differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) 1) p.1).comp p
      (differentiable_fst (𝕜 := ℂ) (E := CechFiber) (F := ℂ) p)
  exact (Differentiable.fun_pow h0 (n - a)).mul (Differentiable.fun_pow h1 a)

theorem S_3_1_cech_normal_realize_v1.term_diff (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (n : ℕ)
    (δ ρ : ℝ) : DifferentiableOn ℂ (cechNormalTerm m c n) (cechOverlapDomain δ ρ) := by
  unfold cechNormalTerm
  refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun j _ => ?_
  unfold cechNormalMonomial
  exact (differentiableOn_const _).mul
    ((S_3_1_cech_normal_realize_v1.fiber_diff n a).differentiableOn.mul
      (S_3_1_cech_normal_realize_v1.zeta_diff δ ρ j))

theorem S_3_1_cech_normal_realize_v1 (h₁ : T_holo_series_differentiable)
    (h₂ : T_3_1_cech_domain_geometry) (h₃ : T_3_1_cech_normal_uniform_bound) :
    T_3_1_cech_normal_realize := by
  have hs := h₁
  unfold T_holo_series_differentiable at hs
  have hg := h₂
  unfold T_3_1_cech_domain_geometry at hg
  have hb := h₃
  unfold T_3_1_cech_normal_uniform_bound at hb
  unfold T_3_1_cech_normal_realize
  intro m c hc
  have hc' : CechSupported m c ∧ CechExpBounded c := hc
  have hexp : ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n := hc'.2
  obtain ⟨A, B, hA, hB, hcb⟩ := hexp
  obtain ⟨δ, ρ, hδ, hρ, u, hu, hbound⟩ := hb m A B hA hB
  have hopen : IsOpen (cechOverlapDomain δ ρ) := (hg δ ρ).2.1
  have key := hs CechPt ℕ (cechOverlapDomain δ ρ) (fun n => cechNormalTerm m c n) hopen
    (fun n => S_3_1_cech_normal_realize_v1.term_diff m c n δ ρ) (by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
      exact ⟨ε, hε, hball, u, hu, fun n y hy => hbound c hcb n y (hball hy)⟩)
  refine ⟨δ, ρ, ?_, key.2⟩
  show 0 < δ ∧ 1 < ρ ∧ DifferentiableOn ℂ (cechNormalSeries m c) (cechOverlapDomain δ ρ)
  exact ⟨hδ, hρ, key.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
