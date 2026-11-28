module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_family_realize
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_uniform_bound
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_family_realize_v1.zeta_diff (δ ρ : ℝ) (j : ℕ) :
    DifferentiableOn ℂ (fun p : CechPt => p.2 ^ (-(j : ℤ) - 1)) (cechOverlapDomain δ ρ) := by
  refine DifferentiableOn.zpow differentiableOn_snd (Or.inl fun p hp => ?_)
  have hp' : p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ := hp
  exact hp'.2.1

theorem S_3_1_cech_family_realize_v1.fiber_diff (n a : ℕ) :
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

theorem S_3_1_cech_family_realize_v1.monomial_diff (k : ℕ) (T : Set (Fin k → ℂ))
    (δ ρ : ℝ) (n a j : ℕ) :
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => cechNormalMonomial n a j q.2)
      (T ×ˢ cechOverlapDomain δ ρ) := by
  unfold cechNormalMonomial
  exact (((S_3_1_cech_family_realize_v1.fiber_diff n a).comp
      differentiable_snd).differentiableOn).mul
    ((S_3_1_cech_family_realize_v1.zeta_diff δ ρ j).comp differentiableOn_snd
      fun q hq => hq.2)

theorem S_3_1_cech_family_realize_v1.term_diff (m : ℤ) (k : ℕ) (T : Set (Fin k → ℂ))
    (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ)
    (hc : ∀ n a j : ℕ, DifferentiableOn ℂ (fun t => c t n a j) T) (δ ρ : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => cechNormalTerm m (c q.1) n q.2)
      (T ×ˢ cechOverlapDomain δ ρ) := by
  unfold cechNormalTerm
  refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun j _ => ?_
  exact ((hc n a j).comp differentiableOn_fst fun q hq => hq.1).mul
    (S_3_1_cech_family_realize_v1.monomial_diff k T δ ρ n a j)

theorem S_3_1_cech_family_realize_v1 (h₁ : T_holo_series_differentiable)
    (h₂ : T_3_1_cech_domain_geometry) (h₃ : T_3_1_cech_normal_uniform_bound) :
    T_3_1_cech_family_realize := by
  have hs := h₁
  unfold T_holo_series_differentiable at hs
  have hg := h₂
  unfold T_3_1_cech_domain_geometry at hg
  have hb := h₃
  unfold T_3_1_cech_normal_uniform_bound at hb
  unfold T_3_1_cech_family_realize
  intro m k T c hfam
  have hfam' : IsOpen T ∧ (∀ t ∈ T, CechSupported m (c t)) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ t ∈ T, ∀ n a j : ℕ, ‖c t n a j‖ ≤ A * B ^ n) ∧
      ∀ n a j : ℕ, DifferentiableOn ℂ (fun t => c t n a j) T := hfam
  obtain ⟨hT, -, ⟨A, B, hA, hB, hcb⟩, hcd⟩ := hfam'
  obtain ⟨δ, ρ, hδ, hρ, u, hu, hbound⟩ := hb m A B hA hB
  have hopen : IsOpen (T ×ˢ cechOverlapDomain δ ρ) := hT.prod (hg δ ρ).2.1
  have hq : ∀ n : ℕ, ∀ q ∈ T ×ˢ cechOverlapDomain δ ρ,
      ‖cechNormalTerm m (c q.1) n q.2‖ ≤ u n :=
    fun n q hq => hbound (c q.1) (hcb q.1 hq.1) n q.2 hq.2
  have key := hs ((Fin k → ℂ) × CechPt) ℕ (T ×ˢ cechOverlapDomain δ ρ)
    (fun n q => cechNormalTerm m (c q.1) n q.2) hopen
    (fun n => S_3_1_cech_family_realize_v1.term_diff m k T c hcd δ ρ n) (by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
      exact ⟨ε, hε, hball, u, hu, fun n y hy => hq n y (hball hy)⟩)
  refine ⟨δ, ρ, ?_, fun t ht p hp => key.2 (t, p) ⟨ht, hp⟩⟩
  show IsOpen T ∧ 0 < δ ∧ 1 < ρ ∧
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => cechNormalSeries m (c q.1) q.2)
      (T ×ˢ cechOverlapDomain δ ρ) ∧
    ∃ M : ℝ, ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ, ‖cechNormalSeries m (c t) p‖ ≤ M
  refine ⟨hT, hδ, hρ, key.1, ∑' n, u n, fun t ht p hp => ?_⟩
  show ‖∑' n, cechNormalTerm m (c t) n p‖ ≤ ∑' n, u n
  exact tsum_of_norm_bounded hu.hasSum fun n => hbound (c t) (hcb t ht) n p hp

end ProjectiveTwistorEinsteinGerms.Cards
