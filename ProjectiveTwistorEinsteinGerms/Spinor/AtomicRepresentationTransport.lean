module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicMassTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicRepresentationTransport

open FiniteAtomicMass AtomicMassTransfer
open scoped BigOperators

universe u v w z t

variable {ι : Type u} {κ : Type v} {M : Type w} {N : Type z} {Z : Type t}
variable [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]
variable [AddCommMonoid Z] [Module ℂ Z]

/-- Literal substitution of each source atom by its finite target
representation. Duplicate target labels are merged by the original Finsupp. -/
def transport (R : ι → κ →₀ ℂ) : (ι →₀ ℂ) →ₗ[ℂ] (κ →₀ ℂ) :=
  Finsupp.linearCombination ℂ R

theorem coefficientMass_transport_le (R : ι → κ →₀ ℂ) (C : ℝ)
    (hR : ∀ i, coefficientMass (R i) ≤ C) (c : ι →₀ ℂ) :
    coefficientMass (transport R c) ≤ C * coefficientMass c := by
  classical
  rw [transport, Finsupp.linearCombination_apply, Finsupp.sum]
  calc
    _ ≤ ∑ i ∈ c.support, coefficientMass (c i • R i) := coefficientMass_sum_le _ _
    _ = ∑ i ∈ c.support, ‖c i‖ * coefficientMass (R i) := by simp only [coefficientMass_smul]
    _ ≤ ∑ i ∈ c.support, ‖c i‖ * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hR i) (norm_nonneg _))
    _ = _ := by
      unfold coefficientMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem eval_transport (V : ι → M) (W : κ → N) (R : ι → κ →₀ ℂ)
    (E : N →ₗ[ℂ] Z) (F : M →ₗ[ℂ] Z)
    (hR : ∀ i, E (synthesis W (R i)) = F (V i)) (c : ι →₀ ℂ) :
    E (synthesis W (transport R c)) = F (synthesis V c) := by
  classical
  let H := E.comp (synthesis W)
  have hH : ∀ i, H (R i) = F (V i) := hR
  change H (transport R c) = _
  rw [transport, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, hH]
  rw [synthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul]

theorem le_mul_mass_of_representations (V : ι → M) (x : atomSpan V) (b C : ℝ)
    (hC : 0 ≤ C)
    (h : ∀ c, synthesis V c = x.val → b ≤ C * coefficientMass c) : b ≤ C * mass V x := by
  by_cases hz : C = 0
  · obtain ⟨s, c, hc, _⟩ := costs_nonempty V x
    simpa only [hz, zero_mul] using h c hc
  · have hp : 0 < C := lt_of_le_of_ne hC (Ne.symm hz)
    rw [mul_comm C (mass V x)]
    apply (div_le_iff₀ hp).mp
    apply le_csInf (costs_nonempty V x)
    rintro s ⟨c, hc, rfl⟩
    apply (div_le_iff₀ hp).mpr
    simpa only [mul_comm C (coefficientMass c)] using h c hc

/-- Output observations separate the ACTUAL target coefficient maps.
Exact source/target observation identities force every transported finite
representation to synthesize that same target, so the ORIGINAL infimum applies. -/
theorem mass_transfer_of_eval {α : Type*} (V : ι → M) (W : κ → N)
    (R : ι → κ →₀ ℂ) (E : α → N →ₗ[ℂ] Z) (F : α → M →ₗ[ℂ] Z)
    (hsep : ∀ x y : N, (∀ a, E a x = E a y) → x = y)
    (hR : ∀ a i, E a (synthesis W (R i)) = F a (V i))
    (C : ℝ) (hC : 0 ≤ C) (hcost : ∀ i, coefficientMass (R i) ≤ C)
    (x : atomSpan V) (y : atomSpan W) (hxy : ∀ a, E a y.val = F a x.val) :
    mass W y ≤ C * mass V x := by
  apply le_mul_mass_of_representations V x _ C hC
  intro c hc
  have ht : synthesis W (transport R c) = y.val := by
    apply hsep
    intro a
    exact (eval_transport V W R (E a) (F a) (hR a) c).trans
      ((congrArg (F a) hc).trans (hxy a).symm)
  exact (mass_le_representation W y (transport R c) ht).trans
    (coefficientMass_transport_le R C hcost c)

theorem exists_transfer_of_atoms {α : Type*} (V : ι → M) (W : κ → N)
    (R : ι → κ →₀ ℂ) (E : α → N →ₗ[ℂ] Z) (F : α → M →ₗ[ℂ] Z)
    (hsep : ∀ x y : N, (∀ a, E a x = E a y) → x = y)
    (hR : ∀ a i, E a (synthesis W (R i)) = F a (V i))
    (C : ℝ) (hC : 0 ≤ C) (hcost : ∀ i, coefficientMass (R i) ≤ C) (x : atomSpan V) :
    ∃ y : atomSpan W, (∀ a, E a y.val = F a x.val) ∧ mass W y ≤ C * mass V x := by
  obtain ⟨s, c, hc, _⟩ := costs_nonempty V x
  let y : atomSpan W := spanSynthesis W (transport R c)
  have hxy : ∀ a, E a y.val = F a x.val := fun a =>
    (eval_transport V W R (E a) (F a) (hR a) c).trans (congrArg (F a) hc)
  exact ⟨y, hxy, mass_transfer_of_eval V W R E F hsep hR C hC hcost x y hxy⟩

end ProjectiveTwistorEinsteinGerms.AtomicRepresentationTransport
end
