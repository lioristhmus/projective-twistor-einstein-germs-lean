module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicMassTransfer

open FiniteAtomicMass
open scoped BigOperators

universe u v w z

variable {ι : Type u} {κ : Type v} {M : Type w} {N : Type z}
variable [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]

def atomElement (V : ι → M) (i : ι) : atomSpan V :=
  ⟨V i, Submodule.subset_span ⟨i, rfl⟩⟩

def spanSynthesis (V : ι → M) : (ι →₀ ℂ) →ₗ[ℂ] atomSpan V :=
  (synthesis V).codRestrict (atomSpan V) (fun c => by
    rw [atomSpan, ← Finsupp.range_linearCombination]
    exact ⟨c, rfl⟩)

theorem spanSynthesis_val (V : ι → M) (c : ι →₀ ℂ) :
    (spanSynthesis V c).val = synthesis V c := rfl

theorem spanSynthesis_single (V : ι → M) (i : ι) (c : ℂ) :
    spanSynthesis V (Finsupp.single i c) = c • atomElement V i := by
  apply Subtype.ext
  exact Finsupp.linearCombination_single ℂ (v := V) c i

theorem spanSynthesis_sum (V : ι → M) (c : ι →₀ ℂ) :
    spanSynthesis V c = ∑ i ∈ c.support, c i • atomElement V i := by
  apply Subtype.ext
  simp only [spanSynthesis_val, synthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul, atomElement]

theorem mass_sum_le {α : Type*} (W : κ → N) (s : Finset α) (f : α → atomSpan W) :
    mass W (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mass_zero, le_refl]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (mass_add_le W _ _).trans (add_le_add le_rfl ih)

theorem coefficientMass_sum_le {α : Type*} {β : Type*} (s : Finset α) (f : α → β →₀ ℂ) :
    coefficientMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, coefficientMass_zero, le_refl]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (coefficientMass_add_le _ _).trans (add_le_add le_rfl ih)

theorem coefficientMass_single {α : Type*} (i : α) (c : ℂ) :
    coefficientMass (Finsupp.single i c) = ‖c‖ := by
  classical
  by_cases hc : c = 0
  · subst c
    simp only [Finsupp.single_zero, coefficientMass_zero, norm_zero]
  · simp only [coefficientMass, Finsupp.support_single _ hc, Finset.sum_singleton,
      Finsupp.single_eq_same]

/-- Finite representation estimate. Atom labels can merge: the triangle
inequality retains the exact coefficient sum and introduces no arity loss. -/
theorem mapped_representation_le (V : ι → M) (W : κ → N)
    (F : atomSpan V →ₗ[ℂ] atomSpan W) (C : ℝ)
    (hF : ∀ i, mass W (F (atomElement V i)) ≤ C) (c : ι →₀ ℂ) :
    mass W (F (spanSynthesis V c)) ≤ C * coefficientMass c := by
  classical
  rw [spanSynthesis_sum, map_sum]
  calc
    _ ≤ ∑ i ∈ c.support, mass W (F (c i • atomElement V i)) := mass_sum_le W _ _
    _ = ∑ i ∈ c.support, ‖c i‖ * mass W (F (atomElement V i)) := by
      simp only [map_smul, mass_smul]
    _ ≤ ∑ i ∈ c.support, ‖c i‖ * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hF i) (norm_nonneg _))
    _ = _ := by
      unfold coefficientMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Pass to the original defining infima, including C=0 and empty atom
types. The only premise is the proved bound on each actual source atom. -/
theorem linearMap_mass_le (V : ι → M) (W : κ → N)
    (F : atomSpan V →ₗ[ℂ] atomSpan W) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i, mass W (F (atomElement V i)) ≤ C) (x : atomSpan V) :
    mass W (F x) ≤ C * mass V x := by
  by_cases hz : C = 0
  · obtain ⟨t, c, hc, _⟩ := costs_nonempty V x
    have he : spanSynthesis V c = x := by apply Subtype.ext; exact hc
    simpa only [he, hz, zero_mul] using mapped_representation_le V W F C hF c
  · have hp : 0 < C := lt_of_le_of_ne hC (Ne.symm hz)
    rw [mul_comm C (mass V x)]
    apply (div_le_iff₀ hp).mp
    apply le_csInf (costs_nonempty V x)
    rintro t ⟨c, hc, rfl⟩
    apply (div_le_iff₀ hp).mpr
    have he : spanSynthesis V c = x := by apply Subtype.ext; exact hc
    simpa only [he, mul_comm C (coefficientMass c)] using mapped_representation_le V W F C hF c

end ProjectiveTwistorEinsteinGerms.AtomicMassTransfer
end
