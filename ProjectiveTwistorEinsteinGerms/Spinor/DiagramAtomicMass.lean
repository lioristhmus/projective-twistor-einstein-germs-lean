module

public import ProjectiveTwistorEinsteinGerms.Spinor.FixedValenceDiagram
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteAtomicMass

open scoped BigOperators

universe u v

variable {ι : Type u} {M : Type v} [AddCommMonoid M] [Module ℂ M]

/-- Absolute coefficient sum, with equal atom labels merged by Finsupp. -/
def coefficientMass (c : ι →₀ ℂ) : ℝ := ∑ i ∈ c.support, ‖c i‖

theorem coefficientMass_nonneg (c : ι →₀ ℂ) : 0 ≤ coefficientMass c :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coefficientMass_zero : coefficientMass (0 : ι →₀ ℂ) = 0 := by
  simp only [coefficientMass, Finsupp.support_zero, Finset.sum_empty]

theorem coefficientMass_on_superset (c : ι →₀ ℂ) (s : Finset ι) (hs : c.support ⊆ s) :
    coefficientMass c = ∑ i ∈ s, ‖c i‖ := by
  classical
  unfold coefficientMass
  apply Finset.sum_subset hs
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, norm_zero]

theorem coefficientMass_add_le (c d : ι →₀ ℂ) :
    coefficientMass (c + d) ≤ coefficientMass c + coefficientMass d := by
  classical
  have hc := coefficientMass_on_superset c (c.support ∪ d.support) Finset.subset_union_left
  have hd := coefficientMass_on_superset d (c.support ∪ d.support) Finset.subset_union_right
  calc
    _ = ∑ i ∈ c.support ∪ d.support, ‖(c + d) i‖ :=
      coefficientMass_on_superset _ _ Finsupp.support_add
    _ ≤ ∑ i ∈ c.support ∪ d.support, (‖c i‖ + ‖d i‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_add_le (c i) (d i)
    _ = _ := by rw [Finset.sum_add_distrib, ← hc, ← hd]

theorem coefficientMass_smul (z : ℂ) (c : ι →₀ ℂ) :
    coefficientMass (z • c) = ‖z‖ * coefficientMass c := by
  classical
  by_cases hz : z = 0
  · subst z
    simp only [zero_smul, coefficientMass_zero, norm_zero, zero_mul]
  · simp only [coefficientMass, Finsupp.support_smul_eq hz, Finsupp.smul_apply,
      norm_smul, Finset.mul_sum]

def atomSpan (V : ι → M) : Submodule ℂ M := Submodule.span ℂ (Set.range V)

def synthesis (V : ι → M) : (ι →₀ ℂ) →ₗ[ℂ] M := Finsupp.linearCombination ℂ V

/-- Costs of finite representations of the SAME vector by the specified atoms. -/
def costs (V : ι → M) (x : atomSpan V) : Set ℝ :=
  {t | ∃ c : ι →₀ ℂ, synthesis V c = x.val ∧ coefficientMass c = t}

def mass (V : ι → M) (x : atomSpan V) : ℝ := sInf (costs V x)

theorem costs_nonempty (V : ι → M) (x : atomSpan V) : (costs V x).Nonempty := by
  have hx : x.val ∈ LinearMap.range (synthesis V) := by
    rw [synthesis, Finsupp.range_linearCombination]
    exact x.property
  rcases hx with ⟨c, hc⟩
  exact ⟨coefficientMass c, c, hc, rfl⟩

theorem costs_bddBelow (V : ι → M) (x : atomSpan V) : BddBelow (costs V x) := by
  refine ⟨0, ?_⟩
  rintro t ⟨c, _, rfl⟩
  exact coefficientMass_nonneg c

theorem mass_nonneg (V : ι → M) (x : atomSpan V) : 0 ≤ mass V x := by
  apply le_csInf (costs_nonempty V x)
  rintro t ⟨c, _, rfl⟩
  exact coefficientMass_nonneg c

theorem mass_le_representation (V : ι → M) (x : atomSpan V) (c : ι →₀ ℂ)
    (hc : synthesis V c = x.val) : mass V x ≤ coefficientMass c :=
  csInf_le (costs_bddBelow V x) ⟨c, hc, rfl⟩

theorem mass_zero (V : ι → M) : mass V 0 = 0 := by
  apply le_antisymm
  · have h := mass_le_representation V 0 0 (map_zero (synthesis V))
    simpa only [coefficientMass_zero] using h
  · exact mass_nonneg V 0

/-- Concatenating finite representations gives the triangle inequality;
the infimum is never taken over an empty representation set. -/
theorem mass_add_le (V : ι → M) (x y : atomSpan V) :
    mass V (x + y) ≤ mass V x + mass V y := by
  have h : mass V (x + y) - mass V x ≤ mass V y := by
    apply le_csInf (costs_nonempty V y)
    rintro t ⟨d, hd, rfl⟩
    have hx : mass V (x + y) - coefficientMass d ≤ mass V x := by
      apply le_csInf (costs_nonempty V x)
      rintro s ⟨c, hc, rfl⟩
      have hr : synthesis V (c + d) = (x + y).val := by
        rw [map_add, hc, hd]
        rfl
      have hb := (mass_le_representation V (x + y) (c + d) hr).trans
        (coefficientMass_add_le c d)
      linarith
    linarith
  linarith

theorem mass_smul_le (V : ι → M) (z : ℂ) (x : atomSpan V) :
    mass V (z • x) ≤ ‖z‖ * mass V x := by
  by_cases hz : z = 0
  · subst z
    simp only [zero_smul, mass_zero, norm_zero, zero_mul, le_refl]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [mul_comm ‖z‖ (mass V x)]
    apply (div_le_iff₀ hn).mp
    apply le_csInf (costs_nonempty V x)
    rintro t ⟨c, hc, rfl⟩
    apply (div_le_iff₀ hn).mpr
    have hr : synthesis V (z • c) = (z • x).val := by
      rw [map_smul, hc]
      rfl
    have hb := mass_le_representation V (z • x) (z • c) hr
    rw [coefficientMass_smul] at hb
    simpa only [mul_comm] using hb

theorem mass_smul (V : ι → M) (z : ℂ) (x : atomSpan V) :
    mass V (z • x) = ‖z‖ * mass V x := by
  by_cases hz : z = 0
  · subst z
    simp only [zero_smul, mass_zero, norm_zero, zero_mul]
  · apply le_antisymm (mass_smul_le V z x)
    have hi : mass V x ≤ ‖z⁻¹‖ * mass V (z • x) := by
      simpa only [inv_smul_smul₀ hz] using mass_smul_le V z⁻¹ (z • x)
    have hn : ‖z‖ * ‖z⁻¹‖ = 1 := by
      rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]
    calc
      _ ≤ ‖z‖ * (‖z⁻¹‖ * mass V (z • x)) := mul_le_mul_of_nonneg_left hi (norm_nonneg z)
      _ = _ := by rw [← mul_assoc, hn, one_mul]

end ProjectiveTwistorEinsteinGerms.FiniteAtomicMass

namespace ProjectiveTwistorEinsteinGerms.FixedValenceAtomicMass

open FixedTangent Spinor FixedValenceDiagram

/-- Exactly the source infimum over finite representations by the actual
fixed-valence diagrams. This does not assume original-Q span membership. -/
def atomicMass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) : ℝ :=
  FiniteAtomicMass.mass (atomMap (p := p) (q := q) (n := n) (m := m)) B

theorem atomicMass_nonneg {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) : 0 ≤ atomicMass B :=
  FiniteAtomicMass.mass_nonneg (atomMap (p := p) (q := q) (n := n) (m := m)) B

theorem atomicMass_le_representation {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) (c : Atom p q n m →₀ ℂ)
    (hc : synthesis p q n m c = B.val) :
    atomicMass B ≤ FiniteAtomicMass.coefficientMass c :=
  FiniteAtomicMass.mass_le_representation (atomMap (p := p) (q := q) (n := n) (m := m)) B c hc

theorem atomicMass_zero {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} :
    atomicMass (0 : diagramSpan p q n m) = 0 :=
  FiniteAtomicMass.mass_zero (atomMap (p := p) (q := q) (n := n) (m := m))

theorem atomicMass_add_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B C : diagramSpan p q n m) : atomicMass (B + C) ≤ atomicMass B + atomicMass C :=
  FiniteAtomicMass.mass_add_le (atomMap (p := p) (q := q) (n := n) (m := m)) B C

theorem atomicMass_smul {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (z : ℂ) (B : diagramSpan p q n m) : atomicMass (z • B) = ‖z‖ * atomicMass B :=
  FiniteAtomicMass.mass_smul (atomMap (p := p) (q := q) (n := n) (m := m)) z B

end ProjectiveTwistorEinsteinGerms.FixedValenceAtomicMass
end
