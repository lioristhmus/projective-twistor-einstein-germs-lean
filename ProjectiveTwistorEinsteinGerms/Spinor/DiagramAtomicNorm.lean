module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DiagramAtomicNorm

open FixedTangent Spinor FixedValenceDiagram FixedValenceAtomicMass
open FullTensorHermitianNorm
open scoped BigOperators

def edgeCount {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) : ℕ :=
  ((∑ i : Fin a, p i) + (∑ i : Fin a, q i) - (n + m)) / 2

def diagramBound {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) : ℝ :=
  (2 : ℝ) ^ ((edgeCount p q n m : ℝ) / 2)

theorem diagramBound_pos {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) :
    0 < diagramBound p q n m := Real.rpow_pos_of_pos (by norm_num) _

theorem atomMap_uniform_bound {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    fullNorm n m (atomMap A U) ≤
      diagramBound p q n m * ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  simpa only [total_edges_eq A, diagramBound, edgeCount] using atomMap_norm_le A U

theorem fullNorm_sum_le {ι : Type*} (n m : ℕ) (s : Finset ι)
    (F : ι → MixedInput ℂ n m) :
    fullNorm n m (∑ i ∈ s, F i) ≤ ∑ i ∈ s, fullNorm n m (F i) := by
  change ‖fullTensor n m (∑ i ∈ s, F i)‖ ≤ ∑ i ∈ s, ‖fullTensor n m (F i)‖
  rw [map_sum]
  exact norm_sum_le _ _

theorem fullNorm_synthesis_le {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (c : Atom p q n m →₀ ℂ) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    fullNorm n m (synthesis p q n m c U) ≤
      diagramBound p q n m * FiniteAtomicMass.coefficientMass c *
        ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  classical
  rw [synthesis_apply]
  calc
    _ ≤ ∑ A ∈ c.support, fullNorm n m (c A • atomMap A U) := fullNorm_sum_le n m _ _
    _ = ∑ A ∈ c.support, ‖c A‖ * fullNorm n m (atomMap A U) := by
      simp only [fullNorm_smul]
    _ ≤ ∑ A ∈ c.support, ‖c A‖ *
        (diagramBound p q n m * ∏ i : Fin a, fullNorm (p i) (q i) (U i)) := by
      apply Finset.sum_le_sum
      intro A _
      exact mul_le_mul_of_nonneg_left (atomMap_uniform_bound A U) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      unfold FiniteAtomicMass.coefficientMass
      ring

/-- Passing to the SAME representation infimum controls the original
full ordered-component norm, without changing any global norm instance. -/
theorem fullNorm_atomic_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    fullNorm n m (B.val U) ≤
      diagramBound p q n m * atomicMass B * ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  let C := diagramBound p q n m * ∏ i : Fin a, fullNorm (p i) (q i) (U i)
  have hC : 0 ≤ C := mul_nonneg (le_of_lt (diagramBound_pos p q n m))
    (Finset.prod_nonneg fun i _ => fullNorm_nonneg (p i) (q i) (U i))
  have hr (c : Atom p q n m →₀ ℂ) (hc : synthesis p q n m c = B.val) :
      fullNorm n m (B.val U) ≤ FiniteAtomicMass.coefficientMass c * C := by
    have h := fullNorm_synthesis_le p q n m c U
    rw [hc] at h
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using h
  suffices fullNorm n m (B.val U) ≤ atomicMass B * C by
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using this
  by_cases hzero : C = 0
  · obtain ⟨c, hc⟩ := (mem_diagramSpan_iff p q n m B.val).mp B.property
    simpa only [hzero, mul_zero] using hr c hc
  · have hpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hzero)
    apply (div_le_iff₀ hpos).mp
    change fullNorm n m (B.val U) / C ≤
      sInf (FiniteAtomicMass.costs (atomMap (p := p) (q := q) (n := n) (m := m)) B)
    apply le_csInf (FiniteAtomicMass.costs_nonempty
      (atomMap (p := p) (q := q) (n := n) (m := m)) B)
    rintro t ⟨c, hc, rfl⟩
    exact (div_le_iff₀ hpos).mpr (hr c hc)

theorem atomicMass_eq_zero_iff {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) : atomicMass B = 0 ↔ B = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    apply DFunLike.ext
    intro U
    have hU := fullNorm_atomic_le B U
    rw [h, mul_zero, zero_mul] at hU
    exact (fullNorm_eq_zero_iff n m (B.val U)).mp
      (le_antisymm hU (fullNorm_nonneg n m (B.val U)))
  · rintro rfl
    exact atomicMass_zero

end ProjectiveTwistorEinsteinGerms.DiagramAtomicNorm
end
