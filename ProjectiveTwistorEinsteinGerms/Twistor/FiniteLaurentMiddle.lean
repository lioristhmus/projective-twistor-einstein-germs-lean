module

public import ProjectiveTwistorEinsteinGerms.Ports.StacksS3a.ProjectiveLine
public import Mathlib.Tactic.Abel

/-!
# The finite Laurent middle in the original source exponents

For d=m-n and zeta=T1/T0 the monomial zeta^h homogenizes to
T0^(d-h) T1^h. The imported Stacks complement gives an actual unique
finite-support middle representative modulo the difference a-b.
Convergent Laurent series, frames, factorials and analytic bounds are separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteLaurentMiddle

open StacksS3a

def homogenize (d h : ℤ) : Fin 2 → ℤ := ![d - h, h]

def homogenizeEquiv (d : ℤ) : ℤ ≃ {e : Fin 2 → ℤ // e 0 + e 1 = d} where
  toFun h := ⟨homogenize d h, by simp [homogenize]⟩
  invFun e := e.val 1
  left_inv h := rfl
  right_inv e := by
    apply Subtype.ext
    funext i
    fin_cases i
    · change d - e.val 1 = e.val 0
      have h := e.property
      omega
    · rfl

theorem north_monomial_iff (d h : ℤ) :
    homogenize d h ∈ laurentMonomials 1 d ({0} : Set (Fin 2)) ↔ 0 ≤ h := by
  rw [mem_laurentMonomials_zero]
  change (d - h + h = d ∧ 0 ≤ h) ↔ 0 ≤ h
  omega

theorem south_monomial_iff (d h : ℤ) :
    homogenize d h ∈ laurentMonomials 1 d ({1} : Set (Fin 2)) ↔ h ≤ d := by
  rw [mem_laurentMonomials_one]
  change (d - h + h = d ∧ 0 ≤ d - h) ↔ h ≤ d
  omega

theorem middle_monomial_iff (d h : ℤ) :
    homogenize d h ∈ lineNegativeMonomials d ↔ d + 1 ≤ h ∧ h ≤ -1 := by
  change (d - h + h = d ∧ d - h < 0 ∧ h < 0) ↔ d + 1 ≤ h ∧ h ≤ -1
  omega

theorem original_middle_exponents (m : ℤ) (n : ℕ) (h : ℤ) :
    homogenize (m - n) h ∈ lineNegativeMonomials (m - n) ↔ m - n + 1 ≤ h ∧ h ≤ -1 :=
  middle_monomial_iff (m - n) h

theorem original_middle_index (m : ℤ) (n j : ℕ) :
    homogenize (m - n) (-(j : ℤ) - 1) ∈ lineNegativeMonomials (m - n) ↔
      (j : ℤ) ≤ (n : ℤ) - m - 2 := by
  rw [middle_monomial_iff]
  omega

theorem positive_record_index (r j : ℕ) :
    homogenize (2 - ((r + 4 : ℕ) : ℤ)) (-(j : ℤ) - 1) ∈
      lineNegativeMonomials (2 - ((r + 4 : ℕ) : ℤ)) ↔ j ≤ r := by
  rw [original_middle_index]
  omega

theorem negative_record_index (r j : ℕ) :
    homogenize (-6 - (r : ℤ)) (-(j : ℤ) - 1) ∈
      lineNegativeMonomials (-6 - (r : ℤ)) ↔ j ≤ r + 4 := by
  rw [original_middle_index]
  omega

theorem exists_unique_middle (R : Type*) [CommRing R] (d : ℤ)
    (f : (Fin 2 → ℤ) →₀ R) (hf : f ∈ twistChart R 1 d (Set.univ : Set (Fin 2))) :
    ∃! b : ↥(lineNegativePart R d), f - b.val ∈ LinearMap.range (lineCechDiff R d) := by
  have hsup : f ∈ LinearMap.range (lineCechDiff R d) ⊔ lineNegativePart R d := by
    rw [lineCechDiff_sup_lineNegativePart]
    exact hf
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hsup
  have hres : f - y ∈ LinearMap.range (lineCechDiff R d) := by
    rw [← hxy]
    simpa only [add_sub_cancel_right] using hx
  refine ⟨⟨y, hy⟩, hres, ?_⟩
  intro b hb
  have hdiff : b.val - y ∈ LinearMap.range (lineCechDiff R d) := by
    have h := (LinearMap.range (lineCechDiff R d)).sub_mem hres hb
    have he : (f - y) - (f - b.val) = b.val - y := by abel
    rw [he] at h
    exact h
  have hneg : b.val - y ∈ lineNegativePart R d := (lineNegativePart R d).sub_mem b.property hy
  have hz : b.val - y ∈ (⊥ : Submodule R ((Fin 2 → ℤ) →₀ R)) :=
    (lineCechDiff_disjoint_lineNegativePart R d).le_bot ⟨hdiff, hneg⟩
  exact Subtype.ext (sub_eq_zero.mp hz)

theorem middle_zero_of_degree_ge_neg_one (R : Type*) [CommRing R] [Nontrivial R]
    (d : ℤ) (hd : -1 ≤ d) (b : ↥(lineNegativePart R d)) : b.val = 0 := by
  have hle : lineNegativePart R d ≤ (⊥ : Submodule R ((Fin 2 → ℤ) →₀ R)) :=
    le_of_eq ((lineNegativePart_eq_bot_iff R d).mpr hd)
  exact hle b.property

end ProjectiveTwistorEinsteinGerms.FiniteLaurentMiddle
