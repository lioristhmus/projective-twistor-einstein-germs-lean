module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_tensor_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent MvPolynomial

private def entry (c : ℕ → ℕ → ℂ) (i j : Index) : ℂ :=
  let a := i.1.val + j.1.val
  let b := i.2.val + j.2.val
  c a b / ((if a=1 then 2 else 1) * (if b=1 then 2 else 1))

private theorem pack_eval (c : ℕ → ℕ → ℂ) (s : P1P1Chart) (z : ℂ × ℂ) :
    p1p1PolyChart 2 2 c s z =
      ∑ i : Index, ∑ j : Index, (wNullFrame s z i * wNullFrame s z j) * entry c i j := by
  rcases s with ⟨s,t⟩
  cases s <;> cases t <;>
    norm_num [p1p1PolyChart, Finset.sum_range_succ, wNullFrame, wSpin, entry,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem pack_trace (c : ℕ → ℕ → ℂ) :
    (∑ i : Index, ∑ j : Index, metricInverse i j * entry c i j) = 0 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower, entry]

theorem S_5_weighted_tensor_section_v1 (hH : T_p1p1_cech_H0) : T_5_weighted_tensor_section := by
  classical
  intro R n F hR hF hc
  have he (e : Index →₀ ℕ) := hH 2 2 R _ hR (hc e).1 (hc e).2
  choose c hC using he
  let E := (Finsupp.finite_of_degree_eq (σ := Index) n).toFinset
  have memE (e : Index →₀ ℕ) : e ∈ E ↔ e.degree = n := Set.Finite.mem_toFinset _
  let A : D5Tensor := fun i j => ∑ e ∈ E, monomial e (entry (c e) i j)
  have coef (i j : Index) (e : Index →₀ ℕ) :
      (A i j).coeff e = if e ∈ E then entry (c e) i j else 0 := by simp [A, coeff_monomial]
  refine ⟨A, ?_, ?_⟩
  · have memTF (X : D5Tensor) : X ∈ d5SymTF n ↔ (∀ a b, X a b ∈ d5Hom n) ∧
        (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
      simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
        LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
      exact Iff.rfl
    apply (memTF A).mpr
    refine ⟨fun i j => (d5Hom n).sum_mem (fun e he => isHomogeneous_monomial _ ((memE e).mp he)),?_,?_⟩
    · intro i j
      simp [A, entry, Nat.add_comm]
    · apply MvPolynomial.ext
      intro e
      change (∑ i : Index, ∑ j : Index, metricInverse i j • A i j).coeff e = _
      by_cases h : e ∈ E <;> simp [coef, h, pack_trace]
  · intro s z h
    apply MvPolynomial.ext
    intro e
    by_cases he : e ∈ E
    · rw [hC e s z h, pack_eval]
      simp [wTensorValue, coef, he]
    · have hz := (show (F s z).IsHomogeneous n from hF s z h).coeff_eq_zero
        (fun eq => he ((memE e).mpr eq))
      simp [wTensorValue, coef, he, hz]

end ProjectiveTwistorEinsteinGerms.Cards
