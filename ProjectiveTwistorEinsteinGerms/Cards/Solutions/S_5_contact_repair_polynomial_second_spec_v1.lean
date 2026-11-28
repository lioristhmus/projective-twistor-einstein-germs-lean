module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_second_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_polynomial_symbol_read
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_line_primitive_spec
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_contact_repair_polynomial_second_spec_v1.deriv_apply (k : Index → ℂ) (p : D5Poly) : wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem S_5_contact_repair_polynomial_second_spec_v1.holD {R : ℝ} {U : WChart1}
    (hu : ∀ e : Index →₀ ℕ, IsP1P1Cochain1 R (fun s t z => (U s t z).coeff e)) :
    ∀ e : Index →₀ ℕ, IsP1P1Cochain1 R (fun s t z => (wRayD (wNullFrame s z) (U s t z)).coeff e) := by
  intro e s t
  have spin (b : Bool) (i : Fin 2) (g : ℂ × ℂ → ℂ) (hg : Differentiable ℂ g) :
      Differentiable ℂ (fun z => wSpin b (g z) i) := by
    unfold wSpin
    split <;> first | exact differentiable_const _ | exact hg
  have hk (i : Index) : Differentiable ℂ (fun z : ℂ × ℂ => wNullFrame s z i) :=
    (spin s.1 i.1 Prod.fst differentiable_fst).mul (spin s.2 i.2 Prod.snd differentiable_snd)
  simp only [deriv_apply, coeff_sum, coeff_smul, coeff_pderiv, smul_eq_mul]
  apply DifferentiableOn.fun_sum
  intro i _
  exact (hk i).differentiableOn.fun_mul ((hu (e + Finsupp.single i 1) s t).fun_mul (differentiableOn_const _))

theorem S_5_contact_repair_polynomial_second_spec_v1.homogD (hpd : T_5_poly_pderiv_hom) (k : Index → ℂ) {n : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom (n+1)) : wRayD k p ∈ d5Hom n := by
  rw [deriv_apply]
  apply (d5Hom n).sum_mem
  intro i _
  apply (d5Hom n).smul_mem
  change d5PD i p ∈ d5Hom n
  simpa using (hpd (n+1) i p hp).1

theorem S_5_contact_repair_polynomial_second_spec_v1.domMono {r R : ℝ} {c1 c2 : Prop} (hr : 0 < r)
    (hrR : r ≤ R) : p1p1Domain r c1 c2 ⊆ p1p1Domain R c1 c2 := by
  intro p hp
  have hp' : (‖p.1‖ < r ∧ (c1 → r⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < r ∧ (c2 → r⁻¹ < ‖p.2‖)) := hp
  have hinv : R⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrR
  show (‖p.1‖ < R ∧ (c1 → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (c2 → R⁻¹ < ‖p.2‖))
  exact ⟨⟨lt_of_lt_of_le hp'.1.1 hrR, fun h => lt_of_le_of_lt hinv (hp'.1.2 h)⟩,
    ⟨lt_of_lt_of_le hp'.2.1 hrR, fun h => lt_of_le_of_lt hinv (hp'.2.2 h)⟩⟩

theorem S_5_contact_repair_polynomial_second_spec_v1.main
    (lower : T_5_poly_pderiv_hom)
    (ov : T_5_weighted_overlap)
    (contactPolynomialSymbol_read : T_5_contact_polynomial_symbol_read)
    (contactRepairLinePrimitive_spec : T_5_contact_repair_line_primitive_spec)    (n : ℕ) (R r : ℝ) (hr : 1 < r) (hR : r < R) (a : WChart1)
    (ha : ∀ e, IsP1P1Cochain1 R (fun i j z => (a i j z).coeff e))
    (degree : ∀ i j z, z ∈ p1p1Overlap R i j → a i j z ∈ d5Hom (n+1))
    (kernel : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z)
      (p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z) = 0) :
    WScalar0 r n (contactRepairPolynomialSecond n R r a) ∧
    ∀ i j z, z ∈ p1p1Overlap r i j →
      contactPolynomialSymbol n i z (a i j z) =
        p1p1Mult 2 2 i j z • contactRepairPolynomialSecond n R r a j (p1p1Coord i j z) -
          contactRepairPolynomialSecond n R r a i z := by
  unfold T_5_contact_polynomial_symbol_read at contactPolynomialSymbol_read
  unfold T_5_contact_repair_line_primitive_spec at contactRepairLinePrimitive_spec
  classical
  let Q (i j : P1P1Chart) (z : ℂ × ℂ) := contactPolynomialSymbol n i z (a i j z)
  let v (e : Index →₀ ℕ) := fun i j (_ : ℂ) z => (Q i j z).coeff e
  let g (e : Index →₀ ℕ) := contactRepairLinePrimitive 2 2 R r (v e)
  have hq e : IsP1P1Cochain1 R (fun i j z => (Q i j z).coeff e) := by
    intro i j
    simp only [Q,contactPolynomialSymbol,coeff_smul,smul_eq_mul]
    exact (differentiableOn_const _).fun_mul (holD ha e i j)
  have family e : IsP1P1Family1 (Set.univ : Set ℂ) R (v e) := by
    intro i j
    exact (hq e i j).comp differentiableOn_snd (fun _ h => h.2)
  have coc e : IsP1P1Cocycle1 2 2 R (fun i j z => (Q i j z).coeff e) := by
    intro i j k z hz
    have hpair : z ∈ p1p1Overlap R i j :=
      ⟨⟨hz.1.1,fun h => hz.1.2 (.inl h)⟩,hz.2.1,fun h => hz.2.2 (.inl h)⟩
    obtain ⟨_,_,hx,hy,_⟩ := ov R i j z (hr.trans hR) hpair
    have h : contactPolynomialSymbol n i z
        (p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z) = 0 := by
      simp only [contactPolynomialSymbol,kernel i j k z hz,smul_zero]
    have add (v w : D5Poly) : contactPolynomialSymbol n i z (v+w) =
        contactPolynomialSymbol n i z v + contactPolynomialSymbol n i z w := by
      simp only [contactPolynomialSymbol,map_add,smul_add]
    have sub (v w : D5Poly) : contactPolynomialSymbol n i z (v-w) =
        contactPolynomialSymbol n i z v - contactPolynomialSymbol n i z w := by
      simp only [contactPolynomialSymbol,map_sub,smul_sub]
    rw [add,sub,contactPolynomialSymbol_read n i j z hx hy] at h
    simpa [Q,p1p1CechDelta1,p1p1Read,coeff_smul] using congrArg (fun f : D5Poly => f.coeff e) h
  have solved e := contactRepairLinePrimitive_spec ℂ Set.univ 2 2 R r (v e)
    isOpen_univ (by decide) (by decide) hr hR (family e) (fun _ _ => coc e)
  let E := (Finsupp.finite_of_degree_eq (σ := Index) n).toFinset
  have memE (e : Index →₀ ℕ) : e ∈ E ↔ e.degree = n := Set.Finite.mem_toFinset _
  let b := contactRepairPolynomialSecond n R r a
  have cb (e : Index →₀ ℕ) (i z) : (b i z).coeff e = if e ∈ E then g e i 0 z else 0 := by
    simp [b,contactRepairPolynomialSecond,E,g,v,Q,coeff_monomial]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e i
    change DifferentiableOn ℂ (fun z => (b i z).coeff e) (p1p1ChartDomain r)
    by_cases he : e ∈ E
    · have point : (fun z => (b i z).coeff e) = fun z => g e i 0 z :=
        funext fun z => (cb e i z).trans (ite_eq_left he)
      rw [point]
      have incl : DifferentiableOn ℂ (fun z : ℂ × ℂ => ((0:ℂ),z)) (p1p1ChartDomain r) := by fun_prop
      exact ((solved e).1 i).comp (f := fun z : ℂ × ℂ => ((0:ℂ),z)) incl
        (fun _ hz => ⟨Set.mem_univ _,hz⟩)
    · have point : (fun z => (b i z).coeff e) = fun _ => 0 :=
        funext fun z => (cb e i z).trans (ite_eq_right he)
      rw [point]
      exact differentiableOn_const _
  · intro i z _
    exact (d5Hom n).sum_mem (fun e he => isHomogeneous_monomial _ ((memE e).mp he))
  · intro i j z hz
    have wider : z ∈ p1p1Overlap R i j :=
      domMono (zero_lt_one.trans hr) hR.le hz
    apply MvPolynomial.ext
    intro e
    change (Q i j z).coeff e = (p1p1Mult 2 2 i j z • b j (p1p1Coord i j z) - b i z).coeff e
    by_cases he : e ∈ E
    · simpa [v,g,p1p1CechDelta0,p1p1Read,cb,he,coeff_smul] using
        (solved e).2 0 (Set.mem_univ _) i j z hz
    · have deg : Q i j z ∈ d5Hom n := (d5Hom n).smul_mem _
          (homogD lower _ (degree i j z wider))
      have zero := (show (Q i j z).IsHomogeneous n from deg).coeff_eq_zero (fun h => he ((memE e).mpr h))
      simp [cb,he,zero]

theorem S_5_contact_repair_polynomial_second_spec_v1 (h1 : T_5_poly_pderiv_hom) (h2 : T_5_weighted_overlap) (h3 : T_5_contact_polynomial_symbol_read) (h4 : T_5_contact_repair_line_primitive_spec) : T_5_contact_repair_polynomial_second_spec :=
  @S_5_contact_repair_polynomial_second_spec_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
