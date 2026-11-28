module
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.LinearCombination
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_poly_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_normalized_scalar_graph_primitive

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

theorem S_5_normalized_scalar_graph_primitive_v1.main
    (split : T_p1p1_cech_H1_vanish_family) (poly : T_p1p1_cech_H0_poly_section)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (op : IsOpen P) (R r : ℝ) (hr : 1 < r) (shrink : r < R)
    (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ) (hol : IsP1P1Family1 P R c)
    (glue : ∀ x ∈ P, IsP1P1Cocycle1 1 1 R (fun σ τ => c σ τ x)) :
    ∃ g : P1P1Chart → E → ℂ × ℂ → ℂ, IsP1P1Family0 P r g ∧
      (∀ x ∈ P, ∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ,
        c σ τ x q = p1p1CechDelta0 1 1 (fun i => g i x) σ τ q) ∧
      ∀ x ∈ P, ∀ a b : Bool,
        g (false,false) x ((if a then 1 else 0),(if b then 1 else 0)) = 0 := by
  obtain ⟨f,hf,df⟩ := split E P 1 1 R r c op (by decide) (by decide) hr shrink hol glue
  let C := fun x => scalarFourCoefficients (f (false,false) x)
  let L := fun σ x => p1p1PolyChart 1 1 (C x) σ
  let g := fun σ x q => f σ x q - L σ x q
  have inside (a b : Bool) :
      ((if a then 1 else 0),(if b then 1 else 0)) ∈ p1p1ChartDomain r := by
    have pos : 0 < r := zero_lt_one.trans hr
    cases a <;> cases b <;> simp [p1p1ChartDomain,p1p1Domain,hr,pos]
  have sample (a b : Bool) : DifferentiableOn ℂ
      (fun z : E × (ℂ × ℂ) => f (false,false) z.1 ((if a then 1 else 0),(if b then 1 else 0)))
      (P ×ˢ p1p1ChartDomain r) := by
    let q : ℂ × ℂ := ((if a then 1 else 0),(if b then 1 else 0))
    let insert := fun z : E × (ℂ × ℂ) => (z.1,q)
    have diff : Differentiable ℂ insert := differentiable_fst.prodMk (differentiable_const q)
    have maps : MapsTo insert (P ×ˢ p1p1ChartDomain r) (P ×ˢ p1p1ChartDomain r) := fun _ hz => ⟨hz.1,inside a b⟩
    exact (hf (false,false)).comp diff.differentiableOn maps
  have ca (m n : ℕ) : DifferentiableOn ℂ (fun z : E × (ℂ × ℂ) => C z.1 m n) (P ×ˢ p1p1ChartDomain r) := by
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp only [C,scalarFourCoefficients,hm,hn,ite_true,ite_false]
    · exact sample false false
    · exact (sample false true).sub (sample false false)
    · exact (sample true false).sub (sample false false)
    · exact (((sample true true).sub (sample true false)).sub (sample false true)).add (sample false false)
  have la : IsP1P1Family0 P r L := by
    intro σ
    unfold L p1p1PolyChart
    apply DifferentiableOn.fun_sum
    intro m _
    apply DifferentiableOn.fun_sum
    intro n _
    have first : Differentiable ℂ (fun z : E × (ℂ × ℂ) => z.2.1) :=
      differentiable_fst.comp differentiable_snd
    have second : Differentiable ℂ (fun z : E × (ℂ × ℂ) => z.2.2) :=
      differentiable_snd.comp differentiable_snd
    exact ((ca m n).mul (first.fun_pow _).differentiableOn).mul (second.fun_pow _).differentiableOn
  refine ⟨g,fun σ => (hf σ).sub (la σ),?_,?_⟩
  · intro x hx σ τ q hq
    have v := (poly 1 1 r (C x) hr).2 σ τ q hq
    rw [df x hx σ τ q hq]
    simp only [p1p1CechDelta0,p1p1Read,g,L,mul_sub] at v ⊢
    linear_combination v
  · intro x _ a b
    cases a <;> cases b <;>
      norm_num [g,L,C,p1p1PolyChart,scalarFourCoefficients,Finset.sum_range_succ]
    all_goals ring

theorem S_5_normalized_scalar_graph_primitive_v1 (h₁ : T_p1p1_cech_H1_vanish_family)
    (h₂ : T_p1p1_cech_H0_poly_section) : T_5_normalized_scalar_graph_primitive := by
  unfold T_5_normalized_scalar_graph_primitive
  exact S_5_normalized_scalar_graph_primitive_v1.main h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
