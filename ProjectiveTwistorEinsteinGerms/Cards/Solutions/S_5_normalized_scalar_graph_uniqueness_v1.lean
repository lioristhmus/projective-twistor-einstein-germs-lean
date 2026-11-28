module
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.LinearCombination
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_normalized_scalar_graph_uniqueness

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

theorem S_5_normalized_scalar_graph_uniqueness_v1.main (sections : T_p1p1_cech_H0)
    (r : ℝ) (hr : 1 < r) (f g : P1P1Chart → ℂ × ℂ → ℂ)
    (hf : IsP1P1Cochain0 r f) (hg : IsP1P1Cochain0 r g)
    (same : ∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ, p1p1CechDelta0 1 1 f σ τ q = p1p1CechDelta0 1 1 g σ τ q)
    (four : ∀ a b : Bool, let q : ℂ × ℂ := ((if a then 1 else 0),(if b then 1 else 0))
      f (false,false) q = g (false,false) q) :
    ∀ σ q, q ∈ p1p1ChartDomain r → f σ q = g σ q := by
  let L := fun σ q => f σ q - g σ q
  have hol : IsP1P1Cochain0 r L := fun σ => (hf σ).sub (hg σ)
  have glue : IsP1P1Cocycle0 1 1 r L := by
    intro σ τ q hq
    have h := same σ τ q hq
    simp only [p1p1CechDelta0,p1p1Read,L,mul_sub] at h ⊢
    linear_combination h
  obtain ⟨C,rep⟩ := sections 1 1 r L hr hol glue
  have atFour (a b : Bool) :
      p1p1PolyChart 1 1 C (false,false) ((if a then 1 else 0),(if b then 1 else 0)) = 0 := by
    have pos : 0 < r := zero_lt_one.trans hr
    have inside : ((if a then 1 else 0),(if b then 1 else 0)) ∈ p1p1ChartDomain r := by
      cases a <;> cases b <;> simp [p1p1ChartDomain,p1p1Domain,hr,pos]
    rw [← rep _ _ inside]
    exact sub_eq_zero.mpr (four a b)
  have h00 := atFour false false
  have h10 := atFour true false
  have h01 := atFour false true
  have h11 := atFour true true
  norm_num [p1p1PolyChart,Finset.sum_range_succ] at h00 h10 h01 h11
  have c10 : C 1 0 = 0 := by linear_combination h10 - h00
  have c01 : C 0 1 = 0 := by linear_combination h01 - h00
  have c11 : C 1 1 = 0 := by linear_combination h11 - h10 - h01 + h00
  intro σ q hq
  apply sub_eq_zero.mp
  change L σ q = 0
  rw [rep σ q hq]
  norm_num [p1p1PolyChart,Finset.sum_range_succ,h00,c10,c01,c11]

theorem S_5_normalized_scalar_graph_uniqueness_v1 (h₁ : T_p1p1_cech_H0) :
    T_5_normalized_scalar_graph_uniqueness := by
  unfold T_5_normalized_scalar_graph_uniqueness
  exact S_5_normalized_scalar_graph_uniqueness_v1.main h₁

end ProjectiveTwistorEinsteinGerms.Cards
