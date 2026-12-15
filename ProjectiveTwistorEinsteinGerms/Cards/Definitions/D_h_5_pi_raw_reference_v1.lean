module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

abbrev H5PiTrace := ℕ → ℂ → ℂ

/-- Traces with analytic germs at zero and eventually vanishing diagonal
derivative. This is the domain on which the diagonal sum is finite. -/
def h5PiValidTrace : Submodule ℂ H5PiTrace where
  carrier := {f | (∀ j, AnalyticAt ℂ (f j) 0) ∧
    ∃ k : ℕ, ∀ j ≥ k, iteratedDeriv j (f j) 0 = 0}
  zero_mem' := by
    refine ⟨fun _ => analyticAt_const,0,fun j _ => ?_⟩
    change iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) 0 = 0
    cases j <;> simp
  add_mem' := by
    rintro f g ⟨af,k,hf⟩ ⟨ag,l,hg⟩
    refine ⟨fun j => (af j).add (ag j),max k l,fun j hj => ?_⟩
    change iteratedDeriv j (fun z => f j z + g j z) 0 = 0
    rw [iteratedDeriv_fun_add (af j).contDiffAt (ag j).contDiffAt,
      hf j (le_trans (le_max_left _ _) hj),hg j (le_trans (le_max_right _ _) hj),add_zero]
  smul_mem' := by
    rintro c f ⟨af,k,hf⟩
    refine ⟨fun j => (af j).const_smul (c := c),k,fun j hj => ?_⟩
    change iteratedDeriv j (fun z => c * f j z) 0 = 0
    rw [iteratedDeriv_const_mul_field, hf j hj, mul_zero]

def h5PiFiniteEval : h5PiValidTrace →ₗ[ℂ] ℂ where
  toFun f := ∑ᶠ j, iteratedDeriv j (f.val j) 0
  map_add' f g := by
    obtain ⟨af,k,hf⟩ := f.property
    obtain ⟨ag,l,hg⟩ := g.property
    let n := max k l
    have hfa : Function.support (fun j => iteratedDeriv j (f.val j) 0) ⊆ Finset.range n := by
      intro j hj
      exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hj (hf j (le_trans (le_max_left _ _) h))))
    have hga : Function.support (fun j => iteratedDeriv j (g.val j) 0) ⊆ Finset.range n := by
      intro j hj
      exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hj (hg j (le_trans (le_max_right _ _) h))))
    have hterm (j : ℕ) : iteratedDeriv j ((f+g).val j) 0 =
        iteratedDeriv j (f.val j) 0 + iteratedDeriv j (g.val j) 0 := by
      exact iteratedDeriv_fun_add (af j).contDiffAt (ag j).contDiffAt
    have hsum : Function.support (fun j => iteratedDeriv j ((f+g).val j) 0) ⊆ Finset.range n := by
      intro j hj
      by_contra h
      have hk : n ≤ j := Nat.not_lt.mp (fun a => h (Finset.mem_range.mpr a))
      exact hj (by
        change iteratedDeriv j ((f+g).val j) 0 = 0
        rw [hterm,hf j (le_trans (le_max_left _ _) hk),
          hg j (le_trans (le_max_right _ _) hk),add_zero])
    rw [finsum_eq_sum_of_support_subset _ hsum,finsum_eq_sum_of_support_subset _ hfa,
      finsum_eq_sum_of_support_subset _ hga,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm j
  map_smul' c f := by
    obtain ⟨_,k,hf⟩ := f.property
    have ha : Function.support (fun j => iteratedDeriv j (f.val j) 0) ⊆ Finset.range k :=
      fun j hj => Finset.mem_range.mpr (lt_of_not_ge fun h => hj (hf j h))
    have hterm (j : ℕ) : iteratedDeriv j ((c • f).val j) 0 = c * iteratedDeriv j (f.val j) 0 := by
      exact iteratedDeriv_const_mul_field c (f.val j)
    have hs : Function.support (fun j => iteratedDeriv j ((c • f).val j) 0) ⊆ Finset.range k :=
      fun j hj => Finset.mem_range.mpr (lt_of_not_ge fun h => hj (by
        change iteratedDeriv j ((c • f).val j) 0 = 0
        rw [hterm,hf j h,mul_zero]))
    rw [finsum_eq_sum_of_support_subset _ hs,finsum_eq_sum_of_support_subset _ ha,
      RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j

def h5PiTraceEval : H5PiTrace →ₗ[ℂ] ℂ := Classical.choose h5PiFiniteEval.exists_extend

def h5PiTraceDirection : F1PhasePt := (0,Pi.single 2 1)

/-- The one-variable traces, with coefficients determined by the actual output
degree. Each trace uses the fixed O(−2) normal symbol for π inversion. -/
def h5PiRawTrace (P : F1ZSym) (d : ℤ) (q : F1PhasePt) (j : ℕ) (t : ℂ) : ℂ :=
  (-q.1 2) ^ j * h5PiBinom ((d : ℂ) + (j : ℂ) + 1) j *
    f1ZPiece P (d+(j : ℤ)) (h5PiRefPhase q + t • h5PiTraceDirection)

/-- The same linear extension is used at every phase point, for every window
and output degree. Its choice is immaterial on traces with finite derivative
support, including comparisons of arbitrary representatives on an open set. -/
def h5PiRefRaw (P : F1ZSym) : F1ZSym :=
  fun d y p => h5PiTraceEval (h5PiRawTrace P d (y,p))

/-- The fixed transverse line of the π left symbol, for identifying its jets. -/
def h5PiRefLine (q : F1PhasePt) (t : ℂ) : F1PhasePt :=
  h5PiRefPhase q + t • h5PiTraceDirection

end ProjectiveTwistorEinsteinGerms.Cards
end
