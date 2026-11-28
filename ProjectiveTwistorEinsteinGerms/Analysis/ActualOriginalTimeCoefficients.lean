module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalHorizontalField
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalTimeCoefficients

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedPaperExpansion ActualGroupedAnalyticRecordSpace
open ActualGroupedWeightedCoefficient ActualRecordOriginalField
open ActualOriginalLeadingFamily ActualOriginalHorizontalField
open scoped BigOperators

/-- All ordered rank labels of the manuscript;the final filter keeps the NAT equality. -/
def fullSupport (r : ℕ) : Finset (List ℕ) := by
  classical
  exact ((Finset.range (r+4)).biUnion (fun d =>
    (Finset.Nat.antidiagonalTuple d (r+3-2*d)).image List.ofFn)).filter (CorrectOrders r)

theorem mem_fullSupport (r : ℕ) (v : List ℕ) :
    v ∈ fullSupport r ↔ CorrectOrders r v := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨v.length,Finset.mem_range.mpr (by obtain ⟨hd,hw⟩ := h; omega),?_⟩
    apply Finset.mem_image.mpr
    refine ⟨v.get,Finset.Nat.mem_antidiagonalTuple.mpr ?_,List.ofFn_get v⟩
    obtain ⟨hd,hw⟩ := h
    omega

theorem paperSupport_subset_fullSupport (r : ℕ) : paperSupport r ⊆ fullSupport r := by
  intro v hv
  exact (mem_fullSupport r v).mpr (paperSupport_orders r v hv)

theorem fullSupport_zero : fullSupport 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hd,hw⟩ := (mem_fullSupport 0 v).mp hv
  omega

/-- ORDINARY time coefficients:ordered allocations,with no time factorial. -/
def allocations (d k : ℕ) : Finset (Fin d → ℕ) := Finset.Nat.antidiagonalTuple d k

theorem mem_allocations (d k : ℕ) (ell : Fin d → ℕ) :
    ell ∈ allocations d k ↔ ∑ i, ell i = k := Finset.Nat.mem_antidiagonalTuple

theorem allocation_le {d k : ℕ} (ell : Fin d → ℕ) (h : ell ∈ allocations d k) (i : Fin d) :
    ell i ≤ k := by
  rw [← (mem_allocations d k ell).mp h]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (ell j)) (Finset.mem_univ i)

def normalized (r : ℕ) (V : GroupedInput r) : ℝ := groupedNorm r V/(r.factorial : ℝ)

theorem normalized_nonneg (r : ℕ) (V : GroupedInput r) : 0 ≤ normalized r V :=
  div_nonneg (groupedNorm_nonneg r V) (Nat.cast_nonneg _)

theorem normalized_sum_le {ι : Type*} (r : ℕ) (S : Finset ι) (V : ι → GroupedInput r) :
    normalized r (∑ i ∈ S, V i) ≤ ∑ i ∈ S, normalized r (V i) := by
  unfold normalized groupedNorm
  rw [map_sum,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem normalized_add_le (r : ℕ) (U V : GroupedInput r) :
    normalized r (U+V) ≤ normalized r U+normalized r V := by
  unfold normalized groupedNorm
  rw [map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg _)

theorem normalized_product {d : ℕ} (j : Fin d → ℕ) (V : ∀ i, GroupedInput (j i)) :
    (∏ i, normalized (j i) (V i)) = (∏ i, groupedNorm (j i) (V i))/orderFactorial j := by
  simp only [normalized,Finset.prod_div_distrib,orderFactorial]

/-- The original input factorials cancel exactly,for independent time inputs. -/
theorem normalized_coefficient_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=r+3) (a : EuclideanSpace ℂ Index)
    (V : ∀ i, GroupedInput (j i)) :
    normalized r (groupedCoefficient j r a V) ≤
      groupedA*groupedB^(d-2)*(r : ℝ)*‖a‖*∏ i, normalized (j i) (V i) := by
  cases r with
  | zero => omega
  | succ r =>
    have h := actual_weighted_coefficient_bound j r hd hw 1 (by norm_num) a V
    simp only [one_pow,mul_one] at h
    calc
      _ = weight 1 (r+1)*groupedNorm (r+1) (groupedCoefficient j (r+1) a V) := by
        unfold normalized weight
        rw [one_pow]
        ring
      _ ≤ _ := h
      _ = _ := by rw [normalized_product]; ring

/-- Native insertion has coefficient one;the r+1 comes only from r! normalization. -/
theorem normalized_leading_bound (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    normalized r (leadingAt a r V) ≤ ‖a‖*((r+1 : ℕ) : ℝ)*normalized (r+1) V := by
  have hf : ((r+1).factorial : ℝ) = ((r+1 : ℕ) : ℝ)*(r.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ r
  have hf0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hr0 : ((r+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  calc
    _ ≤ (‖a‖*groupedNorm (r+1) V)/(r.factorial : ℝ) :=
      div_le_div_of_nonneg_right (leadingAt_norm_le a r V) (Nat.cast_nonneg _)
    _ = _ := by unfold normalized; rw [hf]; field_simp [hf0,hr0]

def timeCoefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : EuclideanSpace ℂ Index)
    (T : ℕ → Family) (k : ℕ) : GroupedInput r :=
  ∑ ell ∈ allocations d k, groupedCoefficient j r a (fun i => T (ell i) (j i))

def scalarCoefficient {d : ℕ} (j : Fin d → ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ ell ∈ allocations d k, ∏ i, f (ell i) (j i)

theorem scalarCoefficient_nonneg {d : ℕ} (j : Fin d → ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ)
    (hf : ∀ n r, 0 ≤ f n r) : 0 ≤ scalarCoefficient j f k :=
  Finset.sum_nonneg (fun ell _ => Finset.prod_nonneg (fun i _ => hf (ell i) (j i)))

theorem timeCoefficient_zero {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : EuclideanSpace ℂ Index)
    (T : ℕ → Family) : timeCoefficient j r a T 0 = groupedCoefficient j r a (fun i => T 0 (j i)) := by
  simp [timeCoefficient,allocations,Finset.Nat.antidiagonalTuple_zero_right]

theorem timeCoefficient_congr {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : EuclideanSpace ℂ Index)
    (T U : ℕ → Family) (k : ℕ) (h : ∀ n, n ≤ k → T n = U n) :
    timeCoefficient j r a T k = timeCoefficient j r a U k := by
  classical
  apply Finset.sum_congr rfl
  intro ell hell
  apply congrArg (groupedCoefficient j r a)
  funext i
  rw [h (ell i) (allocation_le ell hell i)]

theorem timeCoefficient_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=r+3) (a : EuclideanSpace ℂ Index) (A : ℝ) (ha : ‖a‖ ≤ A)
    (T : ℕ → Family) (f : ℕ → ℕ → ℝ) (k : ℕ)
    (hT : ∀ n, n ≤ k → ∀ q, normalized q (T n q) ≤ f n q) :
    normalized r (timeCoefficient j r a T k) ≤
      groupedA*groupedB^(d-2)*(r : ℝ)*A*scalarCoefficient j f k := by
  have hc : 0 ≤ groupedA*groupedB^(d-2)*(r : ℝ) := by
    exact mul_nonneg (mul_nonneg groupedA_pos.le (pow_nonneg groupedB_pos.le _)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ ell ∈ allocations d k, normalized r (groupedCoefficient j r a (fun i => T (ell i) (j i))) :=
      normalized_sum_le r _ _
    _ ≤ ∑ ell ∈ allocations d k, groupedA*groupedB^(d-2)*(r : ℝ)*A*∏ i, f (ell i) (j i) := by
      apply Finset.sum_le_sum
      intro ell hell
      refine (normalized_coefficient_bound j r hd hw a _).trans ?_
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left ha hc
      · exact Finset.prod_le_prod₀ (fun i _ => normalized_nonneg _ _)
          (fun i _ => hT (ell i) (allocation_le ell hell i) (j i))
      · exact Finset.prod_nonneg (fun i _ => normalized_nonneg _ _)
      · exact mul_nonneg hc ((norm_nonneg a).trans ha)
    _ = _ := by rw [scalarCoefficient,Finset.mul_sum]

def nonlinearTimeCoefficient (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k r : ℕ) :
    GroupedInput r :=
  ∑ v ∈ paperSupport r, timeCoefficient (fun i : Fin v.length => v.get i) r a T k

def nonlinearScalarCoefficient (A : ℝ) (f : ℕ → ℕ → ℝ) (k r : ℕ) : ℝ :=
  ∑ v ∈ fullSupport r, groupedA*groupedB^(v.length-2)*(r : ℝ)*A*
    scalarCoefficient (fun i : Fin v.length => v.get i) f k

theorem nonlinearTimeCoefficient_zero (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (r : ℕ) :
    nonlinearTimeCoefficient a T 0 r = originalPointValue r (freeFields (T 0)) (scalarField (T 0)) a := by
  classical
  simp only [nonlinearTimeCoefficient,timeCoefficient_zero]
  simpa only [originalGrouped_family] using actual_grouped_expansion r (freeFields (T 0)) (scalarField (T 0)) a

theorem nonlinearTimeCoefficient_bound (a : EuclideanSpace ℂ Index) (A : ℝ) (ha : ‖a‖ ≤ A)
    (T : ℕ → Family) (f : ℕ → ℕ → ℝ) (k r : ℕ) (hf : ∀ n q, 0 ≤ f n q)
    (hT : ∀ n, n ≤ k → ∀ q, normalized q (T n q) ≤ f n q) :
    normalized r (nonlinearTimeCoefficient a T k r) ≤ nonlinearScalarCoefficient A f k r := by
  classical
  calc
    _ ≤ ∑ v ∈ paperSupport r, normalized r (timeCoefficient (fun i : Fin v.length => v.get i) r a T k) :=
      normalized_sum_le r _ _
    _ ≤ ∑ v ∈ paperSupport r, groupedA*groupedB^(v.length-2)*(r : ℝ)*A*
        scalarCoefficient (fun i : Fin v.length => v.get i) f k := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hd,hw⟩ := paperSupport_orders r v hv
      exact timeCoefficient_bound _ r hd hw a A ha T f k hT
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (paperSupport_subset_fullSupport r)
      intro v _ _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg groupedA_pos.le
        (pow_nonneg groupedB_pos.le _)) (Nat.cast_nonneg _)) ((norm_nonneg a).trans ha))
        (scalarCoefficient_nonneg _ f k hf)

def horizontalTimeCoefficient (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k r : ℕ) :
    GroupedInput r := leadingAt a r (T k (r+1))+nonlinearTimeCoefficient a T k r

def scalarRhs (A : ℝ) (f : ℕ → ℕ → ℝ) (k r : ℕ) : ℝ :=
  A*((r+1 : ℕ) : ℝ)*f k (r+1)+nonlinearScalarCoefficient A f k r

theorem horizontalTimeCoefficient_bound (a : EuclideanSpace ℂ Index) (A : ℝ) (ha : ‖a‖ ≤ A)
    (T : ℕ → Family) (f : ℕ → ℕ → ℝ) (k r : ℕ) (hf : ∀ n q, 0 ≤ f n q)
    (hT : ∀ n, n ≤ k → ∀ q, normalized q (T n q) ≤ f n q) :
    normalized r (horizontalTimeCoefficient a T k r) ≤ scalarRhs A f k r := by
  refine (normalized_add_le r _ _).trans (add_le_add ?_
    (nonlinearTimeCoefficient_bound a A ha T f k r hf hT))
  refine (normalized_leading_bound a r _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) (hT k le_rfl (r+1))
    (normalized_nonneg _ _) (mul_nonneg ((norm_nonneg a).trans ha) (Nat.cast_nonneg _))

theorem horizontalTimeCoefficient_zero_original (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (T : ℕ → Family) (hT : T 0 = toFamily R X) (r : ℕ) :
    horizontalTimeCoefficient a T 0 r = originalFullField R X a r := by
  rw [horizontalTimeCoefficient,nonlinearTimeCoefficient_zero,hT]
  rfl

end ProjectiveTwistorEinsteinGerms.ActualOriginalTimeCoefficients
end
