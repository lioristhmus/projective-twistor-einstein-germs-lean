module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedLeadingWeightAccounting
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQPositionTensorReassembly
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedLeadingSupportAggregation

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalAllTypePositions OriginalLeadingFamilySpencer
open OriginalLeadingPositionInput OrderedTypeSpliceAccounting OrderedLeadingWeightAccounting
open NormalizedQDegreeWeight NormalizedQQuantitativePositionTransfers
open OrderedSpencerLinear
open ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open scoped BigOperators

/-- An ORIGINAL ordered type list with one of its ORIGINAL positions.
Different arities live in the same finite source index without padding. -/
abbrev SourceIndex := (u : List RecordType) × Fin u.length

def Active {d : ℕ} (z : Fin d → RecordVariable) (x : SourceIndex) : Prop :=
  ∃ (a : ℕ) (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1)),
    List.ofFn (fun i => recordType (outer i)) = x.1 ∧ v.val = x.2.val ∧
    outer v ≠ .inl () ∧ Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z

def finalOrderAt {d : ℕ} (z : Fin d → RecordVariable) (n : ℕ) : ℕ :=
  if hn : n < d then recordOrder (z ⟨n, hn⟩) else 0

theorem finalOrderAt_val {d : ℕ} (z : Fin d → RecordVariable) (i : Fin d) :
    finalOrderAt z i.val = recordOrder (z i) := by
  simp only [finalOrderAt, dite_eq_left i.isLt]

/-- Inverse LIST reconstruction also works across different proposed
arities. The natural position is compared before any dependent Fin cast. -/
theorem matched_leading_lists_unique {a a' d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (outer' : Fin (a' + 1) → RecordVariable)
    (v : Fin (a + 1)) (v' : Fin (a' + 1)) (z : Fin d → RecordVariable)
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z)
    (hm' : Matched outer' (fun _ : Fin 1 => raiseRecord (outer' v')) v' z)
    (hv : v.val = v'.val) :
    List.ofFn (fun i => recordType (outer i)) = List.ofFn (fun i => recordType (outer' i)) := by
  have hin : List.ofFn (fun _ : Fin 1 => recordType (raiseRecord (outer v))) =
      List.ofFn (fun _ : Fin 1 => recordType (raiseRecord (outer' v'))) :=
    (matched_inner_interval outer (fun _ : Fin 1 => raiseRecord (outer v)) v z hm).symm.trans
      (by simpa only [hv] using
        matched_inner_interval outer' (fun _ : Fin 1 => raiseRecord (outer' v')) v' z hm')
  have hs := raise_type_injective (outer v) (outer' v') (by simpa using hin)
  calc
    _ = (List.ofFn (fun i => recordType (z i))).take v.val ++ [recordType (outer v)] ++
        (List.ofFn (fun i => recordType (z i))).drop (v.val + 1) :=
      matched_outer_reconstruction outer (fun _ : Fin 1 => raiseRecord (outer v)) v z hm
    _ = (List.ofFn (fun i => recordType (z i))).take v'.val ++ [recordType (outer' v')] ++
        (List.ofFn (fun i => recordType (z i))).drop (v'.val + 1) := by rw [hv, hs]
    _ = _ :=
      (matched_outer_reconstruction outer' (fun _ : Fin 1 => raiseRecord (outer' v')) v' z hm').symm

theorem active_position_lt {d : ℕ} (z : Fin d → RecordVariable) (x : SourceIndex)
    (h : Active z x) : x.2.val < d := by
  obtain ⟨a, outer, v, _hu, hv, _hz, hm⟩ := h
  have hd := matched_degree outer (fun _ : Fin 1 => raiseRecord (outer v)) v z hm
  have hi := v.isLt
  omega

theorem active_source_length {d : ℕ} (z : Fin d → RecordVariable) (x : SourceIndex)
    (h : Active z x) : x.1.length = d := by
  obtain ⟨a, outer, v, hu, _hv, _hz, hm⟩ := h
  have hd := matched_degree outer (fun _ : Fin 1 => raiseRecord (outer v)) v z hm
  have hl : a + 1 = x.1.length := by simpa only [List.length_ofFn] using congrArg List.length hu
  omega

theorem active_unique {d : ℕ} (z : Fin d → RecordVariable) (x y : SourceIndex)
    (hx : Active z x) (hy : Active z y) (hpos : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨u, i⟩
  rcases y with ⟨w, j⟩
  obtain ⟨a, outer, v, hu, hv, _hz, hm⟩ := hx
  obtain ⟨a', outer', v', hw, hv', _hz', hm'⟩ := hy
  have hp : v.val = v'.val := hv.trans (hpos.trans hv'.symm)
  have he : u = w := hu.symm.trans ((matched_leading_lists_unique outer outer' v v' z hm hm' hp).trans hw)
  cases he
  have hij : i = j := Fin.ext hpos
  cases hij
  rfl

def activeSource {d : ℕ} (z : Fin d → RecordVariable) (S : Finset SourceIndex) :
    Finset SourceIndex := by
  classical
  exact S.filter (Active z)

theorem sum_finalOrderAt {d : ℕ} (z : Fin d → RecordVariable) :
    (∑ n ∈ Finset.range d, (finalOrderAt z n : ℝ)) = ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  refine Finset.sum_bij (fun n hn => (⟨n, Finset.mem_range.mp hn⟩ : Fin d))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i _ => ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩) ?_
  intro n hn
  simp only [finalOrderAt, dite_eq_left (Finset.mem_range.mp hn)]

/-- Actual finite support at ALL arities injects into the final word's
original positions. Its weighted cost is at most sum_i j_i. -/
theorem active_sum_orders {d : ℕ} (z : Fin d → RecordVariable) (S : Finset SourceIndex) :
    (∑ x ∈ activeSource z S, (finalOrderAt z x.2.val : ℝ)) ≤
      ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  have hinj : Set.InjOn (fun x : SourceIndex => x.2.val) (activeSource z S : Set SourceIndex) := by
    intro x hx y hy hp
    exact active_unique z x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hp
  have hsub : (activeSource z S).image (fun x => x.2.val) ⊆ Finset.range d := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (active_position_lt z x (Finset.mem_filter.mp hx).2)
  calc
    _ = ∑ n ∈ (activeSource z S).image (fun x => x.2.val), (finalOrderAt z n : ℝ) :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.range d, (finalOrderAt z n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := sum_finalOrderAt z

/-- Literal actual leading M/Jstar/tau image at one source index.
Both native source degrees are successors,as in every rank>=2 step. -/
def sourceImage {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : Index → Coordinates (n + 1) (m + 1) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    SourceIndex → (Index → MixedInput ℂ (n + 2) (m + 2))
  | ⟨[], v⟩ => Fin.elim0 v
  | ⟨w :: ws, v⟩ => OriginalLeadingFinalTypeTransfer.positionImage (representativeWord (w :: ws))
      (fun _ : Fin 1 => raiseRecord (representativeWord (w :: ws) v)) v z
      (fun cd => OriginalGeneratorCoefficientSplit.leadingGenerator cd) n m P V

def leadingSupport (S : Finset (List RecordType)) : Finset SourceIndex := by
  classical
  exact S.sigma recordPositions

/-- Exact flattening of the ORIGINAL finite outer-type and position sums.
No commutative regrouping of record variables or diagonal input restriction. -/
theorem sourceImage_sum {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (S : Finset (List RecordType))
    (P : Index → Coordinates (n + 1) (m + 1) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    (∑ x ∈ leadingSupport S, sourceImage z n m P V x) =
      ∑ u ∈ S, NormalizedQPositionTensorReassembly.leadingTypeImage z (n + 1) (m + 1) P V u := by
  classical
  rw [leadingSupport, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  cases u with
  | nil => simp [recordPositions, NormalizedQPositionTensorReassembly.leadingTypeImage]
  | cons w ws => rfl

theorem sourceImage_zero_of_inactive {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (S : Finset (List RecordType))
    (P : Index → Coordinates (n + 1) (m + 1) → Expansion RecordVariable)
    (x : SourceIndex) (hx : x ∈ leadingSupport S) (hi : ¬ Active z x)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    sourceImage z n m P V x = 0 := by
  classical
  rcases x with ⟨u, v⟩
  cases u with
  | nil => exact Fin.elim0 v
  | cons w ws =>
      have hp : v ∈ recordPositions (w :: ws) := (Finset.mem_sigma.mp hx).2
      have hz : representativeWord (w :: ws) v ≠ .inl () := (Finset.mem_filter.mp hp).2
      apply OriginalLeadingFinalTypeTransfer.positionImage_mismatched_zero
      intro hm
      exact hi ⟨ws.length, representativeWord (w :: ws), v,
        representativeWord_types (w :: ws), rfl, hz, hm⟩

theorem normalized_source_sum_le {d n m : ℕ} (z : Fin d → RecordVariable)
    (S : Finset SourceIndex)
    (E : SourceIndex → Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (r : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hzero : ∀ x ∈ S, ¬ Active z x → E x = 0)
    (hterm : ∀ x ∈ S, Active z x →
      gamma r (E x) * factorialWeight z / (r.factorial : ℝ) ≤ A * (finalOrderAt z x.2.val : ℝ)) :
    gamma r (∑ x ∈ S, E x) * factorialWeight z / (r.factorial : ℝ) ≤
      A * ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  have hz := (factorialWeight_pos z).le
  calc
    _ = gamma r (∑ x ∈ S, E x) * (factorialWeight z / (r.factorial : ℝ)) := by ring
    _ ≤ (∑ x ∈ S, gamma r (E x)) * (factorialWeight z / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (gamma_sum_le r S E) (by positivity)
    _ = ∑ x ∈ S, gamma r (E x) * factorialWeight z / (r.factorial : ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x ∈ activeSource z S, gamma r (E x) * factorialWeight z / (r.factorial : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      have hi : ¬ Active z x := by
        intro ha
        exact hn (Finset.mem_filter.mpr ⟨hx, ha⟩)
      rw [hzero x hx hi, gamma_zero, zero_mul, zero_div]
    _ ≤ ∑ x ∈ activeSource z S, A * (finalOrderAt z x.2.val : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hterm x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    _ = A * (∑ x ∈ activeSource z S, (finalOrderAt z x.2.val : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ A * ∑ i, (recordOrder (z i) : ℝ) :=
      mul_le_mul_of_nonneg_left (active_sum_orders z S) hA

/-- Choose ALL coefficient witnesses BEFORE any full input tensors,
then assemble their actual finite source sum with the SAME original gamma. -/
theorem exists_actual_leading_source_sum {d : ℕ} (z : Fin d → RecordVariable)
    (n m r : ℕ) (S : Finset (List RecordType))
    (P : Index → Coordinates (n + 1) (m + 1) → Expansion RecordVariable)
    (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ x ∈ leadingSupport S,
      ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
        (∀ V, assemble E V = sourceImage z n m P V x) ∧
        gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ A * (finalOrderAt z x.2.val : ℝ) ∧
        (¬ Active z x → E = 0)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble E V = ∑ u ∈ S,
        NormalizedQPositionTensorReassembly.leadingTypeImage z (n + 1) (m + 1) P V u) ∧
      gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ A * ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  have hall : ∀ x : SourceIndex,
      ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
        x ∈ leadingSupport S →
          (∀ V, assemble E V = sourceImage z n m P V x) ∧
          gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ A * (finalOrderAt z x.2.val : ℝ) ∧
          (¬ Active z x → E = 0) := by
    intro x
    by_cases hx : x ∈ leadingSupport S
    · obtain ⟨E, he⟩ := h x hx
      exact ⟨E, fun _ => he⟩
    · exact ⟨0, fun hn => False.elim (hx hn)⟩
  choose E hE using hall
  refine ⟨∑ x ∈ leadingSupport S, E x, ?_, ?_⟩
  · intro V
    refine (ABCAssemblyLinear.assemble_sum (leadingSupport S) E V).trans ?_
    exact (Finset.sum_congr rfl (fun x hx => (hE x hx).1 V)).trans
      (sourceImage_sum z n m S P V)
  · exact normalized_source_sum_le z (leadingSupport S) E r A hA
      (fun x hx => (hE x hx).2.2) (fun x hx _ => (hE x hx).2.1)

end ProjectiveTwistorEinsteinGerms.OrderedLeadingSupportAggregation
end
