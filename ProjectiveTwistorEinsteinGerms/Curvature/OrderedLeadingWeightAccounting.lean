module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQQuantitativePositionTransfers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedLeadingWeightAccounting

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalLeadingPositionInput
open OrderedTypeSpliceAccounting NormalizedQDegreeWeight
open NormalizedQQuantitativePositionTransfers ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open scoped BigOperators

theorem raise_type_injective (x y : RecordVariable)
    (h : recordType (raiseRecord x) = recordType (raiseRecord y)) : recordType x = recordType y := by
  rcases x with u | ⟨r, q⟩
  · cases u
    rcases y with u | ⟨s, q'⟩
    · cases u
      rfl
    · cases h
  · rcases y with u | ⟨s, q'⟩
    · cases u
      cases h
    · change Sum.inr (r + 1, q.1) = Sum.inr (s + 1, q'.1) at h
      have he : (r + 1, q.1) = (s + 1, q'.1) := Sum.inr.inj h
      have hr : r = s := by have hn := congrArg Prod.fst he; omega
      have hc : q.1 = q'.1 := congrArg Prod.snd he
      change Sum.inr (r, q.1) = Sum.inr (s, q'.1)
      exact congrArg Sum.inr (Prod.ext hr hc)

theorem recordOrder_raise (x : RecordVariable) (h : x ≠ .inl ()) :
    recordOrder (raiseRecord x) = recordOrder x + 1 := by
  rcases x with u | ⟨r, q⟩
  · cases u
    exact (h rfl).elim
  · rfl

/-- A leading substitution retains the ORIGINAL position v;the singleton
inner interval recovers its exact raised type in the final word. -/
theorem matched_leading_selected_type {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + 1) → RecordVariable)
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z) :
    recordType (z v) = recordType (raiseRecord (outer v)) := by
  have h0 := congrArg (fun u : List RecordType => u[0]?)
    (matched_inner_interval outer (fun _ : Fin 1 => raiseRecord (outer v)) v z hm)
  have hv : (List.ofFn (fun i => recordType (z i)))[v.val]? =
      some (recordType (raiseRecord (outer v))) := by simpa using h0
  have hi : v.val < (List.ofFn (fun i => recordType (z i))).length := by simpa using v.isLt
  rw [List.getElem?_eq_getElem hi, List.getElem_ofFn] at hv
  exact Option.some.inj hv

theorem matched_leading_order {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + 1) → RecordVariable) (hz : outer v ≠ .inl ())
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z) :
    recordOrder (z v) = recordOrder (outer v) + 1 :=
  (congrArg NormalizedQDegreeWeight.typeOrder (matched_leading_selected_type outer v z hm)).trans
    (recordOrder_raise (outer v) hz)

/-- No extra outer-type support multiplicity:one old ordered type word
per final word and original leading position. -/
theorem matched_leading_types_unique {a : ℕ}
    (outer outer' : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (z : Fin (a + 1) → RecordVariable)
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z)
    (hm' : Matched outer' (fun _ : Fin 1 => raiseRecord (outer' v)) v z) :
    (fun i => recordType (outer i)) = (fun i => recordType (outer' i)) := by
  have hs := raise_type_injective (outer v) (outer' v)
    ((matched_leading_selected_type outer v z hm).symm.trans
      (matched_leading_selected_type outer' v z hm'))
  exact List.ofFn_injective (matched_types_unique outer outer'
    (fun _ : Fin 1 => raiseRecord (outer v)) (fun _ : Fin 1 => raiseRecord (outer' v))
    v z hm hm' hs).1

theorem matched_leading_factorial_balance {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + 1) → RecordVariable) (hz : outer v ≠ .inl ())
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z) :
    factorialWeight z = (recordOrder (z v) : ℝ) * factorialWeight outer := by
  rcases hx : outer v with u | ⟨t, q⟩
  · cases u
    exact (hz hx).elim
  · have ht : recordType (outer v) = .inr (t, q.1) := by rw [hx]; rfl
    have hb := matched_factorialWeight_balance outer
      (fun _ : Fin 1 => raiseRecord (outer v)) v z t q.1 ht hm
    have hin : factorialWeight (fun _ : Fin 1 => raiseRecord (outer v)) =
        ((t + 1).factorial : ℝ) := by
      simp [factorialWeight, hx, raiseRecord, recordOrder, recordType, typeOrder]
    have hj : recordOrder (z v) = t + 1 := by
      rw [matched_leading_order outer v z hz hm, hx]
      rfl
    apply mul_right_cancel₀ (show (t.factorial : ℝ) ≠ 0 by positivity)
    calc
      _ = factorialWeight outer * ((t + 1).factorial : ℝ) := by simpa only [hin] using hb
      _ = ((recordOrder (z v) : ℝ) * factorialWeight outer) * (t.factorial : ℝ) := by
        rw [hj, Nat.factorial_succ]
        push_cast
        ring

/-- The leading factorial ratio is exactly j_v/r,not a degree-dependent
overcount of the outer type support. -/
theorem matched_leading_factorial_normalization {a : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (z : Fin (a + 1) → RecordVariable) (hz : outer v ≠ .inl ())
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z)
    (r : ℕ) (hr : 0 < r) :
    (((r - 1).factorial : ℝ) / factorialWeight outer) *
      (factorialWeight z / (r.factorial : ℝ)) = (recordOrder (z v) : ℝ) / (r : ℝ) := by
  have ho := (factorialWeight_pos outer).ne'
  have hf0 : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : r - 1 + 1 = r := by omega
  have hf := congrArg (fun n : ℕ => (n : ℝ)) (Nat.factorial_succ (r - 1))
  rw [he] at hf
  push_cast at hf
  rw [matched_leading_factorial_balance outer v z hz hm, hf]
  field_simp [ho, hf0, hr0]

/-- Original gamma leading transfer plus actual matched factorials gives
the paper A_d*((r-1)/r)*j_v bound,in particular at most A_d*j_v. -/
theorem normalized_leading_term_le {a n m k l : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (z : Fin (a + 1) → RecordVariable) (hz : outer v ≠ .inl ())
    (hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z)
    (r : ℕ) (hr : 0 < r)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) k l)
    (A : ℝ) (hA : 0 ≤ A) (htransfer : gamma r E ≤ gamma (r - 1) B)
    (hB : gamma (r - 1) B ≤ A * ((r - 1 : ℕ) : ℝ) *
      (((r - 1).factorial : ℝ) / factorialWeight outer)) :
    gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ A * (recordOrder (z v) : ℝ) := by
  have hz0 := (factorialWeight_pos z).le
  have hratio : ((r - 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 := by
    exact (div_le_one (by exact_mod_cast hr)).mpr (Nat.cast_le.mpr (Nat.sub_le r 1))
  calc
    _ = gamma r E * (factorialWeight z / (r.factorial : ℝ)) := by ring
    _ ≤ (A * ((r - 1 : ℕ) : ℝ) * (((r - 1).factorial : ℝ) / factorialWeight outer)) *
        (factorialWeight z / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (htransfer.trans hB) (by positivity)
    _ = A * ((r - 1 : ℕ) : ℝ) *
        ((((r - 1).factorial : ℝ) / factorialWeight outer) *
          (factorialWeight z / (r.factorial : ℝ))) := by ring
    _ = A * ((r - 1 : ℕ) : ℝ) * ((recordOrder (z v) : ℝ) / (r : ℝ)) := by
      rw [matched_leading_factorial_normalization outer v z hz hm r hr]
    _ = (A * (recordOrder (z v) : ℝ)) * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by ring
    _ ≤ A * (recordOrder (z v) : ℝ) := mul_le_of_le_one_right (by positivity) hratio

def LeadingActive {a : ℕ} (z : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (T : Fin (a + 1) → RecordType) : Prop :=
  ∃ outer : Fin (a + 1) → RecordVariable, (fun i => recordType (outer i)) = T ∧
    outer v ≠ .inl () ∧ Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z

theorem leading_active_unique {a : ℕ} (z : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (T T' : Fin (a + 1) → RecordType)
    (h : LeadingActive z v T) (h' : LeadingActive z v T') : T = T' := by
  obtain ⟨outer, he, _, hm⟩ := h
  obtain ⟨outer', he', _, hm'⟩ := h'
  exact he.symm.trans ((matched_leading_types_unique outer outer' v z hm hm').trans he')

def activeLeading {a : ℕ} (z : Fin (a + 1) → RecordVariable)
    (S : Finset (Fin (a + 1) × (Fin (a + 1) → RecordType))) :
    Finset (Fin (a + 1) × (Fin (a + 1) → RecordType)) := by
  classical
  exact S.filter (fun x => LeadingActive z x.1 x.2)

/-- Fixed final word:each active support pair injects into its ORIGINAL
position,so the weighted linear sum is at most sum_i j_i. -/
theorem leading_active_sum_orders {a : ℕ} (z : Fin (a + 1) → RecordVariable)
    (S : Finset (Fin (a + 1) × (Fin (a + 1) → RecordType))) :
    (∑ x ∈ activeLeading z S, (recordOrder (z x.1) : ℝ)) ≤
      ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  have hinj : Set.InjOn Prod.fst
      (activeLeading z S : Set (Fin (a + 1) × (Fin (a + 1) → RecordType))) := by
    rintro ⟨v, T⟩ hT ⟨v', T'⟩ hT' he
    change v = v' at he
    cases he
    exact Prod.ext rfl (leading_active_unique z v T T'
      (Finset.mem_filter.mp hT).2 (Finset.mem_filter.mp hT').2)
  calc
    _ = ∑ i ∈ (activeLeading z S).image Prod.fst, (recordOrder (z i) : ℝ) :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ i : Fin (a + 1), (recordOrder (z i) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Nat.cast_nonneg _)

/-- The actual finite sum of original ABC witnesses has normalized gamma
at most A*sum_i j_i. The hypotheses expose each prior quantitative bound
and its zero witness,without replacing the mass or assuming the conclusion. -/
theorem normalized_leading_sum_le {a n m : ℕ} (z : Fin (a + 1) → RecordVariable)
    (S : Finset (Fin (a + 1) × (Fin (a + 1) → RecordType)))
    (E : (Fin (a + 1) × (Fin (a + 1) → RecordType)) →
      Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (r : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hzero : ∀ x ∈ S, ¬ LeadingActive z x.1 x.2 → E x = 0)
    (hterm : ∀ x ∈ S, LeadingActive z x.1 x.2 →
      gamma r (E x) * factorialWeight z / (r.factorial : ℝ) ≤ A * (recordOrder (z x.1) : ℝ)) :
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
    _ = ∑ x ∈ activeLeading z S, gamma r (E x) * factorialWeight z / (r.factorial : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      have hi : ¬ LeadingActive z x.1 x.2 := by
        intro ha
        exact hn (Finset.mem_filter.mpr ⟨hx, ha⟩)
      rw [hzero x hx hi, gamma_zero, zero_mul, zero_div]
    _ ≤ ∑ x ∈ activeLeading z S, A * (recordOrder (z x.1) : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hterm x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    _ = A * (∑ x ∈ activeLeading z S, (recordOrder (z x.1) : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ A * ∑ i, (recordOrder (z i) : ℝ) :=
      mul_le_mul_of_nonneg_left (leading_active_sum_orders z S) hA

end ProjectiveTwistorEinsteinGerms.OrderedLeadingWeightAccounting
end
