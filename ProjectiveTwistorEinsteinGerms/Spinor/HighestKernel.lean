module

public import ProjectiveTwistorEinsteinGerms.Spinor.SlotSymmetry
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The higher homogeneous spinor compatibility kernel

Derivative and Weyl slots stay distinct. Weyl symmetry, simultaneous derivative
pair permutations and the actual alternating contractions imply separate full
symmetry. The resulting arrays are exactly the original free tensor inputs.
The bridge from full ordered curvature-jet commutators and differential Bianchi
to these highest spinor conditions remains a separate obligation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.HighestSpinor

open FixedTangent Spinor Equiv
open scoped TensorProduct

abbrev Slots (r : ℕ) := Fin r ⊕ Fin 4
abbrev Array (r : ℕ) := (Slots r → SpinIndex) → (Fin r → SpinIndex) → ℂ
abbrev Record (r : ℕ) := (Fin ((r + 4) + 1) × Fin (r + 1)) → ℂ

def numbering (r : ℕ) : Slots r ≃ Fin (r + 4) := finSumFinEquiv

def count {r : ℕ} (u : Slots r → SpinIndex) : Fin ((r + 4) + 1) :=
  onesCount (u ∘ (numbering r).symm)

def canonical {r : ℕ} (k : Fin ((r + 4) + 1)) : Slots r → SpinIndex :=
  canonicalSlots k ∘ numbering r

theorem count_canonical {r : ℕ} (k : Fin ((r + 4) + 1)) : count (canonical k) = k := by
  unfold count canonical
  have h : (canonicalSlots k ∘ numbering r) ∘ (numbering r).symm = canonicalSlots k := by
    funext i
    simp
  rw [h, onesCount_canonicalSlots]

theorem count_perm {r : ℕ} (u : Slots r → SpinIndex) (σ : Perm (Slots r)) :
    count (u ∘ σ) = count u := by
  let e := numbering r
  let τ : Perm (Fin (r + 4)) := (e.symm.trans σ).trans e
  have h : (u ∘ σ) ∘ e.symm = (u ∘ e.symm) ∘ τ := by
    funext i
    simp [τ, Function.comp_def]
  change onesCount ((u ∘ σ) ∘ e.symm) = onesCount (u ∘ e.symm)
  rw [h, onesCount_comp]

theorem exists_perm_to_canonical {r : ℕ} (u : Slots r → SpinIndex) :
    ∃ σ : Perm (Slots r), u ∘ σ = canonical (count u) := by
  let e := numbering r
  obtain ⟨τ, hτ⟩ := exists_perm_of_onesCount_eq (u ∘ e.symm)
    (canonicalSlots (count u)) (by rw [onesCount_canonicalSlots]; rfl)
  refine ⟨(e.trans τ).trans e.symm, ?_⟩
  funext i
  have h := congrFun hτ (e i)
  simpa only [canonical, Function.comp_apply, Equiv.trans_apply] using h

structure Compatible (r : ℕ) (T : Array r) : Prop where
  weyl_perm : ∀ (τ : Perm (Fin 4)) u p,
    T (u ∘ sumCongr (Equiv.refl (Fin r)) τ) p = T u p
  paired_perm : ∀ (σ : Perm (Fin r)) u p,
    T (u ∘ sumCongr σ (Equiv.refl (Fin 4))) (p ∘ σ) = T u p
  trace_zero : ∀ (i : Fin r) (k : Fin 4) u p,
    alternatingTrace (fun a b =>
      T (Function.update (Function.update u (Sum.inl i) a) (Sum.inr k) b) p) = 0

private theorem weyl_swap_eq {r : ℕ} (k : Fin 4) :
    sumCongr (Equiv.refl (Fin r)) (swap k 0) =
      swap (Sum.inr k : Slots r) (Sum.inr 0) := by
  apply Equiv.ext
  intro z
  rcases z with i | j
  · simp [swap_apply_def]
  · by_cases hjk : j = k <;> by_cases hj0 : j = 0 <;>
      simp [swap_apply_def, hjk, hj0]

namespace Compatible

theorem unprimed_permutation {r : ℕ} {T : Array r} (h : Compatible r T)
    (σ : Perm (Slots r)) (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    T (u ∘ σ) p = T u p := by
  have hs (i : Slots r) (v : Slots r → SpinIndex) :
      T (v ∘ swap i (Sum.inr (0 : Fin 4))) p = T v p := by
    rcases i with i | k
    · exact slot_swap_of_trace_zero (fun v => T v p) (by simp)
        (fun v => h.trace_zero i 0 v p) v
    · simpa only [weyl_swap_eq] using h.weyl_perm (swap k 0) v p
  exact permutation_invariant_of_swaps (fun v => T v p)
    (fun i j v => swaps_invariant_of_star (fun v => T v p) (Sum.inr 0) hs i j v) σ u

theorem primed_permutation {r : ℕ} {T : Array r} (h : Compatible r T)
    (σ : Perm (Fin r)) (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    T u (p ∘ σ) = T u p := by
  have hu := h.unprimed_permutation (sumCongr σ (Equiv.refl (Fin 4))) u (p ∘ σ)
  exact hu.symm.trans (h.paired_perm σ u p)

end Compatible

def record {r : ℕ} (T : Array r) : Record r := fun k =>
  T (canonical k.1) (canonicalSlots k.2)

theorem Compatible.component_eq_record {r : ℕ} {T : Array r} (h : Compatible r T)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    T u p = record T (count u, onesCount p) := by
  obtain ⟨σ, hσ⟩ := exists_perm_to_canonical u
  obtain ⟨τ, hτ⟩ := exists_perm_of_onesCount_eq p (canonicalSlots (onesCount p))
    (by rw [onesCount_canonicalSlots])
  have h1 : T u p = T (canonical (count u)) p := by
    simpa only [hσ] using (h.unprimed_permutation σ u p).symm
  have h2 : T (canonical (count u)) p =
      T (canonical (count u)) (canonicalSlots (onesCount p)) := by
    simpa only [hτ] using (h.primed_permutation τ (canonical (count u)) p).symm
  exact h1.trans h2

def ofInput {r : ℕ} (U : FreePlus ℂ r) : Array r := fun u p =>
  mixedComponent ℂ (r + 4) r (count u) (onesCount p) U

theorem record_ofInput {r : ℕ} (U : FreePlus ℂ r) :
    record (ofInput U) = mixedRecordLinearEquiv ℂ (r + 4) r U := by
  funext k
  rcases k with ⟨a, j⟩
  simp only [record, ofInput, count_canonical, onesCount_canonicalSlots,
    mixedRecordLinearEquiv_apply]

theorem ofInput_compatible {r : ℕ} (U : FreePlus ℂ r) : Compatible r (ofInput U) where
  weyl_perm τ u p := by simp only [ofInput, count_perm]
  paired_perm σ u p := by simp only [ofInput, count_perm, onesCount_comp]
  trace_zero i k u p :=
    trace_zero_of_slot_swap (fun v => ofInput U v p) (i := Sum.inl i) (j := Sum.inr k)
      (by simp) (fun v => by simp only [ofInput, count_perm]) u

theorem ofInput_tmul {r : ℕ} (ψ : symmetricForms ℂ (r + 4)) (φ : symmetricForms ℂ r)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    ofInput (ψ ⊗ₜ[ℂ] φ) u p =
      ψ.val (fun i => basisVector ℂ (u ((numbering r).symm i))) *
        φ.val (fun i => basisVector ℂ (p i)) := by
  unfold ofInput count
  rw [mixedComponent_tmul, ← component_eq_generalRecord ℂ ψ (u ∘ (numbering r).symm),
    ← component_eq_generalRecord ℂ φ p]
  rfl

def inputOf {r : ℕ} (T : Array r) : FreePlus ℂ r :=
  (mixedRecordLinearEquiv ℂ (r + 4) r).symm (record T)

theorem ofInput_inputOf {r : ℕ} {T : Array r} (h : Compatible r T) : ofInput (inputOf T) = T := by
  funext u p
  unfold ofInput inputOf
  rw [mixedComponent_inverse]
  exact (h.component_eq_record u p).symm

theorem inputOf_ofInput {r : ℕ} (U : FreePlus ℂ r) : inputOf (ofInput U) = U := by
  apply (mixedRecordLinearEquiv ℂ (r + 4) r).injective
  change mixedRecordLinearEquiv ℂ (r + 4) r
    ((mixedRecordLinearEquiv ℂ (r + 4) r).symm (record (ofInput U))) = _
  rw [LinearEquiv.apply_symm_apply, record_ofInput]

theorem existsUnique_input {r : ℕ} {T : Array r} (h : Compatible r T) :
    ∃! U : FreePlus ℂ r, ofInput U = T := by
  refine ⟨inputOf T, ofInput_inputOf h, ?_⟩
  intro U hU
  simpa only [inputOf_ofInput] using congrArg inputOf hU

def ofNegative {r : ℕ} (U : FreeMinus ℂ r) : Array r :=
  ofInput (TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4)) U)

theorem ofNegative_component {r : ℕ} (U : FreeMinus ℂ r)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    ofNegative U u p = mixedComponent ℂ r (r + 4) (onesCount p) (count u) U :=
  mixedComponent_comm ℂ r (r + 4) U (onesCount p) (count u)

theorem ofNegative_compatible {r : ℕ} (U : FreeMinus ℂ r) : Compatible r (ofNegative U) :=
  ofInput_compatible _

/-- For the negative chirality, `Slots r` are the primed slots and `Fin r` the unprimed ones. -/
theorem existsUnique_negative_input {r : ℕ} {T : Array r} (h : Compatible r T) :
    ∃! U : FreeMinus ℂ r, ofNegative U = T := by
  obtain ⟨U, hU, huniq⟩ := existsUnique_input h
  let e := TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))
  refine ⟨e.symm U, ?_, ?_⟩
  · change ofInput (e (e.symm U)) = T
    rw [LinearEquiv.apply_symm_apply, hU]
  · intro V hV
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact huniq (e V) hV

end ProjectiveTwistorEinsteinGerms.HighestSpinor
