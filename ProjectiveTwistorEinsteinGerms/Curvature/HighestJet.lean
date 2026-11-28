module

public import ProjectiveTwistorEinsteinGerms.Curvature.DifferentialBianchi

/-!
# Actual ordered highest curvature arrays and their chiral readouts

The hypotheses are the homogeneous tensor equations, including differential
Bianchi in every chosen derivative slot. Their derivation by subtracting full
nonlinear completion/commutator identities remains separate. This file does
not assume a free-input inverse in a structure field.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.HighestCurvature

open FixedTangent Spinor OrderZeroCurvature Equiv

abbrev Jet (r : ℕ) := (Fin r → Index) → Tensor

structure Compatible {r : ℕ} (J : Jet r) : Prop where
  algebraic : ∀ v, IsAlgebraic (J v)
  ricci_zero : ∀ v b c, ricci (J v) b c = 0
  derivative_perm : ∀ (σ : Perm (Fin r)) v, J (v ∘ σ) = J v
  bianchi : ∀ (i : Fin r) v, DifferentialBianchi (fun a => J (Function.update v i a))

def plusArray {r : ℕ} (J : Jet r) : HighestSpinor.Array r := fun u p =>
  readPlus (J (fun i => (u (Sum.inl i), p i)))
    (u (Sum.inr 0)) (u (Sum.inr 1)) (u (Sum.inr 2)) (u (Sum.inr 3))

def minusArray {r : ℕ} (J : Jet r) : HighestSpinor.Array r := fun u p =>
  readMinus (J (fun i => (p i, u (Sum.inl i))))
    (u (Sum.inr 0)) (u (Sum.inr 1)) (u (Sum.inr 2)) (u (Sum.inr 3))

private theorem component_permutation (ψ : SymmetricFour ℂ)
    (q : Fin 4 → SpinIndex) (τ : Perm (Fin 4)) :
    component ψ (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) =
      component ψ (q 0) (q 1) (q 2) (q 3) := by
  have h1 : ((fun i => basisVector ℂ (q i)) ∘ τ) =
      ![basisVector ℂ (q (τ 0)), basisVector ℂ (q (τ 1)),
        basisVector ℂ (q (τ 2)), basisVector ℂ (q (τ 3))] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (fun i => basisVector ℂ (q i)) =
      ![basisVector ℂ (q 0), basisVector ℂ (q 1),
        basisVector ℂ (q 2), basisVector ℂ (q 3)] := by
    funext i
    fin_cases i <;> rfl
  unfold component
  rw [← h1, ← h2]
  exact ψ.property τ _

private theorem plus_permutation {T : Tensor} (ha : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = 0) (q : Fin 4 → SpinIndex) (τ : Perm (Fin 4)) :
    readPlus T (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) =
      readPlus T (q 0) (q 1) (q 2) (q 3) := by
  simp_rw [readPlus_decoded T ha hr]
  exact component_permutation _ q τ

private theorem minus_permutation {T : Tensor} (ha : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = 0) (q : Fin 4 → SpinIndex) (τ : Perm (Fin 4)) :
    readMinus T (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) =
      readMinus T (q 0) (q 1) (q 2) (q 3) := by
  simp_rw [readMinus_decoded T ha hr]
  exact component_permutation _ q τ

private theorem weyl_swap_eq {r : ℕ} (k : Fin 4) :
    sumCongr (Equiv.refl (Fin r)) (swap k 0) =
      swap (Sum.inr k : HighestSpinor.Slots r) (Sum.inr 0) := by
  apply Equiv.ext
  intro z
  rcases z with i | j
  · simp [swap_apply_def]
  · by_cases hjk : j = k <;> by_cases hj0 : j = 0 <;>
      simp [swap_apply_def, hjk, hj0]

theorem spinor_compatible_of_first_trace {r : ℕ} (T : HighestSpinor.Array r)
    (hw : ∀ (τ : Perm (Fin 4)) u p,
      T (u ∘ sumCongr (Equiv.refl (Fin r)) τ) p = T u p)
    (hp : ∀ (σ : Perm (Fin r)) u p,
      T (u ∘ sumCongr σ (Equiv.refl (Fin 4))) (p ∘ σ) = T u p)
    (ht : ∀ (i : Fin r) u p, alternatingTrace (fun a b =>
      T (Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) p) = 0) :
    HighestSpinor.Compatible r T := by
  have hs (p) (i : HighestSpinor.Slots r) (v : HighestSpinor.Slots r → SpinIndex) :
      T (v ∘ swap i (Sum.inr (0 : Fin 4))) p = T v p := by
    rcases i with i | k
    · exact slot_swap_of_trace_zero (fun v => T v p) (by simp) (fun v => ht i v p) v
    · simpa only [weyl_swap_eq] using hw (swap k 0) v p
  refine ⟨hw, hp, ?_⟩
  intro i k u p
  apply trace_zero_of_slot_swap (fun v => T v p) (by simp)
  intro v
  exact permutation_invariant_of_swaps (fun v => T v p)
    (fun a b v => swaps_invariant_of_star (fun v => T v p) (Sum.inr 0) (hs p) a b v)
    (swap (Sum.inl i) (Sum.inr k)) v

theorem plusArray_compatible {r : ℕ} {J : Jet r} (h : Compatible J) :
    HighestSpinor.Compatible r (plusArray J) := by
  apply spinor_compatible_of_first_trace
  · intro τ u p
    change readPlus (J (fun i => (u (Sum.inl i), p i)))
      (u (Sum.inr (τ 0))) (u (Sum.inr (τ 1)))
      (u (Sum.inr (τ 2))) (u (Sum.inr (τ 3))) = _
    exact plus_permutation (h.algebraic _) (h.ricci_zero _) (fun k => u (Sum.inr k)) τ
  · intro σ u p
    change readPlus (J ((fun i => (u (Sum.inl i), p i)) ∘ σ)) _ _ _ _ = _
    rw [h.derivative_perm]
    rfl
  · intro i u p
    let v : Fin r → Index := fun j => (u (Sum.inl j), p j)
    let D : Derivative := fun a => J (Function.update v i a)
    have hv (a e : SpinIndex) :
        (fun j => ((Function.update (Function.update u (Sum.inl i) a)
          (Sum.inr 0) e) (Sum.inl j), p j)) = Function.update v i (a, p i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Function.update]
      · simp [Function.update, hj, v]
    have hf : (fun a e => plusArray J
        (Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) e) p) =
        (fun a e => readPlus (D (a, p i)) e (u (Sum.inr 1))
          (u (Sum.inr 2)) (u (Sum.inr 3))) := by
      funext a e
      unfold plusArray
      rw [hv]
      simp [D, Function.update]
    rw [hf]
    exact readPlus_trace_zero D (fun _ => h.algebraic _) (fun _ => h.ricci_zero _)
      (h.bianchi i v) _ _ _ _

theorem minusArray_compatible {r : ℕ} {J : Jet r} (h : Compatible J) :
    HighestSpinor.Compatible r (minusArray J) := by
  apply spinor_compatible_of_first_trace
  · intro τ u p
    change readMinus (J (fun i => (p i, u (Sum.inl i))))
      (u (Sum.inr (τ 0))) (u (Sum.inr (τ 1)))
      (u (Sum.inr (τ 2))) (u (Sum.inr (τ 3))) = _
    exact minus_permutation (h.algebraic _) (h.ricci_zero _) (fun k => u (Sum.inr k)) τ
  · intro σ u p
    change readMinus (J ((fun i => (p i, u (Sum.inl i))) ∘ σ)) _ _ _ _ = _
    rw [h.derivative_perm]
    rfl
  · intro i u p
    let v : Fin r → Index := fun j => (p j, u (Sum.inl j))
    let D : Derivative := fun a => J (Function.update v i a)
    have hv (a e : SpinIndex) :
        (fun j => (p j, (Function.update (Function.update u (Sum.inl i) a)
          (Sum.inr 0) e) (Sum.inl j))) = Function.update v i (p i, a) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Function.update]
      · simp [Function.update, hj, v]
    have hf : (fun a e => minusArray J
        (Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) e) p) =
        (fun a e => readMinus (D (p i, a)) e (u (Sum.inr 1))
          (u (Sum.inr 2)) (u (Sum.inr 3))) := by
      funext a e
      unfold minusArray
      rw [hv]
      simp [D, Function.update]
    rw [hf]
    exact readMinus_trace_zero D (fun _ => h.algebraic _) (fun _ => h.ricci_zero _)
      (h.bianchi i v) _ _ _ _

def plusInput {r : ℕ} (J : Jet r) : FreePlus ℂ r := HighestSpinor.plusProjection (plusArray J)
def minusInput {r : ℕ} (J : Jet r) : FreeMinus ℂ r := HighestSpinor.minusProjection (minusArray J)

theorem plusInput_reconstruction {r : ℕ} {J : Jet r} (h : Compatible J) :
    HighestSpinor.ofInput (plusInput J) = plusArray J := by
  exact (HighestSpinor.ofInput_plusProjection _).trans
    (HighestSpinor.average_eq (plusArray_compatible h))

theorem minusInput_reconstruction {r : ℕ} {J : Jet r} (h : Compatible J) :
    HighestSpinor.ofNegative (minusInput J) = minusArray J := by
  change HighestSpinor.ofInput ((TensorProduct.comm ℂ (symmetricForms ℂ r)
    (symmetricForms ℂ (r + 4))) ((TensorProduct.comm ℂ (symmetricForms ℂ r)
      (symmetricForms ℂ (r + 4))).symm (HighestSpinor.plusProjection (minusArray J)))) = _
  rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection,
    HighestSpinor.average_eq (minusArray_compatible h)]

theorem existsUnique_inputs {r : ℕ} {J : Jet r} (h : Compatible J) :
    ∃! U : FreePlus ℂ r × FreeMinus ℂ r,
      HighestSpinor.ofInput U.1 = plusArray J ∧
        HighestSpinor.ofNegative U.2 = minusArray J := by
  obtain ⟨U, hU, hu⟩ := HighestSpinor.existsUnique_input (plusArray_compatible h)
  obtain ⟨V, hV, hv⟩ := HighestSpinor.existsUnique_negative_input (minusArray_compatible h)
  exact ⟨(U, V), ⟨hU, hV⟩, fun W hW => Prod.ext (hu _ hW.1) (hv _ hW.2)⟩

end ProjectiveTwistorEinsteinGerms.HighestCurvature
