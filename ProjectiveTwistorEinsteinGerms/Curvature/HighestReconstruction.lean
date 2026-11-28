module

public import ProjectiveTwistorEinsteinGerms.Curvature.HighestInjectivity

/-!
# Reconstruction of the full homogeneous ordered curvature system

Original independent free tensors give actual covariant curvature components.
The converse differential Bianchi identity uses full spinor symmetry and the
two-dimensional alternating identity, with all derivative spectators retained.
Nonlinear lower-jet commutator cancellation remains a separate obligation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.HighestCurvature

open FixedTangent Spinor OrderZeroCurvature Equiv
open scoped BigOperators

def value {r : ℕ} (T : HighestSpinor.Array r) (d p : Fin r → SpinIndex)
    (a b c e : SpinIndex) : ℂ := T (Sum.elim d ![a, b, c, e]) p

def chiralSlice {r : ℕ} (T : HighestSpinor.Array r) (h : HighestSpinor.Compatible r T)
    (d p : Fin r → SpinIndex) : SymmetricFour ℂ :=
  ⟨coordinateForm ℂ (fun q => T (Sum.elim d q) p), by
    intro σ v
    apply coordinateForm_invariant ℂ
    intro τ q
    have he : Sum.elim d (q ∘ τ) =
        Sum.elim d q ∘ sumCongr (Equiv.refl (Fin r)) τ := by
      funext s
      rcases s with j | k <;> rfl
    rw [he]
    exact h.weyl_perm τ _ p⟩

theorem component_chiralSlice {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.Compatible r T) (d p : Fin r → SpinIndex) (a b c e : SpinIndex) :
    component (chiralSlice T h d p) a b c e = value T d p a b c e := by
  have hv : ![basisVector ℂ a, basisVector ℂ b, basisVector ℂ c, basisVector ℂ e] =
      (fun i : Fin 4 => Pi.single (![a, b, c, e] i) 1) := by
    funext i
    fin_cases i <;> rfl
  change coordinateForm ℂ (fun q => T (Sum.elim d q) p) _ = _
  rw [hv, coordinateForm_basis]
  rfl

theorem chiralSlice_paired_perm {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.Compatible r T) (σ : Perm (Fin r)) (d p : Fin r → SpinIndex) :
    chiralSlice T h (d ∘ σ) (p ∘ σ) = chiralSlice T h d p := by
  apply component_ext
  intro a b c e
  rw [component_chiralSlice, component_chiralSlice]
  unfold value
  have he : Sum.elim (d ∘ σ) ![a, b, c, e] =
      Sum.elim d ![a, b, c, e] ∘ sumCongr σ (Equiv.refl (Fin 4)) := by
    funext s
    rcases s with j | k <;> rfl
  rw [he]
  exact h.paired_perm σ _ p

private theorem count_sum_elim {r : ℕ} (d : Fin r → SpinIndex) (q : Fin 4 → SpinIndex) :
    (HighestSpinor.count (Sum.elim d q)).val =
      (∑ j, (d j).val) + ∑ k, (q k).val := by
  change (∑ j : Fin (r + 4),
    (Sum.elim d q ((HighestSpinor.numbering r).symm j)).val) = _
  rw [(HighestSpinor.numbering r).symm.sum_comp
    (fun s => (Sum.elim d q s).val)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem sum_updated_values {r : ℕ} (d : Fin r → SpinIndex) (i : Fin r)
    (a : SpinIndex) :
    (∑ j, (Function.update d i a j).val) =
      (∑ j ∈ Finset.univ.erase i, (d j).val) + a.val := by
  rw [← Finset.sum_erase_add Finset.univ
    (fun j => (Function.update d i a j).val) (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem value_cyclic {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.Compatible r T) (d p : Fin r → SpinIndex) (i : Fin r)
    (a b c x y : SpinIndex) :
    value T (Function.update d i b) p c a x y =
      value T (Function.update d i a) p b c x y := by
  have hc : HighestSpinor.count (Sum.elim (Function.update d i b) ![c, a, x, y]) =
      HighestSpinor.count (Sum.elim (Function.update d i a) ![b, c, x, y]) := by
    apply Fin.ext
    rw [count_sum_elim, count_sum_elim, sum_updated_values, sum_updated_values]
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
    omega
  unfold value
  rw [h.component_eq_record, h.component_eq_record, hc]

theorem epsilon_schouten_function (f : SpinIndex → ℂ) (a b c : SpinIndex) :
    f a * epsilonLower b c + f b * epsilonLower c a + f c * epsilonLower a b = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [epsilonLower]

theorem value_bianchi {r : ℕ} (T : HighestSpinor.Array r)
    (h : HighestSpinor.Compatible r T) (d p : Fin r → SpinIndex) (i : Fin r)
    (a b c x y a' b' c' : SpinIndex) :
    value T (Function.update d i a) (Function.update p i a') b c x y * epsilonLower b' c' +
    value T (Function.update d i b) (Function.update p i b') c a x y * epsilonLower c' a' +
    value T (Function.update d i c) (Function.update p i c') a b x y * epsilonLower a' b' = 0 := by
  rw [value_cyclic T h d (Function.update p i b') i a b c x y,
    value_cyclic T h d (Function.update p i c') i b c a x y,
    value_cyclic T h d (Function.update p i c') i a b c x y]
  exact epsilon_schouten_function
    (fun z => value T (Function.update d i a) (Function.update p i z) b c x y) a' b' c'

def jetOfArrays {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M) : Jet r :=
  fun v => weyl (chiralSlice P hP (fun i => (v i).1) (fun i => (v i).2))
    (chiralSlice M hM (fun i => (v i).2) (fun i => (v i).1))

theorem jetOfArrays_apply {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M)
    (v : Fin r → Index) (a b c d : Index) :
    jetOfArrays P M hP hM v a b c d =
      -value P (fun i => (v i).1) (fun i => (v i).2) a.1 b.1 c.1 d.1 *
        epsilonLower a.2 b.2 * epsilonLower c.2 d.2 -
      value M (fun i => (v i).2) (fun i => (v i).1) a.2 b.2 c.2 d.2 *
        epsilonLower a.1 b.1 * epsilonLower c.1 d.1 := by
  simp only [jetOfArrays, weyl, component_chiralSlice]

theorem readPlus_jetOfArrays {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M)
    (v : Fin r → Index) (a b c d : SpinIndex) :
    readPlus (jetOfArrays P M hP hM v) a b c d =
      value P (fun i => (v i).1) (fun i => (v i).2) a b c d := by
  rw [jetOfArrays, readPlus_weyl, component_chiralSlice]

theorem readMinus_jetOfArrays {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M)
    (v : Fin r → Index) (a b c d : SpinIndex) :
    readMinus (jetOfArrays P M hP hM v) a b c d =
      value M (fun i => (v i).2) (fun i => (v i).1) a b c d := by
  rw [jetOfArrays, readMinus_weyl, component_chiralSlice]

theorem plusArray_jetOfArrays {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M) :
    plusArray (jetOfArrays P M hP hM) = P := by
  funext u p
  unfold plusArray
  rw [readPlus_jetOfArrays]
  unfold value
  have he : Sum.elim (fun i => u (Sum.inl i))
      ![u (Sum.inr 0), u (Sum.inr 1), u (Sum.inr 2), u (Sum.inr 3)] = u := by
    funext s
    rcases s with j | k
    · rfl
    · fin_cases k <;> rfl
  rw [he]

theorem minusArray_jetOfArrays {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M) :
    minusArray (jetOfArrays P M hP hM) = M := by
  funext u p
  unfold minusArray
  rw [readMinus_jetOfArrays]
  unfold value
  have he : Sum.elim (fun i => u (Sum.inl i))
      ![u (Sum.inr 0), u (Sum.inr 1), u (Sum.inr 2), u (Sum.inr 3)] = u := by
    funext s
    rcases s with j | k
    · rfl
    · fin_cases k <;> rfl
  rw [he]

private theorem first_update {r : ℕ} (v : Fin r → Index) (i : Fin r) (a : Index) :
    (fun j => (Function.update v i a j).1) =
      Function.update (fun j => (v j).1) i a.1 :=
  Function.comp_update Prod.fst v i a

private theorem second_update {r : ℕ} (v : Fin r → Index) (i : Fin r) (a : Index) :
    (fun j => (Function.update v i a j).2) =
      Function.update (fun j => (v j).2) i a.2 :=
  Function.comp_update Prod.snd v i a

theorem jetOfArrays_compatible {r : ℕ} (P M : HighestSpinor.Array r)
    (hP : HighestSpinor.Compatible r P) (hM : HighestSpinor.Compatible r M) :
    Compatible (jetOfArrays P M hP hM) where
  algebraic v := IsAlgebraic.weyl _ _
  ricci_zero v b c := ricci_weyl _ _ b c
  derivative_perm σ v := by
    change weyl (chiralSlice P hP ((fun i => (v i).1) ∘ σ) ((fun i => (v i).2) ∘ σ))
      (chiralSlice M hM ((fun i => (v i).2) ∘ σ) ((fun i => (v i).1) ∘ σ)) = _
    rw [chiralSlice_paired_perm, chiralSlice_paired_perm]
    rfl
  bianchi i v := by
    intro a b c d e
    simp only [jetOfArrays_apply, first_update, second_update]
    have hp := value_bianchi P hP (fun i => (v i).1) (fun i => (v i).2) i
      a.1 b.1 c.1 d.1 e.1 a.2 b.2 c.2
    have hm := value_bianchi M hM (fun i => (v i).2) (fun i => (v i).1) i
      a.2 b.2 c.2 d.2 e.2 a.1 b.1 c.1
    linear_combination -(epsilonLower d.2 e.2) * hp - (epsilonLower d.1 e.1) * hm

def ofInputs {r : ℕ} (U : FreePlus ℂ r) (V : FreeMinus ℂ r) : Jet r :=
  jetOfArrays (HighestSpinor.ofInput U) (HighestSpinor.ofNegative V)
    (HighestSpinor.ofInput_compatible U) (HighestSpinor.ofNegative_compatible V)

theorem ofInputs_compatible {r : ℕ} (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    Compatible (ofInputs U V) := jetOfArrays_compatible _ _ _ _

theorem plusInput_ofInputs {r : ℕ} (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    plusInput (ofInputs U V) = U := by
  unfold plusInput ofInputs
  rw [plusArray_jetOfArrays, HighestSpinor.plusProjection_ofInput]

theorem minusInput_ofInputs {r : ℕ} (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    minusInput (ofInputs U V) = V := by
  unfold minusInput ofInputs
  rw [minusArray_jetOfArrays, HighestSpinor.minusProjection_ofNegative]

theorem ofInputs_readouts {r : ℕ} {J : Jet r} (h : Compatible J) :
    ofInputs (plusInput J) (minusInput J) = J :=
  inputs_injective (ofInputs_compatible _ _) h (plusInput_ofInputs _ _) (minusInput_ofInputs _ _)

theorem existsUnique_compatible_jet {r : ℕ} (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    ∃! J : Jet r, Compatible J ∧ plusInput J = U ∧ minusInput J = V := by
  refine ⟨ofInputs U V, ⟨ofInputs_compatible U V, plusInput_ofInputs U V,
    minusInput_ofInputs U V⟩, ?_⟩
  intro J hJ
  exact inputs_injective hJ.1 (ofInputs_compatible U V)
    (hJ.2.1.trans (plusInput_ofInputs U V).symm)
    (hJ.2.2.trans (minusInput_ofInputs U V).symm)

end ProjectiveTwistorEinsteinGerms.HighestCurvature
