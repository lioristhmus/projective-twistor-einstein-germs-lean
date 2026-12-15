module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_correction_chiral_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_completed_negative_weyl_vanishes
public import Mathlib.Data.List.FinRange

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent OrderZeroCurvature SpinConnectionAlgebra Spinor Equiv

/-- The negative readout of an evaluated correction vanishes when every lower negative readout
does (Weyl part at order zero); the readout of a traceless slot action only sees the second factor. -/
theorem S_7_2_completed_negative_weyl_vanishes_v1.correction_minus
    (hK : T_7_2_correction_chiral_span) (F : OrderedCurvature.RawFamily) (Λ : ℂ) (n : ℕ)
    (hA : ∀ w : List Index, w.length ≤ n → IsAlgebraic (F w))
    (h0 : ∀ A B C D, readMinus (F [] - scalarPart Λ) A B C D = 0)
    (hL : ∀ w : List Index, w ≠ [] → w.length ≤ n → ∀ A B C D, readMinus (F w) A B C D = 0)
    (pre suf : List Index) (a b : Index) (hlen : pre.length + suf.length = n)
    (A B C D : SpinIndex) :
    readMinus (fun c d e f => OrderedCurvature.evaluate F
      (OrderedCurvature.correction pre suf a b ![c, d, e, f])) A B C D = 0 := by
  have K := hK
  unfold T_7_2_correction_chiral_span at K
  have hmem := K F Λ n hA pre suf a b hlen
  have hrl : ∀ T : Tensor, FiniteWaveReadouts.readMinusLinear A B C D T = readMinus T A B C D :=
    fun _ => rfl
  rw [← hrl]
  refine LinearMap.mem_ker.mp (Submodule.span_le.mpr ?_ hmem)
  intro T hT
  rw [SetLike.mem_coe, LinearMap.mem_ker, hrl]
  rcases hT with (⟨w, hw, hl, rfl⟩ | ⟨X, Y, w, hX, _, hw, hl, rfl⟩) | ⟨X, Y, hX, _, rfl⟩
  · exact hL w hw hl A B C D
  · have h := ChiralCurvatureAction.readMinus_action X Y hX (F w) ![A, B, C, D]
    simp only [Matrix.cons_val] at h
    rw [h]
    simp [hL w hw hl]
  · have h := ChiralCurvatureAction.readMinus_action X Y hX (F [] - scalarPart Λ) ![A, B, C, D]
    simp only [Matrix.cons_val] at h
    rw [h]
    simp [h0]

theorem S_7_2_completed_negative_weyl_vanishes_v1.ofFn_update_last {n : ℕ}
    (v : Fin (n + 1) → Index) (a : Index) :
    List.ofFn (Function.update v (Fin.last n) a) =
      List.ofFn (fun i : Fin n => v (Fin.castSucc i)) ++ [a] := by
  have hr : (fun i : Fin n => Function.update v (Fin.last n) a (Fin.castSucc i)) =
      (fun i : Fin n => v (Fin.castSucc i)) := by
    funext i
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [List.ofFn_succ', hr, Function.update_self, List.concat_eq_append]

theorem S_7_2_completed_negative_weyl_vanishes_v1.comp_perm (ψ : SymmetricFour ℂ)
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

theorem S_7_2_completed_negative_weyl_vanishes_v1.minus_perm {T : Tensor} (ha : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = 0) (q : Fin 4 → SpinIndex) (τ : Perm (Fin 4)) :
    readMinus T (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) =
      readMinus T (q 0) (q 1) (q 2) (q 3) := by
  simp_rw [readMinus_decoded T ha hr]
  exact S_7_2_completed_negative_weyl_vanishes_v1.comp_perm _ q τ

theorem S_7_2_completed_negative_weyl_vanishes_v1.alg_sub (T S : Tensor) (hT : IsAlgebraic T)
    (hS : IsAlgebraic S) : IsAlgebraic (T - S) :=
  ⟨fun a b c d => by
      simp only [Pi.sub_apply]
      rw [hT.first_swap a b c d, hS.first_swap a b c d]
      ring,
    fun a b c d => by
      simp only [Pi.sub_apply]
      rw [hT.last_swap a b c d, hS.last_swap a b c d]
      ring,
    fun a b c d => by
      simp only [Pi.sub_apply]
      rw [hT.pair_swap a b c d, hS.pair_swap a b c d],
    fun a b c d => by
      simp only [Pi.sub_apply]
      linear_combination hT.bianchi a b c d - hS.bianchi a b c d⟩

theorem S_7_2_completed_negative_weyl_vanishes_v1.ricci_sub (T S : Tensor) (b c : Index) :
    ricci (T - S) b c = ricci T b c - ricci S b c := by
  simp only [ricci, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem S_7_2_completed_negative_weyl_vanishes_v1.scalarJet_const (r : ℕ) (Λ : ℂ)
    (v w : Fin r → Index) : FiniteCurvature.scalarJet r Λ v = FiniteCurvature.scalarJet r Λ w := by
  cases r <;> rfl

theorem S_7_2_completed_negative_weyl_vanishes_v1.jet_alg (F : OrderedCurvature.RawFamily)
    (Λ : ℂ) (r : ℕ) (h : OrderedCurvature.AtOrder r Λ F) (v : Fin r → Index) :
    IsAlgebraic ((FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ) v) ∧
      ∀ b c, ricci ((FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ) v) b c = 0 := by
  cases r with
  | zero =>
    have ha := h.algebraic (List.ofFn v) (by simp)
    have hr := h.ricci (List.ofFn v) (by simp)
    refine ⟨S_7_2_completed_negative_weyl_vanishes_v1.alg_sub _ _ ha (IsAlgebraic.scalarPart Λ),
      fun b c => ?_⟩
    show ricci (F (List.ofFn v) - scalarPart Λ) b c = 0
    rw [S_7_2_completed_negative_weyl_vanishes_v1.ricci_sub, hr b c, ricci_scalarPart]
    simp
  | succ k =>
    have ha := h.algebraic (List.ofFn v) (by simp)
    have hr := h.ricci (List.ofFn v) (by simp)
    have e : (FiniteCurvature.atOrderJet (k + 1) F - FiniteCurvature.scalarJet (k + 1) Λ) v =
        F (List.ofFn v) := by
      show F (List.ofFn v) - 0 = F (List.ofFn v)
      exact sub_zero _
    rw [e]
    exact ⟨ha, fun b c => by simpa using hr b c⟩

/-- Highest-order step (Appendix A.2 kernel): a jet that is algebraic, Ricci-flat, has its
negative readout symmetric in the derivative slots and satisfies differential Bianchi in the
last slot has a compatible negative array. -/
theorem S_7_2_completed_negative_weyl_vanishes_v1.minus_compat {r : ℕ}
    (J : HighestCurvature.Jet r) (ha : ∀ v, IsAlgebraic (J v))
    (hr : ∀ v b c, ricci (J v) b c = 0)
    (hp : ∀ (σ : Perm (Fin r)) (v : Fin r → Index) (A B C D : SpinIndex),
      readMinus (J (v ∘ σ)) A B C D = readMinus (J v) A B C D)
    (hb : ∀ l : Fin r, l.val + 1 = r → ∀ v,
      DifferentialBianchi (fun a => J (Function.update v l a))) :
    HighestSpinor.Compatible r (HighestCurvature.minusArray J) := by
  have hP : ∀ (σ : Perm (Fin r)) u p, HighestCurvature.minusArray J
      (u ∘ sumCongr σ (Equiv.refl (Fin 4))) (p ∘ σ) = HighestCurvature.minusArray J u p := by
    intro σ u p
    change readMinus (J ((fun i => (p i, u (Sum.inl i))) ∘ σ)) _ _ _ _ = _
    exact hp σ _ _ _ _ _
  have hL : ∀ l : Fin r, l.val + 1 = r → ∀ u p, alternatingTrace (fun a b =>
      HighestCurvature.minusArray J
        (Function.update (Function.update u (Sum.inl l) a) (Sum.inr 0) b) p) = 0 := by
    intro l hl u p
    let v : Fin r → Index := fun j => (p j, u (Sum.inl j))
    let D : Derivative := fun a => J (Function.update v l a)
    have hv (a e : SpinIndex) :
        (fun j => (p j, (Function.update (Function.update u (Sum.inl l) a)
          (Sum.inr 0) e) (Sum.inl j))) = Function.update v l (p l, a) := by
      funext j
      by_cases hj : j = l
      · subst j
        simp [Function.update]
      · simp [Function.update, hj, v]
    have hf : (fun a e => HighestCurvature.minusArray J
        (Function.update (Function.update u (Sum.inl l) a) (Sum.inr 0) e) p) =
        (fun a e => readMinus (D (p l, a)) e (u (Sum.inr 1))
          (u (Sum.inr 2)) (u (Sum.inr 3))) := by
      funext a e
      unfold HighestCurvature.minusArray
      rw [hv]
      simp [D, Function.update]
    rw [hf]
    exact readMinus_trace_zero D (fun _ => ha _) (fun _ => hr _) (hb l hl v) _ _ _ _
  apply HighestCurvature.spinor_compatible_of_first_trace
  · intro τ u p
    change readMinus (J (fun i => (p i, u (Sum.inl i))))
      (u (Sum.inr (τ 0))) (u (Sum.inr (τ 1)))
      (u (Sum.inr (τ 2))) (u (Sum.inr (τ 3))) = _
    exact S_7_2_completed_negative_weyl_vanishes_v1.minus_perm (ha _) (hr _)
      (fun k => u (Sum.inr k)) τ
  · exact hP
  · intro i u p
    have hi := i.isLt
    let l : Fin r := ⟨r - 1, by omega⟩
    let σ : Perm (Fin r) := swap i l
    let g : HighestSpinor.Slots r ≃ HighestSpinor.Slots r := sumCongr σ (Equiv.refl (Fin 4))
    have hgl : g (Sum.inl l) = Sum.inl i := by simp [g, σ]
    have hc : ∀ a b, Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b ∘ g =
        Function.update (Function.update (u ∘ g) (Sum.inl l) a) (Sum.inr 0) b := by
      intro a b
      calc Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b ∘ g
          = Function.update (Function.update u (Sum.inl i) a) (g (Sum.inr 0)) b ∘ g := rfl
        _ = Function.update (Function.update u (Sum.inl i) a ∘ g) (Sum.inr 0) b :=
          Function.update_comp_eq_of_injective _ g.injective _ _
        _ = Function.update (Function.update u (g (Sum.inl l)) a ∘ g) (Sum.inr 0) b := by
          rw [hgl]
        _ = Function.update (Function.update (u ∘ g) (Sum.inl l) a) (Sum.inr 0) b := by
          rw [Function.update_comp_eq_of_injective _ g.injective]
    have hfun : (fun a b => HighestCurvature.minusArray J
        (Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) p) =
        (fun a b => HighestCurvature.minusArray J
          (Function.update (Function.update (u ∘ g) (Sum.inl l) a) (Sum.inr 0) b) (p ∘ σ)) := by
      funext a b
      rw [← hc a b]
      exact (hP σ _ p).symm
    rw [hfun]
    exact hL l (show r - 1 + 1 = r by omega) (u ∘ g) (p ∘ σ)

theorem S_7_2_completed_negative_weyl_vanishes_v1.ofNegative_zero (r : ℕ) :
    HighestSpinor.ofNegative (0 : FreeMinus ℂ r) = 0 := by
  funext u p
  simp [HighestSpinor.ofNegative_component]

/-- Induction on the order: every negative readout of `F` vanishes, given all row identities
of `F` and zero negative records. -/
theorem S_7_2_completed_negative_weyl_vanishes_v1.core (hK : T_7_2_correction_chiral_span)
    (F : OrderedCurvature.RawFamily) (Λ : ℂ) (hAt : ∀ n, OrderedCurvature.AtOrder n Λ F)
    (hM : ∀ n, HighestCurvature.minusInput
      (FiniteCurvature.atOrderJet n F - FiniteCurvature.scalarJet n Λ) = 0) :
    ∀ (r : ℕ) (v : Fin r → Index) (A B C D : SpinIndex),
      readMinus ((FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ) v)
        A B C D = 0 := by
  intro r
  refine Nat.strong_induction_on r ?_
  intro r ih
  have hA : ∀ w : List Index, IsAlgebraic (F w) := fun w => (hAt w.length).algebraic w rfl
  have hL : ∀ w : List Index, w ≠ [] → w.length < r → ∀ A B C D,
      readMinus (F w) A B C D = 0 := by
    intro w hw hl A B C D
    cases w with
    | nil => exact absurd rfl hw
    | cons x xs =>
      have h := ih (xs.length + 1) hl ((x :: xs).get) A B C D
      have e : (FiniteCurvature.atOrderJet (xs.length + 1) F -
          FiniteCurvature.scalarJet (xs.length + 1) Λ) (x :: xs).get = F (x :: xs) := by
        show F (List.ofFn (x :: xs).get) - 0 = F (x :: xs)
        rw [sub_zero, List.ofFn_get]
      rw [← e]
      exact h
  have h0 : 0 < r → ∀ A B C D, readMinus (F [] - scalarPart Λ) A B C D = 0 := by
    intro hr A B C D
    have h := ih 0 hr Fin.elim0 A B C D
    have e : (FiniteCurvature.atOrderJet 0 F - FiniteCurvature.scalarJet 0 Λ) Fin.elim0 =
        F [] - scalarPart Λ := by
      show F (List.ofFn Fin.elim0) - scalarPart Λ = F [] - scalarPart Λ
      simp
    rw [← e]
    exact h
  have hswap : ∀ (pre suf : List Index) (a b : Index), pre.length + suf.length + 2 = r →
      ∀ A B C D, readMinus (F (pre ++ a :: b :: suf)) A B C D =
        readMinus (F (pre ++ b :: a :: suf)) A B C D := by
    intro pre suf a b hr A B C D
    have hT : F (pre ++ a :: b :: suf) - F (pre ++ b :: a :: suf) =
        (fun c d e f => OrderedCurvature.evaluate F
          (OrderedCurvature.correction pre suf a b ![c, d, e, f])) := by
      funext c d e f
      exact (hAt r).commutator pre suf a b ![c, d, e, f] hr
    have hz := S_7_2_completed_negative_weyl_vanishes_v1.correction_minus hK F Λ
      (pre.length + suf.length) (fun w _ => hA w) (h0 (by omega))
      (fun w hw hl => hL w hw (by omega)) pre suf a b rfl A B C D
    rw [← hT, readMinus_sub] at hz
    exact sub_eq_zero.mp hz
  have hperm : ∀ l₁ l₂ : List Index, l₁.Perm l₂ → ∀ pre : List Index,
      pre.length + l₁.length = r → ∀ A B C D,
        readMinus (F (pre ++ l₁)) A B C D = readMinus (F (pre ++ l₂)) A B C D := by
    intro l₁ l₂ h
    induction h with
    | nil => intro pre _ A B C D; rfl
    | cons x _ ih₁ =>
      intro pre hl A B C D
      have h' := ih₁ (pre ++ [x]) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
        omega) A B C D
      simpa only [List.append_assoc, List.singleton_append] using h'
    | swap x y l =>
      intro pre hl A B C D
      exact hswap pre l y x (by simp only [List.length_cons] at hl; omega) A B C D
    | trans h₁ _ ih₁ ih₂ =>
      intro pre hl A B C D
      exact (ih₁ pre hl A B C D).trans (ih₂ pre (by rw [← h₁.length_eq]; exact hl) A B C D)
  have hpJ : ∀ (σ : Perm (Fin r)) (v : Fin r → Index) (A B C D : SpinIndex),
      readMinus ((FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ) (v ∘ σ))
        A B C D =
      readMinus ((FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ) v) A B C D := by
    intro σ v A B C D
    have hp := hperm (List.ofFn (v ∘ σ)) (List.ofFn v) (Equiv.Perm.ofFn_comp_perm σ v) []
      (by simp) A B C D
    simp only [List.nil_append] at hp
    show readMinus (F (List.ofFn (v ∘ σ)) - FiniteCurvature.scalarJet r Λ (v ∘ σ)) A B C D =
      readMinus (F (List.ofFn v) - FiniteCurvature.scalarJet r Λ v) A B C D
    rw [readMinus_sub, readMinus_sub, hp,
      S_7_2_completed_negative_weyl_vanishes_v1.scalarJet_const r Λ (v ∘ σ) v]
  have hb : ∀ l : Fin r, l.val + 1 = r → ∀ v, DifferentialBianchi (fun a =>
      (FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ)
        (Function.update v l a)) := by
    intro l hl v
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hlast : l = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hlast
    have hD : ∀ x, (FiniteCurvature.atOrderJet (k + 1) F - FiniteCurvature.scalarJet (k + 1) Λ)
        (Function.update v (Fin.last k) x) =
        F (List.ofFn (fun j : Fin k => v (Fin.castSucc j)) ++ [x]) := by
      intro x
      rw [← S_7_2_completed_negative_weyl_vanishes_v1.ofFn_update_last v x]
      show F (List.ofFn (Function.update v (Fin.last k) x)) - 0 = _
      exact sub_zero _
    intro a b c d e
    simp only [hD]
    exact (hAt (k + 1)).bianchi _ a b c d e (by simp)
  have halg := S_7_2_completed_negative_weyl_vanishes_v1.jet_alg F Λ r (hAt r)
  have hcomp := S_7_2_completed_negative_weyl_vanishes_v1.minus_compat
    (FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ)
    (fun v => (halg v).1) (fun v => (halg v).2) hpJ hb
  have hrec : HighestSpinor.ofNegative (HighestCurvature.minusInput
      (FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ)) =
      HighestCurvature.minusArray
        (FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ) := by
    change HighestSpinor.ofInput ((TensorProduct.comm ℂ (symmetricForms ℂ r)
      (symmetricForms ℂ (r + 4))) ((TensorProduct.comm ℂ (symmetricForms ℂ r)
        (symmetricForms ℂ (r + 4))).symm (HighestSpinor.plusProjection
          (HighestCurvature.minusArray
            (FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ))))) = _
    rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection,
      HighestSpinor.average_eq hcomp]
  rw [hM r, S_7_2_completed_negative_weyl_vanishes_v1.ofNegative_zero] at hrec
  intro v A B C D
  have hv := congrFun (congrFun hrec (Sum.elim (fun i => (v i).2) ![A, B, C, D]))
    (fun i => (v i).1)
  exact hv.symm

theorem S_7_2_completed_negative_weyl_vanishes_v1 (h₁ : T_7_2_correction_chiral_span) :
    T_7_2_completed_negative_weyl_vanishes := by
  unfold T_7_2_completed_negative_weyl_vanishes
  intro U Λ hU r w A B C D
  have hAt : ∀ n, OrderedCurvature.AtOrder n Λ (FiniteCurvature.candidateRaw U Λ) := fun n =>
    (TensorCurvature.nativeAtOrder_iff_raw _ n Λ).mp
      ((ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ n).1 n le_rfl)
  have hM : ∀ n, HighestCurvature.minusInput (FiniteCurvature.atOrderJet n
      (FiniteCurvature.candidateRaw U Λ) - FiniteCurvature.scalarJet n Λ) = 0 := fun n =>
    (congrArg Prod.snd
      ((ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ n).2 n
        le_rfl)).trans (hU n)
  rw [← FiniteCurvature.atOrderJet_candidateRaw U Λ r]
  exact S_7_2_completed_negative_weyl_vanishes_v1.core h₁ _ Λ hAt hM r w A B C D

end ProjectiveTwistorEinsteinGerms.Cards
