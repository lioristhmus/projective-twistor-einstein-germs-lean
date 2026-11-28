module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_curv_deriv
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- `Σ_w G(w) x^{w_1} ⋯ x^{w_r}`. -/
def S_5_poly_curv_deriv_v1.cp (r : ℕ) (G : (Fin r → Index) → ℂ) : D5Poly :=
  ∑ w : Fin r → Index, G w • ∏ i, (X (w i) : D5Poly)

theorem S_5_poly_curv_deriv_v1.expand (r : ℕ) (G : (Fin (r + 1) → Index) → ℂ) :
    S_5_poly_curv_deriv_v1.cp (r + 1) G =
      ∑ a, (X a : D5Poly) * S_5_poly_curv_deriv_v1.cp r (fun u => G (Fin.cons a u)) := by
  unfold S_5_poly_curv_deriv_v1.cp
  have hc : ∀ (x : Index) (y : Fin r → Index),
      (Fin.consEquiv fun _ : Fin (r + 1) => Index) (x, y) = (Fin.cons x y : Fin (r + 1) → Index) :=
    fun _ _ => rfl
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => Index).sum_comp, Fintype.sum_prod_type]
  simp only [hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact (mul_smul_comm _ _ _).symm

theorem S_5_poly_curv_deriv_v1.cp_zero (H : (Fin 0 → Index) → ℂ) (v : Fin 0 → Index) :
    S_5_poly_curv_deriv_v1.cp 0 H = H v • (1 : D5Poly) := by
  unfold S_5_poly_curv_deriv_v1.cp
  rw [Fintype.sum_eq_single v (fun w hw => absurd (Subsingleton.elim w v) hw),
    Fin.prod_univ_zero]

theorem S_5_poly_curv_deriv_v1.cp_zero_pd (H : (Fin 0 → Index) → ℂ) (a : Index) :
    pderiv a (S_5_poly_curv_deriv_v1.cp 0 H) = 0 := by
  rw [S_5_poly_curv_deriv_v1.cp_zero H Fin.elim0, Derivation.map_smul,
    Derivation.map_one_eq_zero, smul_zero]

theorem S_5_poly_curv_deriv_v1.step (r : ℕ) (G : (Fin (r + 1) → Index) → ℂ) (a : Index) :
    pderiv a (S_5_poly_curv_deriv_v1.cp (r + 1) G) =
      S_5_poly_curv_deriv_v1.cp r (fun u => G (Fin.cons a u)) +
        ∑ a', (X a' : D5Poly) *
          pderiv a (S_5_poly_curv_deriv_v1.cp r (fun u => G (Fin.cons a' u))) := by
  rw [S_5_poly_curv_deriv_v1.expand, map_sum]
  simp only [pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_curv_deriv_v1.lift {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Index)
    (u : Fin n → Index) :
    (Fin.cons a (u ∘ σ) : Fin (n + 1) → Index) =
      (Fin.cons a u : Fin (n + 1) → Index) ∘ (Equiv.Perm.decomposeFin.symm (0, σ)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp [Equiv.swap_self]

theorem S_5_poly_curv_deriv_v1.cons_symm {n : ℕ} (G : (Fin (n + 1) → Index) → ℂ)
    (hG : ∀ (σ : Equiv.Perm (Fin (n + 1))) w, G (w ∘ σ) = G w) (a : Index) :
    ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → Index), G (Fin.cons a (u ∘ σ)) = G (Fin.cons a u) := by
  intro σ u
  rw [S_5_poly_curv_deriv_v1.lift σ a u]
  exact hG _ _

theorem S_5_poly_curv_deriv_v1.swap01 {n : ℕ} (a a' : Index) (u : Fin n → Index) :
    (Fin.cons a' (Fin.cons a u : Fin (n + 1) → Index) : Fin (n + 1 + 1) → Index) ∘
        Equiv.swap 0 (Fin.succ 0) =
      (Fin.cons a (Fin.cons a' u : Fin (n + 1) → Index) : Fin (n + 1 + 1) → Index) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
  · intro j
    refine Fin.cases ?_ ?_ j
    · rw [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ,
        Fin.cons_zero]
    · intro k
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
      simp only [Fin.cons_succ]

theorem S_5_poly_curv_deriv_v1.deriv (r : ℕ) :
    ∀ (G : (Fin (r + 1) → Index) → ℂ), (∀ (σ : Equiv.Perm (Fin (r + 1))) w, G (w ∘ σ) = G w) →
      ∀ a, pderiv a (S_5_poly_curv_deriv_v1.cp (r + 1) G) =
        ((r : ℂ) + 1) • S_5_poly_curv_deriv_v1.cp r (fun u => G (Fin.cons a u)) := by
  induction r with
  | zero =>
    intro G _ a
    rw [S_5_poly_curv_deriv_v1.step]
    simp only [S_5_poly_curv_deriv_v1.cp_zero_pd, mul_zero, Finset.sum_const_zero, add_zero,
      Nat.cast_zero, zero_add, one_smul]
  | succ r ih =>
    intro G hG a
    rw [S_5_poly_curv_deriv_v1.step]
    have e : ∀ a', pderiv a (S_5_poly_curv_deriv_v1.cp (r + 1) (fun u => G (Fin.cons a' u))) =
        ((r : ℂ) + 1) •
          S_5_poly_curv_deriv_v1.cp r (fun u => G (Fin.cons a (Fin.cons a' u))) := by
      intro a'
      have hf : (fun u : Fin r → Index => G (Fin.cons a' (Fin.cons a u))) =
          (fun u => G (Fin.cons a (Fin.cons a' u))) := by
        funext u
        have h := hG (Equiv.swap 0 (Fin.succ 0)) (Fin.cons a' (Fin.cons a u))
        rw [S_5_poly_curv_deriv_v1.swap01] at h
        exact h.symm
      refine (ih (fun u => G (Fin.cons a' u)) (S_5_poly_curv_deriv_v1.cons_symm G hG a')
        a).trans ?_
      exact congrArg (fun F => ((r : ℂ) + 1) • S_5_poly_curv_deriv_v1.cp r F) hf
    have hx : ∑ a', (X a' : D5Poly) *
        S_5_poly_curv_deriv_v1.cp r (fun u => G (Fin.cons a (Fin.cons a' u))) =
          S_5_poly_curv_deriv_v1.cp (r + 1) (fun u => G (Fin.cons a u)) :=
      (S_5_poly_curv_deriv_v1.expand r (fun w => G (Fin.cons a w))).symm
    simp only [e, mul_smul_comm, ← Finset.smul_sum, hx]
    push_cast
    module

theorem S_5_poly_curv_deriv_v1 : T_5_poly_curv_deriv := by
  intro s J hJ e a b c d
  have hG : ∀ (σ : Equiv.Perm (Fin (s + 1))) w, J (w ∘ σ) a b c d = J w a b c d :=
    fun σ w => by rw [hJ σ w]
  show pderiv e ((((s + 1).factorial : ℂ))⁻¹ •
      S_5_poly_curv_deriv_v1.cp (s + 1) (fun w => J w a b c d)) =
    ((s.factorial : ℂ))⁻¹ • S_5_poly_curv_deriv_v1.cp s (fun u => J (Fin.cons e u) a b c d)
  rw [Derivation.map_smul, S_5_poly_curv_deriv_v1.deriv s (fun w => J w a b c d) hG e,
    smul_smul]
  congr 1
  have h1 : ((s : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero s
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_assoc,
    mul_comm ((s.factorial : ℂ))⁻¹ ((s : ℂ) + 1), ← mul_assoc, inv_mul_cancel₀ h1, one_mul]

end ProjectiveTwistorEinsteinGerms.Cards
