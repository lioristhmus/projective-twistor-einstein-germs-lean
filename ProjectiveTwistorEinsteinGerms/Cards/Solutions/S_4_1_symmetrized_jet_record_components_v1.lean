module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_symmetrized_jet_record_components
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_1_symmetrized_jet_record_components_v1.swap3 {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem S_4_1_symmetrized_jet_record_components_v1.average_le {r : ℕ} (T : HighestSpinor.Array r)
    (M : ℝ)
    (h : ∀ u p, ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
      T (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ)‖ ≤ M)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    ‖HighestSpinor.average T u p‖ ≤ M := by
  have hκ : ∀ κ : Equiv.Perm (Fin r),
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ) =
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T (u ∘ ⇑σ) (p ∘ ⇑τ) := by
    intro κ
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.sumCongr κ (Equiv.refl (Fin 4)))) _ _
      (fun σ => ?_)
    exact Fintype.sum_equiv (Equiv.mulRight κ) _ _ (fun τ => rfl)
  have hf : ((Nat.factorial r : ℂ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  have hsum : ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T (u ∘ ⇑σ) (p ∘ ⇑τ) =
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
          T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ) := by
    simp only [← Finset.mul_sum]
    rw [swap3]
    simp only [hκ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  have hA : (0 : ℝ) < Nat.factorial (r + 4) := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos _
  have hbound : ‖∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
          T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ)‖ ≤
      (Nat.factorial (r + 4) : ℝ) * ((Nat.factorial r : ℝ) * M) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => h _ _)).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul]
  simp only [HighestSpinor.average]
  rw [hsum, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc (Nat.factorial (r + 4) : ℝ), ← mul_assoc,
    inv_mul_cancel₀ (mul_pos hA hB).ne', one_mul]

theorem S_4_1_symmetrized_jet_record_components_v1.readPlus_eq (C : OrderZeroCurvature.Tensor)
    (a b c d : SpinIndex) :
    OrderZeroCurvature.readPlus C a b c d = -(1 / 4 : ℂ) *
      (C (a, 0) (b, 1) (c, 0) (d, 1) - C (a, 0) (b, 1) (c, 1) (d, 0) -
        C (a, 1) (b, 0) (c, 0) (d, 1) + C (a, 1) (b, 0) (c, 1) (d, 0)) := by
  simp +decide only [OrderZeroCurvature.readPlus, Fin.sum_univ_two, epsilonUpper,
    epsilonLower, ↓reduceIte]
  ring

theorem S_4_1_symmetrized_jet_record_components_v1.readMinus_eq (C : OrderZeroCurvature.Tensor)
    (a b c d : SpinIndex) :
    OrderZeroCurvature.readMinus C a b c d = -(1 / 4 : ℂ) *
      (C (0, a) (1, b) (0, c) (1, d) - C (0, a) (1, b) (1, c) (0, d) -
        C (1, a) (0, b) (0, c) (1, d) + C (1, a) (0, b) (1, c) (0, d)) := by
  simp +decide only [OrderZeroCurvature.readMinus, Fin.sum_univ_two, epsilonUpper,
    epsilonLower, ↓reduceIte]
  ring

theorem S_4_1_symmetrized_jet_record_components_v1.lin4 {ι : Type*} (s : Finset ι) (c : ℂ)
    (A B C D : ι → ℂ) :
    c * ∑ κ ∈ s, -(1 / 4 : ℂ) * (A κ - B κ - C κ + D κ) =
      -(1 / 4 : ℂ) * (c * ∑ κ ∈ s, A κ - c * ∑ κ ∈ s, B κ - c * ∑ κ ∈ s, C κ +
        c * ∑ κ ∈ s, D κ) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

theorem S_4_1_symmetrized_jet_record_components_v1.four (x y z t : ℂ) (M : ℝ) (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) (ht : ‖t‖ ≤ M) : ‖-(1 / 4 : ℂ) * (x - y - z + t)‖ ≤ M := by
  have h1 := norm_sub_le x y
  have h2 := norm_sub_le (x - y) z
  have h3 := norm_add_le (x - y - z) t
  rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  linarith

theorem S_4_1_symmetrized_jet_record_components_v1.plus_le {r : ℕ} (J : HighestCurvature.Jet r)
    (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M)
    (a j : ℕ) : ‖residuePlusComp r (HighestCurvature.plusInput J) a j‖ ≤ M := by
  unfold residuePlusComp
  split_ifs with h
  · simp only [HighestCurvature.plusInput, HighestSpinor.plusProjection, HighestSpinor.inputOf,
      Spinor.mixedComponent_inverse, HighestSpinor.record]
    apply average_le
    intro u p
    have e : ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
        HighestCurvature.plusArray J (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ) =
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), -(1 / 4 : ℂ) *
          (J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 0) (u (Sum.inr 1), 1)
              (u (Sum.inr 2), 0) (u (Sum.inr 3), 1) -
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 0) (u (Sum.inr 1), 1)
              (u (Sum.inr 2), 1) (u (Sum.inr 3), 0) -
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 1) (u (Sum.inr 1), 0)
              (u (Sum.inr 2), 0) (u (Sum.inr 3), 1) +
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 1) (u (Sum.inr 1), 0)
              (u (Sum.inr 2), 1) (u (Sum.inr 3), 0)) := by
      simp only [HighestCurvature.plusArray, readPlus_eq, Function.comp_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    rw [e, lin4]
    exact four _ _ _ _ M (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
      (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _) (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
      (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
  · simpa using hM

theorem S_4_1_symmetrized_jet_record_components_v1.minus_le {r : ℕ} (J : HighestCurvature.Jet r)
    (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M)
    (a j : ℕ) : ‖residueMinusComp r (HighestCurvature.minusInput J) a j‖ ≤ M := by
  unfold residueMinusComp
  split_ifs with h
  · simp only [HighestCurvature.minusInput, HighestSpinor.minusProjection,
      TensorProduct.comm_symm, Spinor.mixedComponent_comm, HighestSpinor.plusProjection,
      HighestSpinor.inputOf, Spinor.mixedComponent_inverse, HighestSpinor.record]
    apply average_le
    intro u p
    have e : ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
        HighestCurvature.minusArray J (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ) =
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), -(1 / 4 : ℂ) *
          (J (fun i => (p (κ i), u (Sum.inl (κ i)))) (0, u (Sum.inr 0)) (1, u (Sum.inr 1))
              (0, u (Sum.inr 2)) (1, u (Sum.inr 3)) -
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (0, u (Sum.inr 0)) (1, u (Sum.inr 1))
              (1, u (Sum.inr 2)) (0, u (Sum.inr 3)) -
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (1, u (Sum.inr 0)) (0, u (Sum.inr 1))
              (0, u (Sum.inr 2)) (1, u (Sum.inr 3)) +
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (1, u (Sum.inr 0)) (0, u (Sum.inr 1))
              (1, u (Sum.inr 2)) (0, u (Sum.inr 3))) := by
      simp only [HighestCurvature.minusArray, readMinus_eq, Function.comp_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    rw [e, lin4]
    exact four _ _ _ _ M (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
      (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _) (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
      (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
  · simpa using hM

theorem S_4_1_symmetrized_jet_record_components_v1.main {r : ℕ} (J : HighestCurvature.Jet r) (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M) :
    (∀ a j : ℕ, ‖residuePlusComp r (HighestCurvature.plusInput J) a j‖ ≤ M) ∧
      ∀ a j : ℕ, ‖residueMinusComp r (HighestCurvature.minusInput J) a j‖ ≤ M :=
  ⟨plus_le J M hM hJ, minus_le J M hM hJ⟩

theorem S_4_1_symmetrized_jet_record_components_v1 : T_4_1_symmetrized_jet_record_components :=
  @S_4_1_symmetrized_jet_record_components_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
