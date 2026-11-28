module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_ev_norm_pointwise

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Expansion of a multilinear form on the diagonal over all slot assignments. -/
theorem S_3_1_residue_ev_norm_pointwise_v1.diag_expand (n : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin n => Spinor.Space ℂ) ℂ) (ξ : Spinor.Space ℂ) :
    f (fun _ => ξ) =
      ∑ s : Fin n → Fin 2, (∏ i, ξ (s i)) * f (fun i => Pi.single (M := fun _ ↦ ℂ) (s i) 1) := by
  calc f (fun _ => ξ) = f (fun _ => ∑ k, ξ k • Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ)) := by
        rw [← pi_eq_sum_univ' ξ]
    _ = ∑ s : Fin n → Fin 2, f (fun i => ξ (s i) • Pi.single (M := fun _ ↦ ℂ) (s i) (1 : ℂ)) :=
        f.map_sum (fun _ k => ξ k • Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ))
    _ = _ := Finset.sum_congr rfl (fun s _ => by rw [f.map_smul_univ, smul_eq_mul])

/-- On the coordinate unit box the diagonal value is bounded by a constant. -/
theorem S_3_1_residue_ev_norm_pointwise_v1.diag_bound (n : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin n => Spinor.Space ℂ) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Spinor.Space ℂ, (∀ i, ‖ξ i‖ ≤ 1) → ‖f (fun _ => ξ)‖ ≤ C := by
  refine ⟨∑ s : Fin n → Fin 2, ‖f (fun i => Pi.single (M := fun _ ↦ ℂ) (s i) 1)‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun ξ hξ => ?_⟩
  rw [S_3_1_residue_ev_norm_pointwise_v1.diag_expand n f ξ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
  rw [norm_mul, norm_prod]
  have hp : ∏ i, ‖ξ (s i)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hξ (s i))
  calc (∏ i, ‖ξ (s i)‖) * ‖f (fun i => Pi.single (M := fun _ ↦ ℂ) (s i) 1)‖
      ≤ 1 * ‖f (fun i => Pi.single (M := fun _ ↦ ℂ) (s i) 1)‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = ‖f (fun i => Pi.single (M := fun _ ↦ ℂ) (s i) 1)‖ := one_mul _

/-- The mixed evaluation of a fixed tensor is bounded on the coordinate unit box. -/
theorem S_3_1_residue_ev_norm_pointwise_v1.eval_bound (n m : ℕ)
    (U : Spinor.MixedInput ℂ n m) :
    ∃ C : ℝ, ∀ ξ π : Spinor.Space ℂ, (∀ i, ‖ξ i‖ ≤ 1) → (∀ i, ‖π i‖ ≤ 1) →
      ‖Spinor.mixedEvaluation ℂ n m ξ π U‖ ≤ C := by
  induction U using TensorProduct.inductionOn with
  | tmul ψ φ =>
    obtain ⟨C₁, hC₁, h₁⟩ := S_3_1_residue_ev_norm_pointwise_v1.diag_bound n ψ.val
    obtain ⟨C₂, _, h₂⟩ := S_3_1_residue_ev_norm_pointwise_v1.diag_bound m φ.val
    refine ⟨C₁ * C₂, fun ξ π hξ hπ => ?_⟩
    rw [Spinor.mixedEvaluation_tmul, norm_mul]
    exact mul_le_mul (h₁ ξ hξ) (h₂ π hπ) (norm_nonneg _) hC₁
  | add x y hx hy =>
    obtain ⟨C₁, h₁⟩ := hx
    obtain ⟨C₂, h₂⟩ := hy
    refine ⟨C₁ + C₂, fun ξ π hξ hπ => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (h₁ ξ π hξ hπ) (h₂ ξ π hξ hπ))

theorem S_3_1_residue_ev_norm_pointwise_v1.ball_coord (ξ : Spinor.Space ℂ)
    (h : ResidueUnitBall ξ) : ∀ i, ‖ξ i‖ ≤ 1 := by
  have h' : ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ 1 := h
  have h0 : ‖ξ 0‖ ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) h'
  have h1 : ‖ξ 1‖ ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_left (sq_nonneg _)) h'
  exact Fin.forall_fin_two.mpr ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h0,
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1⟩

theorem S_3_1_residue_ev_norm_pointwise_v1.generic (n m : ℕ) (U : Spinor.MixedInput ℂ n m)
    (K : ℝ) :
    (⨆ p : {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2},
        ‖Spinor.mixedEvaluation ℂ n m p.1.1 p.1.2 U‖) ≤ K ↔
      ∀ ξ π : Spinor.Space ℂ, ResidueUnitBall ξ → ResidueUnitBall π →
        ‖Spinor.mixedEvaluation ℂ n m ξ π U‖ ≤ K := by
  have h0 : ResidueUnitBall (0 : Spinor.Space ℂ) := by
    show ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ 1
    norm_num
  have : Nonempty
      {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2} :=
    ⟨⟨(0, 0), h0, h0⟩⟩
  obtain ⟨C, hC⟩ := S_3_1_residue_ev_norm_pointwise_v1.eval_bound n m U
  have hbdd : BddAbove (Set.range (fun p :
      {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2} =>
        ‖Spinor.mixedEvaluation ℂ n m p.1.1 p.1.2 U‖)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hC p.1.1 p.1.2 (S_3_1_residue_ev_norm_pointwise_v1.ball_coord _ p.2.1)
      (S_3_1_residue_ev_norm_pointwise_v1.ball_coord _ p.2.2)
  constructor
  · intro h ξ π hξ hπ
    exact (le_ciSup hbdd ⟨(ξ, π), hξ, hπ⟩).trans h
  · intro h
    exact ciSup_le (fun p => h p.1.1 p.1.2 p.2.1 p.2.2)

theorem S_3_1_residue_ev_norm_pointwise_v1 : T_3_1_residue_ev_norm_pointwise := by
  unfold T_3_1_residue_ev_norm_pointwise
  exact ⟨fun r U K => S_3_1_residue_ev_norm_pointwise_v1.generic (r + 4) r U K,
    fun r U K => S_3_1_residue_ev_norm_pointwise_v1.generic r (r + 4) U K⟩

end ProjectiveTwistorEinsteinGerms.Cards
