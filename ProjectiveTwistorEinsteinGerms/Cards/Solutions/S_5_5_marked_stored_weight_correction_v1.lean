module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_stored_weight_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_weight_closed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries MarkedTrial

/-- Equality on the full marked directional readout identifies the two
homogeneous polynomials, including mixed spatial components. -/
theorem S_5_5_marked_stored_weight_correction_v1.identify_stored_weight {N : ℕ}
    (g : MarkedTrial.Metric N) (d : ℕ) (A : d5SymTF d)
    (h : ∀ i j v, MvPolynomial.eval v (A.val i j) =
      MvPolynomial.eval v (trialWeight d g i j)) : A.val = trialWeight d g := by
  funext i j
  exact MvPolynomial.funext (h i j)

/-- The exact symbol correction attached to a stored trial weight in the
original spinor frame. Its two readouts and its uniqueness follow even at
the constant weight, whose optical quotient is zero. -/
theorem S_5_5_marked_stored_weight_correction_v1.stored_weight_correction
    (weight_closed : T_5_5_marked_weight_closed)
    (C_5_symbol_correction : T_5_symbol_correction)
    {N : ℕ} (g : MarkedTrial.Metric N) (hd : IsUnit g.det)
    (hg : HasFlatResidue g) (L : MvPowerSeries Index (JetAlgebra N))
    (hE : ∀ a b, red N (trialRicci g a b) = L * red N (g a b)) (hB : SchoutenBianchi g)
    (d : ℕ) (A : d5SymTF ((d+2)-2))
    (hA : ∀ i j v, MvPolynomial.eval v (A.val i j) = MvPolynomial.eval v (trialWeight d g i j))
    (current prescribed : D5W (d+2)) :
    let a : D5Q (d+2) := Submodule.Quotient.mk A
    let Δ := -d5L (d+2) a + d5Iota (d+2) (prescribed-current)
    d5SymbolD (d+2) a = 0 ∧ a + d5Obstruction (d+2) Δ = 0 ∧
      current + d5Record (d+2) Δ = prescribed ∧
      ∀ c, a + d5Obstruction (d+2) c = 0 → current + d5Record (d+2) c = prescribed → c = Δ := by
  dsimp only
  obtain ⟨_, hD, _, _, _, _, _, _, _, low, _, _, _, _, _, _, correct, _⟩ :=
    C_5_symbol_correction (d+2) (by omega)
  have hker : d5SymbolD (d+2) (Submodule.Quotient.mk A) = 0 := by
    cases d with
    | zero => exact low (by decide) _
    | succ n =>
      apply Subtype.ext
      rw [hD, identify_stored_weight g (n+1) A hA, weight_closed g hd hg L hE hB n]
      rfl
  obtain ⟨ho, hp, hu⟩ := correct (Submodule.Quotient.mk A) hker (prescribed-current)
  refine ⟨hker, ?_, ?_, ?_⟩
  · rw [ho]; exact add_neg_cancel _
  · rw [hp]; abel
  · intro c hc hr
    apply hu
    · calc
        d5Obstruction (d+2) c = -(Submodule.Quotient.mk A) +
            ((Submodule.Quotient.mk A) + d5Obstruction (d+2) c) := by abel
        _ = _ := by rw [hc, add_zero]
    · calc
        d5Record (d+2) c = (current + d5Record (d+2) c) - current := by abel
        _ = _ := by rw [hr]

/-- Proof: by polynomial extensionality the stored symbol is the trial weight, whose divergence
is closed (constant weight: the low-degree case); the fixed symbol inverse of Theorem 5.5
then gives the correction, both readouts and uniqueness. -/
theorem S_5_5_marked_stored_weight_correction_v1 (h₁ : T_5_5_marked_weight_closed)
    (h₂ : T_5_symbol_correction) : T_5_5_marked_stored_weight_correction := by
  unfold T_5_5_marked_stored_weight_correction
  exact S_5_5_marked_stored_weight_correction_v1.stored_weight_correction h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
