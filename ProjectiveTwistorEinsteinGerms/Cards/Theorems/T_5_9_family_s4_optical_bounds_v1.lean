module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Block I-A Card A5b: Uniform-in-Parameter Optical Weight Growth Bounds (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Upgrades the pointwise `fixedOpticalWeight` growth bound of `T_5_ft13_vacuum_growth_v1` to a
parameter-uniform estimate over `V' ⊆ a.base`: given uniform-in-`p` potential growth constants
`(L_pot, J_pot)` and uniform-in-`p` trial free-record factorial constants `(H_rec, D_rec)` on
`V'`, returns parameter-independent constants `M_opt, B_opt ≥ 0` bounding
`‖fixedOpticalWeight n a p (C p) P 3 m i j w‖ ≤ M_opt * B_opt ^ m` for every `p ∈ V'`, `m`,
`i`, `j`, and `w ∈ sec5TubeOverlap δ r j i`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Metric Set Amplitude
open scoped NNReal

def T_5_9_family_s4_optical_bounds_v1 : Prop :=
  ∀ {k : ℕ} (n : ℕ) (a : GenerationInput k) (P : GenerationPresentation)
    (V' : Set (GenerationParam k)) (C : GenerationParam k → GenerationStage (n + 1))
    (δ r L_pot J_pot H_rec D_rec : ℝ),
    IsGenerationInput a → V' ⊆ a.base →
    0 < δ → 1 < r → r < (3 : ℝ) →
    0 ≤ L_pot → 0 ≤ J_pot → 0 ≤ H_rec → 0 ≤ D_rec →
    (∀ p ∈ V', ∀ m : ℕ, ∃ h : d5SymTF (m + 2),
      d5Obstruction (m + 2) (Submodule.Quotient.mk h) = (C p).opticalClass (m + 2) ∧
      ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
        ‖MvPolynomial.eval x (h.1 i j)‖ ≤ L_pot * J_pot ^ m) →
    (∀ p ∈ V', ∀ m i j : ℕ,
      ‖residuePlusComp m ((C p).trialRecord (m + 2)).1 i j‖ ≤ (m.factorial : ℝ) * H_rec * D_rec ^ m ∧
      ‖residueMinusComp m ((C p).trialRecord (m + 2)).2 i j‖ ≤ (m.factorial : ℝ) * H_rec * D_rec ^ m) →
    ∃ M_opt B_opt : ℝ, 0 ≤ M_opt ∧ 0 ≤ B_opt ∧
      ∀ p ∈ V', ∀ m i j, ∀ w ∈ sec5TubeOverlap δ r j i,
        ‖fixedOpticalWeight n a p (C p) P 3 m i j w‖ ≤ M_opt * B_opt ^ m

end ProjectiveTwistorEinsteinGerms.Cards

end
