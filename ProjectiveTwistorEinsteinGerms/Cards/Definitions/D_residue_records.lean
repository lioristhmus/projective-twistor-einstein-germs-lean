module

public import ProjectiveTwistorEinsteinGerms.Spinor.FreeInputs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

/-!
# Theorem 3.1: free records `U_r^±`, components, evaluation norm, encoders

`W_r^+ = Sym^{r+4} S^* ⊗ Sym^r S'^*` and `W_r^- = Sym^r S^* ⊗ Sym^{r+4} S'^*` are the
existing tensor-product spaces `Spinor.FreePlus ℂ r` and `Spinor.FreeMinus ℂ r`.
The component `U_{r;a,j}` is `Spinor.mixedComponent` at `(a, j)`, where `a` (resp. `j`)
counts the slots equal to one in the unprimed (resp. primed) factor; it is set to zero
outside `a ≤ deg₁`, `j ≤ deg₂`. The evaluation norm is the supremum of
`|U(ξ^{deg₁}, π^{deg₂})|` over the closed Hermitian unit balls `|ξ|, |π| ≤ 1` of `ℂ²`.
The encoders `F₂[U⁺]`, `F₋₆[U⁻]` are the normal series of weights `2` and `-6` with
coefficients `U⁺_{r;a,j}/((r+4-a)! a!)` at fiber degree `n = r + 4` and
`U⁻_{r;a,j}/((r-a)! a!)` at fiber degree `n = r`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `U⁺_{r;a,j}` for `U ∈ W_r^+`, zero unless `a ≤ r + 4` and `j ≤ r`. -/
def residuePlusComp (r : ℕ) (U : Spinor.FreePlus ℂ r) (a j : ℕ) : ℂ :=
  if h : a ≤ r + 4 ∧ j ≤ r then
    Spinor.mixedComponent ℂ (r + 4) r ⟨a, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩ U
  else 0

/-- `U⁻_{r;a,j}` for `U ∈ W_r^-`, zero unless `a ≤ r` and `j ≤ r + 4`. -/
def residueMinusComp (r : ℕ) (U : Spinor.FreeMinus ℂ r) (a j : ℕ) : ℂ :=
  if h : a ≤ r ∧ j ≤ r + 4 then
    Spinor.mixedComponent ℂ r (r + 4) ⟨a, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩ U
  else 0

/-- The closed Hermitian unit ball `|ξ⁰|² + |ξ¹|² ≤ 1` of a spin space. -/
def ResidueUnitBall (ξ : Spinor.Space ℂ) : Prop := ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ 1

/-- `‖U⁺‖_ev = sup_{|ξ|,|π| ≤ 1} |U⁺(ξ^{r+4}, π^r)|`. -/
def residueEvNormPlus (r : ℕ) (U : Spinor.FreePlus ℂ r) : ℝ :=
  ⨆ p : {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2},
    ‖Spinor.mixedEvaluation ℂ (r + 4) r p.1.1 p.1.2 U‖

/-- `‖U⁻‖_ev = sup_{|ξ|,|π| ≤ 1} |U⁻(ξ^r, π^{r+4})|` (spin factors exchanged). -/
def residueEvNormMinus (r : ℕ) (U : Spinor.FreeMinus ℂ r) : ℝ :=
  ⨆ p : {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2},
    ‖Spinor.mixedEvaluation ℂ r (r + 4) p.1.1 p.1.2 U‖

/-- A complete positive list with the factorial bound `‖U_r⁺‖_ev ≤ C r! R₀^{-r}`. -/
def ResidueFactorialPlus (U : (r : ℕ) → Spinor.FreePlus ℂ r) : Prop :=
  ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
    ∀ r : ℕ, residueEvNormPlus r (U r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹

/-- A complete negative list with the factorial bound `‖U_r⁻‖_ev ≤ C r! R₀^{-r}`. -/
def ResidueFactorialMinus (U : (r : ℕ) → Spinor.FreeMinus ℂ r) : Prop :=
  ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
    ∀ r : ℕ, residueEvNormMinus r (U r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹

/-- Coefficients of `F₂[U⁺]`: at `n = r + 4`, `U⁺_{r;a,j} / ((r+4-a)! a!)`; zero for `n < 4`. -/
def residuePlusArray (U : (r : ℕ) → Spinor.FreePlus ℂ r) : ℕ → ℕ → ℕ → ℂ :=
  fun n a j =>
    if 4 ≤ n then
      residuePlusComp (n - 4) (U (n - 4)) a j /
        (((Nat.factorial (n - a) * Nat.factorial a : ℕ)) : ℂ)
    else 0

/-- Coefficients of `F₋₆[U⁻]`: at `n = r`, `U⁻_{r;a,j} / ((r-a)! a!)`. -/
def residueMinusArray (U : (r : ℕ) → Spinor.FreeMinus ℂ r) : ℕ → ℕ → ℕ → ℂ :=
  fun n a j =>
    residueMinusComp n (U n) a j / (((Nat.factorial (n - a) * Nat.factorial a : ℕ)) : ℂ)

/-- The encoder `F₂[U⁺] = Σ U⁺_{r;a,j}/((r+4-a)! a!) (w⁰)^{r+4-a} (w¹)^a ζ^{-j-1}`. -/
def residueEncoderPlus (U : (r : ℕ) → Spinor.FreePlus ℂ r) : CechPt → ℂ :=
  cechNormalSeries 2 (residuePlusArray U)

/-- The encoder `F₋₆[U⁻] = Σ U⁻_{r;a,j}/((r-a)! a!) (w⁰)^{r-a} (w¹)^a ζ^{-j-1}`. -/
def residueEncoderMinus (U : (r : ℕ) → Spinor.FreeMinus ℂ r) : CechPt → ℂ :=
  cechNormalSeries (-6) (residueMinusArray U)

end ProjectiveTwistorEinsteinGerms.Cards
