module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Calculus of the ideal powers `I^n = k5LocIdeal S U n` of the coordinate ideal
`(x_i : i ∈ S)` on an open set `U ⊆ ℂ^d` (used for `𝓘_Q` with `S = {0,1,3}`, manuscript 752–758):
`I^0` is the ring of holomorphic functions; `I^{n+1} ⊆ I^n`; `I^n` is closed under sums and
differences; `I^m I^n ⊆ I^{m+n}`; the generators lie in `I^1`; elements of `I^{n+1}` vanish on
`{x_i = 0, i ∈ S}`; every partial derivative maps `I^{n+1}` into `I^n` and holomorphic functions
to holomorphic functions; a partial derivative in a direction outside `S` (tangential) maps
`I^n` into `I^n`; membership depends only on the values on `U`, restricts to open subsets, and
is local. -/
def T_5_ideal_calculus : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)), IsOpen U →
    (∀ h : (Fin d → ℂ) → ℂ, h ∈ k5LocIdeal S U 0 ↔ AnalyticOnNhd ℂ h U) ∧
    (∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), h ∈ k5LocIdeal S U (n + 1) → h ∈ k5LocIdeal S U n) ∧
    (∀ (n : ℕ) (h k : (Fin d → ℂ) → ℂ), h ∈ k5LocIdeal S U n → k ∈ k5LocIdeal S U n →
      h + k ∈ k5LocIdeal S U n ∧ h - k ∈ k5LocIdeal S U n) ∧
    (∀ (m n : ℕ) (h k : (Fin d → ℂ) → ℂ), h ∈ k5LocIdeal S U m → k ∈ k5LocIdeal S U n → h * k ∈ k5LocIdeal S U (m + n)) ∧
    (∀ i ∈ S, (fun x : Fin d → ℂ => x i) ∈ k5LocIdeal S U 1) ∧
    (∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), h ∈ k5LocIdeal S U (n + 1) → ∀ x ∈ U, (∀ i ∈ S, x i = 0) → h x = 0) ∧
    (∀ (h : (Fin d → ℂ) → ℂ) (j : Fin d), AnalyticOnNhd ℂ h U → AnalyticOnNhd ℂ (k5PD j h) U) ∧
    (∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ) (j : Fin d), h ∈ k5LocIdeal S U (n + 1) → k5PD j h ∈ k5LocIdeal S U n) ∧
    (∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ) (j : Fin d), j ∉ S → h ∈ k5LocIdeal S U n → k5PD j h ∈ k5LocIdeal S U n) ∧
    (∀ (n : ℕ) (h k : (Fin d → ℂ) → ℂ), h ∈ k5LocIdeal S U n → Set.EqOn h k U → k ∈ k5LocIdeal S U n) ∧
    (∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ) (U' : Set (Fin d → ℂ)), IsOpen U' → U' ⊆ U → h ∈ k5LocIdeal S U n →
      h ∈ k5LocIdeal S U' n) ∧
    (∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), (∀ x ∈ U, ∃ W : Set (Fin d → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      h ∈ k5LocIdeal S W n) → h ∈ k5LocIdeal S U n)

end ProjectiveTwistorEinsteinGerms.Cards
