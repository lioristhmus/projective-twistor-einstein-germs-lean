module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

/-!
# Appendix E Theorem E.1 (Stage 4): §E.5 Filtration, Holomorphic Parameter Families,
# Finite-Jet Compatibility, and Flat Minkowski Model

This file defines:
* `e1SpatialVanishes` and `e1FieldVanishes`: vanishing to spatial order `n` at `x = 0` (`m^n`);
* `e1LineNormalVanishesOn`: vanishing to line-normal order `n` along the central line `ℓ_0`
  (`I_ℓ^n`, i.e., `O((max ‖z 0‖ ‖z 1‖)^n)` uniformly on compact subsets of the fiber direction);
* `e1OverlapAnnulus`: open overlap annulus box `{z | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ r₁ < ‖z 2‖ ∧ ‖z 2‖ < r₂}`;
* `IsHoloShortLeafFamily`: a jointly holomorphic family of marked normal Einstein backgrounds and
  §E.2 short-leaf quotient data parameterized by an open subset `W` of a finite-dimensional complex
  normed space `P`, with parameter-dependent fiber domains `(U p, O p)` containing fixed
  `p`-independent inner open domains `(U_in, O_in)` on which `(φ, H, Γ)` are jointly analytic
  (avoiding Cartan–Liouville biholomorphism rigidity of fixed domains);
* Explicit flat Minkowski model (`e1FlatMetric`, `e1FlatFrame`, `e1FlatU`, `e1FlatO`, `e1FlatPhi`,
  `e1FlatH`, `e1FlatGamma`) demonstrating non-vacuity of `IsMarkedNormalEinsteinOn`,
  `IsRadialFrameOn`, `IsE2ShortLeafData`, and `IsHoloShortLeafFamily`, and exact coincidence of
  `e1CurvedContour2Chart` with `residueFlatContourMinus`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- Spatial vanishing to order `n` at `x = 0`: `‖f x‖ ≤ C * ‖x‖ ^ n` on some ball `ball 0 r_v`
(`f ∈ m^n`). -/
def e1SpatialVanishes (n : ℕ) (f : Point → ℂ) : Prop :=
  ∃ (C r_v : ℝ), 0 < r_v ∧ ∀ x ∈ ball (0 : Point) r_v, ‖f x‖ ≤ C * ‖x‖ ^ n

/-- A 4-spinor field `ψ` vanishes to spatial order `n` at `x = 0` when every spinor component
lies in `m^n`. -/
def e1FieldVanishes (n : ℕ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) : Prop :=
  ∀ B : Fin 4 → SpinIndex, e1SpatialVanishes n (fun x => ψ x B)

/-- Line-normal vanishing to order `n` along the central line `ℓ_0` over fiber directions `S ⊆ ℂ`:
on every compact `K ⊆ S`, `‖f z‖ ≤ C * (max ‖z 0‖ ‖z 1‖)^n` for `‖z 0‖, ‖z 1‖ < δ` and `z 2 ∈ K`
(`f ∈ I_ℓ^n`). -/
def e1LineNormalVanishesOn (n : ℕ) (S : Set ℂ) (f : (Fin 3 → ℂ) → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ S →
    ∃ (C δ : ℝ), 0 < δ ∧
      ∀ z : Fin 3 → ℂ, ‖z 0‖ < δ → ‖z 1‖ < δ → z 2 ∈ K →
        ‖f z‖ ≤ C * (max ‖z 0‖ ‖z 1‖) ^ n

/-- Open overlap annulus box `{z | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ r₁ < ‖z 2‖ ∧ ‖z 2‖ < r₂}` in
quotient coordinates `Fin 3 → ℂ`. -/
def e1OverlapAnnulus (δ r₁ r₂ : ℝ) : Set (Fin 3 → ℂ) :=
  {z : Fin 3 → ℂ | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ r₁ < ‖z 2‖ ∧ ‖z 2‖ < r₂}

/-- Jointly holomorphic family of marked normal Einstein backgrounds and §E.2 short-leaf quotient
data parameterized by an open set `W ⊆ P`. Each fiber `p ∈ W` carries its own atlas domains
`(U p, O p)` (eliminating Cartan–Liouville rigidity of fixed domains), while fixed `p`-independent
inner open domains `(U_in, O_in)` lie inside `(U p, O p false true)` with `φ p false true` mapping
`O_in` into `U_in true` and containing the central-line disks and overlap annulus `(4/5, 5/4)`. -/
def IsHoloShortLeafFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P]
    (W : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ) : Prop :=
  IsOpen W ∧ W.Nonempty ∧ R₀ ≤ ρ ∧
  (∀ a : Bool, IsOpen (U_in a)) ∧ IsOpen O_in ∧
  (∀ p ∈ W,
    IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧
    IsRadialFrameOn (g p) ρ (E p) ∧
    IsE2ShortLeafData (g p) (E p) R₀ r ε (U p) (O p) (φ p) (H p) (Γ p) ∧
    (∀ a : Bool, U_in a ⊆ U p a) ∧
    O_in ⊆ O p false true ∧
    (∀ z ∈ O_in, φ p false true z ∈ U_in true) ∧
    (∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
      H p false (x, ζ) ∈ O_in ∧ H p false (x, ζ) ∈ U_in false)) ∧
  (∀ a : Bool, ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ), (![0, 0, ζ] : Fin 3 → ℂ) ∈ U_in a) ∧
  (∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 → (![0, 0, ζ] : Fin 3 → ℂ) ∈ O_in) ∧
  (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) ∧
  (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) ∧
  AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 false true q.2) (W ×ˢ O_in) ∧
  (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
    (W ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2))) ∧
  (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
    (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)))

/-- Flat Minkowski metric field `g(x) ≡ η`. -/
def e1FlatMetric : MetricField := fun _ => FixedTangent.metric

/-- Flat identity frame field `E(x) ≡ 1`. -/
def e1FlatFrame : Point → Matrix Index Index ℂ := fun _ => 1

/-- Flat two-chart quotient chart domains `{z | ‖z 0‖ < 1/2, ‖z 1‖ < 1/2, ‖z 2‖ < 2}`. -/
def e1FlatU : Bool → Set (Fin 3 → ℂ) :=
  fun _ => e1QuotientBox (1 / 2 : ℝ) 2

/-- Flat two-chart quotient transition `φ_ab(z) = (z 0 / z 2, z 1 / z 2, (z 2)⁻¹)` for `a ≠ b`. -/
def e1FlatPhi (a b : Bool) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if a = b then z else ![z 0 / z 2, z 1 / z 2, (z 2)⁻¹]

/-- Flat two-chart quotient overlaps `O_ab`. -/
def e1FlatO (a b : Bool) : Set (Fin 3 → ℂ) :=
  if a = b then e1FlatU a
  else {z ∈ e1FlatU a | z 2 ≠ 0 ∧ e1FlatPhi a b z ∈ e1FlatU b}

/-- Flat incidence hit maps `H_N(x, ζ) = (x^{00'} + ζ x^{01'}, x^{10'} + ζ x^{11'}, ζ)` and
`H_S(x, ξ) = (x^{01'} + ξ x^{00'}, x^{11'} + ξ x^{10'}, ξ)`. -/
def e1FlatH (a : Bool) (p : Point × ℂ) : Fin 3 → ℂ :=
  if a then ![p.1 (0, 1) + p.2 * p.1 (0, 0), p.1 (1, 1) + p.2 * p.1 (1, 0), p.2]
  else ![p.1 (0, 0) + p.2 * p.1 (0, 1), p.1 (1, 0) + p.2 * p.1 (1, 1), p.2]

/-- Flat alpha-leaf graphs `Γ_a(λ, z)` inverting `H_a` along the free coordinates `λ`. -/
def e1FlatGamma (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : Point × ℂ :=
  if a then
    (fun idx => if idx.2 = 0 then lam idx.1 else z ⟨idx.1.val, by omega⟩ - z 2 * lam idx.1, z 2)
  else
    (fun idx => if idx.2 = 1 then lam idx.1 else z ⟨idx.1.val, by omega⟩ - z 2 * lam idx.1, z 2)

end ProjectiveTwistorEinsteinGerms.Cards
