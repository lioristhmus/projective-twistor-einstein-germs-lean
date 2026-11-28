module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_ray_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_spaces

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

abbrev WChart0 := P1P1Chart → ℂ × ℂ → D5Poly
abbrev WChart1 := P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly

/-- Actual homogeneous holomorphic polynomial-valued 0-cochains. -/
def WScalar0 (R : ℝ) (m : ℕ) (u : WChart0) : Prop :=
  (∀ e : Index →₀ ℕ, IsP1P1Cochain0 R fun s z => (u s z).coeff e) ∧
  ∀ s, ∀ z ∈ p1p1ChartDomain R, u s z ∈ d5Hom m

/-- Raw Čech coboundary in the untwisted polynomial bundle, in the first
chart's coordinates. -/
def wDelta (u : WChart0) (s t : P1P1Chart) (z : ℂ × ℂ) : D5Poly :=
  u t (p1p1Coord s t z) - u s z

/-- The positive lift convention on the actual overlaps. -/
def WLifts (R : ℝ) (u : WChart0) (r : WChart1) : Prop :=
  ∀ s t, ∀ z ∈ p1p1Overlap R s t, wDelta u s t z = r s t z

/-- Polynomial-valued Čech cocycles of the sheaf S_m. -/
def WKernelZ1 (R : ℝ) (m : ℕ) (r : WChart1) : Prop :=
  (∀ e : Index →₀ ℕ, IsP1P1Cochain1 R (fun s t z => (r s t z).coeff e) ∧
    IsP1P1Cocycle1 0 0 R (fun s t z => (r s t z).coeff e)) ∧
  ∀ s t, ∀ z ∈ p1p1Overlap R s t, r s t z ∈ d5Hom m ∧
    wRayD (wNullFrame s z) (wRayD (wNullFrame s z) (r s t z)) = 0

/-- Tensor evaluation at two copies of the marked null generator. -/
def wTensorValue (A : D5Tensor) (k : Index → ℂ) : D5Poly :=
  ∑ i, ∑ j, (k i * k j) • A i j

/-- A holomorphic lift with prescribed common second derivative. -/
def WConnects (R : ℝ) (m : ℕ) (r : WChart1) (A : D5Tensor) (u : WChart0) : Prop :=
  WScalar0 R m u ∧ WLifts R u r ∧
  ∀ s, ∀ z ∈ p1p1ChartDomain R,
    wRayD (wNullFrame s z) (wRayD (wNullFrame s z) (u s z)) =
      wTensorValue A (wNullFrame s z)

/-- The same class of S_m-valued cocycles, using only equality on the overlaps. -/
def WSameClass (R : ℝ) (m : ℕ) (r r' : WChart1) : Prop :=
  ∃ v : WChart0, WScalar0 R m v ∧ WLifts R v (r' - r) ∧
    ∀ s, ∀ z ∈ p1p1ChartDomain R,
      wRayD (wNullFrame s z) (wRayD (wNullFrame s z) (v s z)) = 0

end ProjectiveTwistorEinsteinGerms.Cards
