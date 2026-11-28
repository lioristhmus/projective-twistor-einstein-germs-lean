module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart
public import ProjectiveTwistorEinsteinGerms.Spinor.HighestProjection
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Theorem 3.1: flat contour fields and their free records

Flat coordinates `x^{AA'}` are `x A A'`. The north lift is `π_{A'} = (1, ζ)` and the
incidence is `w^A = ω^A/π_{0'} = x^{AA'} π_{A'} = x^{A0'} + x^{A1'} ζ`. The contour is the
counterclockwise unit circle `|ζ| = 1` in the north frame, normalized by `(2πi)⁻¹`, with
`dζ` itself as the measure (as in `eq:gg-flat-contours`):
* `C⁺_{ABCD}(x) = (2πi)⁻¹ ∮ ∂_{w^A} ∂_{w^B} ∂_{w^C} ∂_{w^D} F(xπ, ζ) dζ`,
* `C⁻_{A'B'C'D'}(x) = (2πi)⁻¹ ∮ π_{A'} π_{B'} π_{C'} π_{D'} F(xπ, ζ) dζ`.
The free record of order `r` is the separately averaged projection of the ordered
derivatives `∂_{A₁A'₁} ⋯ ∂_{A_rA'_r} C(0)` (`eq:gg-free-record-projection` with the flat
connection `∇_{AA'} = ∂/∂x^{AA'}`), using the existing projections
`HighestSpinor.plusProjection` and `HighestSpinor.minusProjection` (Lemma A.2 conventions:
for the positive record a derivative slot is `(u (inl k), p k)`, for the negative record
it is `(p k, u (inl k))`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Flat coordinates `x^{AA'}`, written `x A A'`. -/
abbrev ResidueFlatPoint := Fin 2 → Fin 2 → ℂ

/-- The north lift `π_{A'} = (1, ζ)`. -/
def residueNorthSpinor (z : ℂ) : Fin 2 → ℂ := ![1, z]

/-- Incidence `w^A = x^{AA'} π_{A'} = x^{A0'} + x^{A1'} ζ`. -/
def residueFlatIncidence (x : ResidueFlatPoint) (z : ℂ) : CechFiber :=
  fun A => x A 0 + x A 1 * z

/-- The coordinate direction of `x^{AA'}` (so that `∂_{AA'}` is the derivative along it). -/
def residueFlatUnit (A A' : Fin 2) : ResidueFlatPoint :=
  fun B B' => if B = A ∧ B' = A' then 1 else 0

/-- `C⁺_{A₀A₁A₂A₃}(x) = (2πi)⁻¹ ∮_{|ζ|=1} ∂_{w^{A₀}} ⋯ ∂_{w^{A₃}} F(xπ, ζ) dζ`. -/
def residueFlatContourPlus (F : CechPt → ℂ) (x : ResidueFlatPoint) (A : Fin 4 → Fin 2) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun z : ℂ =>
      iteratedFDeriv ℂ 4 (fun w : CechFiber => F (w, z)) (residueFlatIncidence x z)
        (fun i => Pi.single (A i) (1 : ℂ))) 0 1

/-- `C⁻_{A'₀A'₁A'₂A'₃}(x) = (2πi)⁻¹ ∮_{|ζ|=1} π_{A'₀} ⋯ π_{A'₃} F(xπ, ζ) dζ`. -/
def residueFlatContourMinus (F : CechPt → ℂ) (x : ResidueFlatPoint) (B : Fin 4 → Fin 2) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun z : ℂ =>
      (∏ i : Fin 4, residueNorthSpinor z (B i)) * F (residueFlatIncidence x z, z)) 0 1

/-- Ordered derivatives `∂_{A₁A'₁} ⋯ ∂_{A_rA'_r} C⁺_{A_{r+1}⋯A_{r+4}}(0)`, with unprimed
slots `u` (derivative slots `inl k`, field slots `inr i`) and primed slots `p`. -/
def residueFlatArrayPlus (C : ResidueFlatPoint → (Fin 4 → Fin 2) → ℂ) (r : ℕ) :
    HighestSpinor.Array r := fun u p =>
  iteratedFDeriv ℂ r (fun x => C x (fun i => u (Sum.inr i))) 0
    (fun k => residueFlatUnit (u (Sum.inl k)) (p k))

/-- Ordered derivatives `∂_{A₁A'₁} ⋯ ∂_{A_rA'_r} C⁻_{A'_{r+1}⋯A'_{r+4}}(0)`, with primed
slots `u` (derivative slots `inl k`, field slots `inr i`) and unprimed slots `p`. -/
def residueFlatArrayMinus (C : ResidueFlatPoint → (Fin 4 → Fin 2) → ℂ) (r : ℕ) :
    HighestSpinor.Array r := fun u p =>
  iteratedFDeriv ℂ r (fun x => C x (fun i => u (Sum.inr i))) 0
    (fun k => residueFlatUnit (p k) (u (Sum.inl k)))

/-- The positive free record of order `r` (separately averaged projection) in `W_r⁺`. -/
def residueFlatRecordPlus (C : ResidueFlatPoint → (Fin 4 → Fin 2) → ℂ) (r : ℕ) :
    Spinor.FreePlus ℂ r :=
  HighestSpinor.plusProjection (residueFlatArrayPlus C r)

/-- The negative free record of order `r` (separately averaged projection) in `W_r⁻`. -/
def residueFlatRecordMinus (C : ResidueFlatPoint → (Fin 4 → Fin 2) → ℂ) (r : ℕ) :
    Spinor.FreeMinus ℂ r :=
  HighestSpinor.minusProjection (residueFlatArrayMinus C r)

end ProjectiveTwistorEinsteinGerms.Cards
