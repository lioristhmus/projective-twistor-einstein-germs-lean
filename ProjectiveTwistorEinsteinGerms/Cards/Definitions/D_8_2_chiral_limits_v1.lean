module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

/-!
# Both Classical Chiral Limits Definitions (`D_8_2_chiral_limits_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) for Theorem 8.2
(the v1.1 manuscript, §8.2 L1588–1628 and §2 L244–245):

- Pure chiral free-record axes `IsPurePositiveChiralRecord` (`U⁻ = 0`) and
  `IsPureNegativeChiralRecord` (`U⁺ = 0`);
- Pure chiral Weyl curvature vanishing `IsSelfDualWeylOn` (`Ψ⁻ = 0`) and
  `IsAntiSelfDualWeylOn` (`Ψ⁺ = 0`);
- Constant-curvature predicate `IsConstantCurvatureOn` (`R = scalarPart Λ`) and the flat
  Minkowski metric field `flatMetricField`;
- Zero Čech class representative `zeroCechRep` and pure-chiral / double-zero Čech input
  predicates `IsPurePositiveInput`, `IsPureNegativeInput`, `IsDoubleChiralZeroInput`;
- Order-zero single-Weyl-type free record lists `singleOrderPlusList` and `singleOrderMinusList`
  for arbitrary Petrov/Weyl types at all `Λ ∈ ℂ` (including `Λ = 0`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators

/-- Pure positive chiral axis (`U⁻ = 0`, self-dual Weyl curvature). -/
def IsPurePositiveChiralRecord (Λ : ℂ) (g : MetricField) : Prop :=
  ∀ r : ℕ, germMinusRecord Λ g r = 0

/-- Pure negative chiral axis (`U⁺ = 0`, anti-self-dual Weyl curvature). -/
def IsPureNegativeChiralRecord (Λ : ℂ) (g : MetricField) : Prop :=
  ∀ r : ℕ, germPlusRecord Λ g r = 0

/-- Identical vanishing of the negative (primed) Weyl spinor `Ψ⁻ = 0` on `Metric.ball 0 ρ`. -/
def IsSelfDualWeylOn (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
    negativeWeylSpinor Λ g E x A B C D = 0

/-- Identical vanishing of the positive (unprimed) Weyl spinor `Ψ⁺ = 0` on `Metric.ball 0 ρ`. -/
def IsAntiSelfDualWeylOn (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
    positiveWeylSpinor Λ g E x A B C D = 0

/-- Constant-curvature condition: framed Riemann curvature equals the pure scalar part
`OrderZeroCurvature.scalarPart Λ` on `Metric.ball 0 ρ`. -/
def IsConstantCurvatureOn (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Point) ρ,
    framedCurvature g E x = OrderZeroCurvature.scalarPart Λ

/-- Constant flat Minkowski metric field `x ↦ η` on `Point`. -/
def flatMetricField : MetricField :=
  fun _ => FixedTangent.metric

/-- Canonical zero Čech representative on the standard neighborhood `(1, 2)`. -/
def zeroCechRep : CechClassRep :=
  (1, 2, fun _ => 0)

/-- An original Čech input on the pure positive chiral axis (`a.2` cohomologous to `0` in `ℋ₋₆`). -/
def IsPurePositiveInput (a : OriginalInputRep) : Prop :=
  IsOriginalInput a ∧ CechClassRepEquiv (-6) a.2 zeroCechRep

/-- An original Čech input on the pure negative chiral axis (`a.1` cohomologous to `0` in `ℋ₂`). -/
def IsPureNegativeInput (a : OriginalInputRep) : Prop :=
  IsOriginalInput a ∧ CechClassRepEquiv 2 a.1 zeroCechRep

/-- An original Čech input vanishing in both chiralities (`[a.1] = 0` in `ℋ₂` and `[a.2] = 0` in `ℋ₋₆`). -/
def IsDoubleChiralZeroInput (a : OriginalInputRep) : Prop :=
  IsOriginalInput a ∧
  CechClassRepEquiv 2 a.1 zeroCechRep ∧
  CechClassRepEquiv (-6) a.2 zeroCechRep

/-- Complete positive free-record list supported in order `0` with prescribed Weyl spinor `U₀`. -/
def singleOrderPlusList (U₀ : Spinor.FreePlus ℂ 0) : (r : ℕ) → Spinor.FreePlus ℂ r
  | 0 => U₀
  | _ + 1 => 0

/-- Complete negative free-record list supported in order `0` with prescribed Weyl spinor `V₀`. -/
def singleOrderMinusList (V₀ : Spinor.FreeMinus ℂ 0) : (r : ℕ) → Spinor.FreeMinus ℂ r
  | 0 => V₀
  | _ + 1 => 0

end ProjectiveTwistorEinsteinGerms.Cards

end
