module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQSpinCovariance
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Section 8.3 Definitions: Moving-Point Free Records, Spin Transport, Source Arrows, and Physical Spin-Isometries

Pure definition card (zero `T_*` / `C_*` / `S_*` imports, zero proof terms) for Theorem 8.3
(manuscript §8.3, L1629–1680) at the metric level:

1. **Moving-point complete free records (Block SP):**
   - `matrixFramedRaw`, `germRecordPairAtMatrix`, `germRecordPairAt`, `germPlusRecordAt`,
     `germMinusRecordAt`: the complete free curvature records `(U_r^+, U_r^-)` of a metric germ `g`
     evaluated at a nearby point `a` in a rotated orthonormal frame `E(a) * vectorMatrix A`.
2. **Orthonormal-frame Levi-Civita spin connection and parallel transport (Block SP):**
   - `frameCovariantDeriv`, `orthonormalFrameConnection`, `spinConnectionPlus`,
     `spinConnectionMinus`: the Levi-Civita connection in an arbitrary orthonormal frame `E` and
     its two tracefree `sl_2` half-partial-trace projections.
   - `IsGeodesicSegment`, `IsSpinTransportAlong`, `IsDoubleShift`: geodesic segments on `[0, 1]`,
     initialized `SL_2 × SL_2` spin parallel transport along curves relative to `E`, and the short
     double-shift displacement and spin rotation `(h_U(a, c), K_U(a, c))`.
3. **Short point / full-spin-frame record instructions (Block SP):**
   - `unitStadium`, `spinPullbackFreeLists`, `IsHorizontalRecordFlowCurve`, `IsSourceArrow`:
     the independent source instruction `R_{a, A} U := A^* (Fl^1_{H_a} U)` defined directly on
     complete free records before any metric, ray, or ordinary decoder.
4. **Physical spin-isometries and source-dependent groupoid composition (Block PA):**
   - `IsPhysicalSpinIsometry`, `PhysicalSpinArrowGermEq`, `IsPhysicalExpMap`:
     physical spin-isometries `(F, A)` carrying an explicit full spin lift `A ∈ SL_2 × SL_2`
     (retaining the central element `(0, (-1, -1)) ≠ (0, (1, 1))` as a distinct morphism),
     germ equivalence preserving `A`, and the exponential isometry map `Ξ_{a, A}(v) = Exp_{x_a}(ν_a A v)`.
   - `IsArrowComposite`, `inverseInstruction`:
     the source-dependent composition law `(h_U(a, A b), K_U(a, A b) A B)` and inverse
     `(-A⁻¹ a, A⁻¹)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Ordered curvature jets of `g` at `x`, contracted against the columns of matrix `M`. -/
def matrixFramedRaw (M : Matrix Index Index ℂ)
    (J : (r : ℕ) → CoordinateCovariantJets.Field r) (x : Point) :
    OrderedCurvature.RawFamily :=
  TensorCurvature.rawOfFamily fun r =>
    TensorCurvature.tensor fun D a b c d =>
      FrameContraction.transform (fun i p => M p i) (J r x) (Sum.elim D ![a, b, c, d])

/-- Complete free record pair `(U_r^+, U_r^-)` of `g` at point `x` in frame matrix `M`. -/
def germRecordPairAtMatrix (Λ : ℂ) (g : MetricField) (x : Point)
    (M : Matrix Index Index ℂ) (r : ℕ) :
    Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
  FiniteCurvature.sourceProjection r Λ
    (matrixFramedRaw M (ActualFullRiemannJets.riemannJet g) x)

/-- Complete free record pair `(U_r^+, U_r^-)` of `g` at point `a` in the rotated radial frame
`ν_a A = E(a) * vectorMatrix A`. -/
def germRecordPairAt (Λ : ℂ) (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Point) (A : FullSpinGroup.Spin) (r : ℕ) :
    Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
  germRecordPairAtMatrix Λ g a (E a * FullSpinGroup.vectorMatrix A) r

/-- Positive chiral moving-point free record at `a` in frame `E(a) * vectorMatrix A`. -/
def germPlusRecordAt (Λ : ℂ) (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Point) (A : FullSpinGroup.Spin) (r : ℕ) : Spinor.FreePlus ℂ r :=
  (germRecordPairAt Λ g E a A r).1

/-- Negative chiral moving-point free record at `a` in frame `E(a) * vectorMatrix A`. -/
def germMinusRecordAt (Λ : ℂ) (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Point) (A : FullSpinGroup.Spin) (r : ℕ) : Spinor.FreeMinus ℂ r :=
  (germRecordPairAt Λ g E a A r).2

/-- Covariant derivative `∇_v E` of a frame field `E` at `x` in direction `v` for metric `g`. -/
def frameCovariantDeriv (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x v : Point) : Matrix Index Index ℂ :=
  fun m k =>
    fderiv ℂ (fun y => E y m k) x v +
      ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
          v a * E x b k

/-- Connection matrix `ω_E(x, v) = E(x)⁻¹ (∇_v E)(x)` in an orthonormal frame field `E`. -/
def orthonormalFrameConnection (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x v : Point) : Matrix Index Index ℂ :=
  (E x)⁻¹ * frameCovariantDeriv g E x v

/-- Unprimed `sl_2` spin connection matrix `α(ω_E(x, v))` in frame `E`. -/
def spinConnectionPlus (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x v : Point) : SpinConnectionAlgebra.SpinMatrix :=
  SpinConnectionAlgebra.alpha (orthonormalFrameConnection g E x v)

/-- Primed `sl_2` spin connection matrix `β(ω_E(x, v))` in frame `E`. -/
def spinConnectionMinus (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x v : Point) : SpinConnectionAlgebra.SpinMatrix :=
  SpinConnectionAlgebra.beta (orthonormalFrameConnection g E x v)

/-- Geodesic segment `(γ, vel)` of `g` on `[0, 1]` staying in `ball 0 ρ`, initialized at
`γ 0 = x₀` and `vel 0 = v₀`. -/
def IsGeodesicSegment (g : MetricField) (ρ : ℝ) (x₀ v₀ : Point)
    (γ vel : ℝ → Point) : Prop :=
  γ 0 = x₀ ∧
  vel 0 = v₀ ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    γ t ∈ Metric.ball (0 : Point) ρ ∧
    HasDerivWithinAt γ (vel t) (Set.Icc (0 : ℝ) 1) t ∧
    HasDerivWithinAt vel
      (fun m => -(∑ p : Index, ∑ q : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (γ t) p q m *
          vel t p * vel t q))
      (Set.Icc (0 : ℝ) 1) t

/-- Initialized `SL_2 × SL_2` spin parallel transport `S` along a curve `(c, v)` on `[0, 1]`
relative to the frame field `E` of `g`. -/
def IsSpinTransportAlong (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (c v : ℝ → Point) (S : ℝ → FullSpinGroup.Spin) : Prop :=
  S 0 = 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt c (v t) (Set.Icc (0 : ℝ) 1) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
    HasDerivWithinAt (fun s => (S s).1.val i j)
      (-((spinConnectionPlus g E (c t) (v t) * (S t).1.val) i j))
      (Set.Icc (0 : ℝ) 1) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
    HasDerivWithinAt (fun s => (S s).2.val i j)
      (-((spinConnectionMinus g E (c t) (v t) * (S t).2.val) i j))
      (Set.Icc (0 : ℝ) 1) t)

/-- Short double-shift displacement `h_end = h_U(a, c) = Exp_o⁻¹ Exp_{x_a}(ν_a c)` and
initialized broken-vs-direct spin transport comparison `K = K_U(a, c) ∈ SL_2 × SL_2`
on a marked normal metric `g` with radial frame `E`. -/
def IsDoubleShift (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (a c : Point) (h_end : Point) (K : FullSpinGroup.Spin) : Prop :=
  a ∈ Metric.ball (0 : Point) ρ ∧
  ∃ (γ vel : ℝ → Point) (S : ℝ → FullSpinGroup.Spin),
    IsGeodesicSegment g ρ a ((E a).mulVec c) γ vel ∧
    IsSpinTransportAlong g E γ vel S ∧
    h_end = γ 1 ∧
    K = S 1

/-- Open convex symmetric `ε`-stadium around the real unit interval `[0, 1]` in `ℂ`. -/
def unitStadium (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ ‖z - (s : ℂ)‖ < ε}

/-- Full spin frame pullback `A^* U` on complete free records `U : Spinor.FreeLists ℂ`. -/
def spinPullbackFreeLists (A : FullSpinGroup.Spin) (U : Spinor.FreeLists ℂ) :
    Spinor.FreeLists ℂ :=
  fun r =>
    (FiniteSpinCovariantAction.changedFrame A (r + 4) r (U r).1,
      FiniteSpinCovariantAction.changedFrame A r (r + 4) (U r).2)

/-- Analytic horizontal Cartan record flow curve `t ↦ X(t)` along `H_a` with scalar `Λ`
on the open convex stadium `unitStadium ε` around `[0, 1]`. -/
def IsHorizontalRecordFlowCurve (Λ : ℂ) (a : Point) (ε : ℝ)
    (X : ℂ → Spinor.FreeLists ℂ) : Prop :=
  0 < ε ∧
  (∀ (r : ℕ) (q : FiniteCurvature.ProjectionRow r),
    AnalyticOnNhd ℂ
      (fun w => FiniteCurvature.recordEvaluation (X w) Λ
        (FiniteCurvature.originalRecordVariable r q))
      (unitStadium ε)) ∧
  (∀ w ∈ unitStadium ε, ∀ (r : ℕ) (q : FiniteCurvature.ProjectionRow r),
    HasDerivAt
      (fun z => FiniteCurvature.recordEvaluation (X z) Λ
        (FiniteCurvature.originalRecordVariable r q))
      (FiniteCurvature.recordEvaluation (X w) Λ
        (OriginalRecordPointHorizontal.HPoint a (FiniteCurvature.originalRecordVariable r q)))
      w)

/-- Short point / full-spin-frame record instruction `V = R_{a, A} U := A^* (Fl^1_{H_a} U)`,
defined directly on complete free records before any metric, ray, or ordinary decoder. -/
def IsSourceArrow (Λ : ℂ) (U : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
    (V : Spinor.FreeLists ℂ) : Prop :=
  ∃ (ε : ℝ) (X : ℂ → Spinor.FreeLists ℂ),
    IsHorizontalRecordFlowCurve Λ a ε X ∧
    X 0 = U ∧
    V = spinPullbackFreeLists A (X 1)

/-- Short physical spin-isometry `(F, A)` from `g` to `(h, ρ, E)`:
`F` is analytic at `0`, sends `0` into `ball 0 ρ`, has differential
`DF(0) = E(F 0) ∘ vectorAction A` at `0`, and satisfies `F^* h = g` near `0`.
The full spin lift `A ∈ SL_2 × SL_2` is retained explicitly as part of the arrow data. -/
def IsPhysicalSpinIsometry (g h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (F : Point → Point)
    (A : FullSpinGroup.Spin) : Prop :=
  AnalyticAt ℂ F 0 ∧
  F 0 ∈ Metric.ball (0 : Point) ρ ∧
  HasFDerivAt F
    (Matrix.toLin' (E (F 0) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
  ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g

/-- Germ equivalence of physical spin-isometry arrows: the base point maps agree as germs at `0`,
and the full spin lifts in `SL_2 × SL_2` are literally equal (retaining the central element). -/
def PhysicalSpinArrowGermEq (p₁ p₂ : (Point → Point) × FullSpinGroup.Spin) : Prop :=
  p₁.1 =ᶠ[𝓝 (0 : Point)] p₂.1 ∧ p₁.2 = p₂.2

/-- The exponential map germ `Ξ_{a, A}(v) = Exp_{x_a}^{h}(ν_a A v)` of `(h, ρ, E)` at `a`
with rotated frame `E(a) * vectorMatrix A`. -/
def IsPhysicalExpMap (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (a : Point) (A : FullSpinGroup.Spin) (Ξ : Point → Point) : Prop :=
  AnalyticAt ℂ Ξ 0 ∧
  Ξ 0 = a ∧
  HasFDerivAt Ξ
    (Matrix.toLin' (E a * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
  ∀ᶠ v in 𝓝 (0 : Point), ∃ γ vel : ℝ → Point,
    IsGeodesicSegment h ρ a ((E a * FullSpinGroup.vectorMatrix A).mulVec v) γ vel ∧
    Ξ v = γ 1

/-- Source-dependent groupoid composition `(b, B) ∘ (a, A) = (h_U(a, A b), K_U(a, A b) A B)`
on the marked normal realization `(h, ρ, E)` of the source record. -/
def IsArrowComposite (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (a : Point) (A : FullSpinGroup.Spin) (b : Point) (B : FullSpinGroup.Spin)
    (c : Point) (C : FullSpinGroup.Spin) : Prop :=
  ∃ K : FullSpinGroup.Spin,
    IsDoubleShift h ρ E a (FullSpinGroup.vectorAction A b) c K ∧
    C = K * A * B

/-- Inverse instruction `(a, A)⁻¹ = (-A⁻¹ a, A⁻¹)` at `V = R_{a, A} U`. -/
def inverseInstruction (a : Point) (A : FullSpinGroup.Spin) :
    Point × FullSpinGroup.Spin :=
  (-(FullSpinGroup.vectorAction A⁻¹ a), A⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
