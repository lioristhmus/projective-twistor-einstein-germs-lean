module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1

/-!
# Section 8.3 Block SP (Part 1): Orthonormal-Frame Spin Connection, Spin Lift Uniqueness, Radial Triviality, and Double-Shift Transport

Pure statement card (zero `T_*` / `C_*` / `S_*` imports) establishing the foundational spin
transport and geodesic double-shift properties for Theorem 8.3 (manuscript §8.3, L1643–1666):

1. **Orthonormal-frame `so(η) ≅ sl_2 ⊕ sl_2` decomposition:** For any analytic symmetric
   nondegenerate metric germ `g` and analytic `g`-orthonormal frame `E`, the frame connection
   `orthonormalFrameConnection g E x v` is `η`-skew, its half-partial traces `spinConnectionPlus`
   and `spinConnectionMinus` are tracefree, and `orthonormalFrameConnection = tensorSum α β`.
2. **Continuous spin-lift uniqueness:** Two continuous paths `[0, 1] → SL_2 × SL_2` with the same
   initial value and the same `vectorMatrix` coincide identically on `[0, 1]`.
3. **Vector parallel transport & spin transport uniqueness:** Along any curve in `ball 0 ρ` of a
   marked normal Einstein metric `h` with radial frame `E`, an initialized `SL_2 × SL_2` spin
   transport `S` induces vector parallel transport `t ↦ E(c t) * vectorMatrix (S t)` and is unique.
4. **Geodesic segment uniqueness:** Any two geodesic segments in `ball 0 ρ` with the same initial
   point and velocity coincide on `[0, 1]`.
5. **Radial invariance & trivial shifts:** Along radial rays `t ↦ t • a` in `ball 0 ρ`,
   `E(t • a) *ᵥ a = a`; forward radial shift gives `IsDoubleShift h ρ E 0 a a 1`, reversed radial
   shift gives `IsDoubleShift h ρ E a (-a) 0 1`, and zero shift gives `IsDoubleShift h ρ E a 0 a 1`.
6. **Double-shift uniqueness and local analytic existence:** `IsDoubleShift h ρ E a c` uniquely
   determines `(h_end, K) ∈ Point × (SL_2 × SL_2)`, and around every `(a₀, 0)` with
   `a₀ ∈ ball 0 ρ` it is realized by jointly analytic functions `(hMap, KMap)`.
7. **Central element and spin pullback algebra:** `central ≠ 1`, `vectorMatrix central = 1`,
   `spinPullbackFreeLists` is a right action killing `central`, and `inverseInstruction` is
   involutive.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_spin_transport_and_lift_v1 : Prop :=
  -- (1) Orthonormal-frame Levi-Civita connection is η-skew and decomposes into tracefree sl_2 factors
  (∀ (g : MetricField) (E : Point → Matrix Index Index ℂ) (x v : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
    (g x).det ≠ 0 →
    (∀ i j, AnalyticAt ℂ (fun y => E y i j) x) →
    (∀ᶠ y in 𝓝 x, (E y)ᵀ * g y * E y = metric) →
      (E x).det ≠ 0 ∧
      SpinConnectionAlgebra.EtaSkew (orthonormalFrameConnection g E x v) ∧
      SpinConnectionAlgebra.TraceFree (spinConnectionPlus g E x v) ∧
      SpinConnectionAlgebra.TraceFree (spinConnectionMinus g E x v) ∧
      orthonormalFrameConnection g E x v =
        SpinConnectionAlgebra.tensorSum (spinConnectionPlus g E x v)
          (spinConnectionMinus g E x v)) ∧
  -- (2) Continuous spin-lift uniqueness on [0, 1]
  (∀ (S₁ S₂ : ℝ → FullSpinGroup.Spin),
    (∀ i j, ContinuousOn (fun t => (S₁ t).1.val i j) (Set.Icc (0 : ℝ) 1)) →
    (∀ i j, ContinuousOn (fun t => (S₂ t).1.val i j) (Set.Icc (0 : ℝ) 1)) →
    S₁ 0 = S₂ 0 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      FullSpinGroup.vectorMatrix (S₁ t) = FullSpinGroup.vectorMatrix (S₂ t)) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, S₁ t = S₂ t) ∧
  -- (3) Spin parallel transport induces vector parallel transport and is unique
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
      (c v : ℝ → Point),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : Point) ρ) →
    ContinuousOn v (Set.Icc (0 : ℝ) 1) →
      (∀ S : ℝ → FullSpinGroup.Spin, IsSpinTransportAlong h E c v S →
        E (c 0) * FullSpinGroup.vectorMatrix (S 0) = E (c 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
          HasDerivWithinAt
            (fun s => (E (c s) * FullSpinGroup.vectorMatrix (S s)) m k)
            (-(∑ p : Index, ∑ q : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (c t) p q m * v t p *
                (E (c t) * FullSpinGroup.vectorMatrix (S t)) q k))
            (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ S₁ S₂ : ℝ → FullSpinGroup.Spin,
        IsSpinTransportAlong h E c v S₁ → IsSpinTransportAlong h E c v S₂ →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, S₁ t = S₂ t)) ∧
  -- (4) Geodesic segment uniqueness on [0, 1]
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (x₀ v₀ : Point) (γ₁ vel₁ γ₂ vel₂ : ℝ → Point),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsGeodesicSegment h ρ x₀ v₀ γ₁ vel₁ →
    IsGeodesicSegment h ρ x₀ v₀ γ₂ vel₂ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t ∧ vel₁ t = vel₂ t) ∧
  -- (5) Radial frame velocity invariance and trivial radial / reversed-radial / zero shifts
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (a : Point),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
    a ∈ Metric.ball (0 : Point) ρ →
      (∀ z : ℂ, z • a ∈ Metric.ball (0 : Point) ρ → (E (z • a)).mulVec a = a) ∧
      IsGeodesicSegment h ρ 0 a (fun t => (t : ℂ) • a) (fun _ => a) ∧
      IsSpinTransportAlong h E (fun t => (t : ℂ) • a) (fun _ => a) (fun _ => 1) ∧
      IsDoubleShift h ρ E 0 a a 1 ∧
      IsGeodesicSegment h ρ a (-a) (fun t => ((1 - t : ℝ) : ℂ) • a) (fun _ => -a) ∧
      IsSpinTransportAlong h E (fun t => ((1 - t : ℝ) : ℂ) • a) (fun _ => -a) (fun _ => 1) ∧
      IsDoubleShift h ρ E a (-a) 0 1 ∧
      IsDoubleShift h ρ E a 0 a 1) ∧
  -- (6) Double-shift uniqueness and local jointly analytic existence around every (a₀, 0)
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
      (∀ a c h₁ h₂ K₁ K₂,
        IsDoubleShift h ρ E a c h₁ K₁ → IsDoubleShift h ρ E a c h₂ K₂ →
        h₁ = h₂ ∧ K₁ = K₂) ∧
      (∀ a₀ ∈ Metric.ball (0 : Point) ρ,
        ∃ (δ : ℝ) (hMap : Point × Point → Point)
          (KMap : Point × Point → FullSpinGroup.Spin),
          0 < δ ∧
          Metric.ball a₀ δ ⊆ Metric.ball (0 : Point) ρ ∧
          AnalyticOnNhd ℂ hMap (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ) ∧
          (∀ i j, AnalyticOnNhd ℂ (fun p => (KMap p).1.val i j)
            (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ)) ∧
          (∀ i j, AnalyticOnNhd ℂ (fun p => (KMap p).2.val i j)
            (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ)) ∧
          ∀ a ∈ Metric.ball a₀ δ, ∀ c ∈ Metric.ball (0 : Point) δ,
            IsDoubleShift h ρ E a c (hMap (a, c)) (KMap (a, c)))) ∧
  -- (7) Central element non-triviality, spin pullback action laws, and inverse involution
  (FullSpinGroup.central ≠ 1 ∧
    FullSpinGroup.vectorMatrix FullSpinGroup.central = 1 ∧
    (∀ U : Spinor.FreeLists ℂ, spinPullbackFreeLists 1 U = U) ∧
    (∀ U : Spinor.FreeLists ℂ, spinPullbackFreeLists FullSpinGroup.central U = U) ∧
    (∀ (A B : FullSpinGroup.Spin) (U : Spinor.FreeLists ℂ),
      spinPullbackFreeLists B (spinPullbackFreeLists A U) =
        spinPullbackFreeLists (A * B) U) ∧
    (∀ (a : Point) (A : FullSpinGroup.Spin),
      inverseInstruction (inverseInstruction a A).1 (inverseInstruction a A).2 = (a, A)))

end ProjectiveTwistorEinsteinGerms.Cards
