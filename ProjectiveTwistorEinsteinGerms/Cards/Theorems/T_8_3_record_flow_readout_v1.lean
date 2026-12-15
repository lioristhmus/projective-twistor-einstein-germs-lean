module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTheorem33

/-!
# Section 8.3 Block SP (Part 2): Record Flow Uniqueness, Equivariance, Inverse, Readout, and Theorem 3.3 Compatibility

Pure statement card (zero `T_*` / `C_*` / `S_*` imports) establishing the record-flow core of
Theorem 8.3 (manuscript §8.3, L1629–1666):

1. **Horizontal record-flow and source-arrow uniqueness:** Any two analytic horizontal record flow
   curves along `H_a` with the same initial record coincide on their common `unitStadium`; hence
   `IsSourceArrow Λ U a A V` determines `V` uniquely.
2. **Identity, central arrow, spin equivariance, and unconditional record-level inverse:**
   `R_{0, A} U = A^* U` (in particular `R_{0, 1} U = U` and `R_{0, (-1,-1)} U = U`),
   `R_{a, A B} U = B^* (R_{a, A} U)`, left spin equivariance
   `R_{B⁻¹ a, B⁻¹ A}(B^* U) = R_{a, A} U`, and unconditional record-level inverse
   `V = R_{a, A} U → U = R_{-A⁻¹ a, A⁻¹} V`.
3. **Moving-point spin-frame record reading:** `germRecordPairAt Λ h E 0 1 = germRecordPair Λ h`,
   `germRecordPairAt Λ h E a A = A^* (germRecordPairAt Λ h E a 1)`, invariance of `germRecordPair`
   under metric-germ equality at `0`, and pullback reading
   `germRecordPair Λ (pullback χ h) = germRecordPairAt Λ h E a A` for any analytic map `χ` with
   `χ 0 = a ∈ ball 0 ρ` and `Dχ(0) = E(a) * vectorMatrix A`.
4. **Moving-point horizontal flow readout (`T_8_3_record_flow_readout`):** On any marked normal
   Einstein ball `(h, ρ, E)` and any `a ∈ ball 0 ρ`, the radial moving-point curve
   `w ↦ germRecordPairAt Λ h E (w • a) 1` is an analytic horizontal record flow curve along `H_a`,
   and for every `A ∈ SL_2 × SL_2` and `V`,
   `IsSourceArrow Λ (germRecordPair Λ h) a A V ↔ V = germRecordPairAt Λ h E a A`.
5. **Theorem 3.3 compatibility and small-ball existence:** `IsSourceArrow` agrees with the
   convergent Theorem 3.3 horizontal flow `OriginalJointRecordSeries.jointSum`, and every
   `X₀ : Record R` (`0 < R`) admits `IsSourceArrow` on a positive ball of directions for all
   `A ∈ SL_2 × SL_2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_record_flow_readout_v1 : Prop :=
  -- (1) Uniqueness of analytic horizontal record flow curves and IsSourceArrow
  (∀ (Λ : ℂ) (a : Point) (ε₁ ε₂ : ℝ) (X₁ X₂ : ℂ → Spinor.FreeLists ℂ),
    IsHorizontalRecordFlowCurve Λ a ε₁ X₁ →
    IsHorizontalRecordFlowCurve Λ a ε₂ X₂ →
    X₁ 0 = X₂ 0 →
    ∀ w ∈ unitStadium (min ε₁ ε₂), X₁ w = X₂ w) ∧
  (∀ (Λ : ℂ) (U : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
      (V₁ V₂ : Spinor.FreeLists ℂ),
    IsSourceArrow Λ U a A V₁ → IsSourceArrow Λ U a A V₂ → V₁ = V₂) ∧
  -- (2) Identity, central arrow, spin equivariance, and unconditional record-level inverse
  (∀ (Λ : ℂ) (U : Spinor.FreeLists ℂ) (A : FullSpinGroup.Spin),
    IsSourceArrow Λ U 0 A (spinPullbackFreeLists A U)) ∧
  (∀ (Λ : ℂ) (U : Spinor.FreeLists ℂ),
    IsSourceArrow Λ U 0 1 U ∧
    IsSourceArrow Λ U 0 FullSpinGroup.central U) ∧
  (∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A B : FullSpinGroup.Spin),
    IsSourceArrow Λ U a A V →
    IsSourceArrow Λ U a (A * B) (spinPullbackFreeLists B V)) ∧
  (∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A B : FullSpinGroup.Spin),
    IsSourceArrow Λ U a A V →
    IsSourceArrow Λ (spinPullbackFreeLists B U)
      (FullSpinGroup.vectorAction B⁻¹ a) (B⁻¹ * A) V) ∧
  (∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin),
    IsSourceArrow Λ U a A V →
    IsSourceArrow Λ V (inverseInstruction a A).1 (inverseInstruction a A).2 U) ∧
  -- (3) Moving-point spin-frame record reading and pullback record identification
  (∀ (Λ : ℂ) (g₁ g₂ : MetricField),
    g₁ =ᶠ[𝓝 (0 : Point)] g₂ → germRecordPair Λ g₁ = germRecordPair Λ g₂) ∧
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
      germRecordPairAt Λ h E 0 1 = germRecordPair Λ h ∧
      (∀ a ∈ Metric.ball (0 : Point) ρ, ∀ A : FullSpinGroup.Spin,
        germRecordPairAt Λ h E a A = spinPullbackFreeLists A (germRecordPairAt Λ h E a 1)) ∧
      (∀ (a : Point) (A : FullSpinGroup.Spin) (χ : Point → Point),
        a ∈ Metric.ball (0 : Point) ρ →
        AnalyticAt ℂ χ 0 →
        χ 0 = a →
        HasFDerivAt χ
          (Matrix.toLin' (E a * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        germRecordPair Λ (ActualNonlinearMetricPullback.pullback χ h) =
          germRecordPairAt Λ h E a A)) ∧
  -- (4) Moving-point horizontal record flow readout (T_8_3_record_flow_readout)
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
    ∀ a ∈ Metric.ball (0 : Point) ρ,
      (∃ ε > 0, (∀ w ∈ unitStadium ε, w • a ∈ Metric.ball (0 : Point) ρ) ∧
        IsHorizontalRecordFlowCurve Λ a ε (fun w => germRecordPairAt Λ h E (w • a) 1)) ∧
      ∀ (A : FullSpinGroup.Spin) (V : Spinor.FreeLists ℂ),
        IsSourceArrow Λ (germRecordPair Λ h) a A V ↔ V = germRecordPairAt Λ h E a A) ∧
  -- (5) Theorem 3.3 compatibility and local small-ball existence of IsSourceArrow
  (∀ {B A M R : ℝ} {n : ℕ} (D : OriginalRecordFlowPacket.Domains B A M R n),
    OriginalTheorem33.PrimitiveLaw D →
    ∀ (X₀ : ActualGroupedAnalyticRecordSpace.Record R)
      (a : EuclideanSpace ℂ Index) (z : ℂ) (S : FullSpinGroup.Spin),
      ‖X₀‖ ≤ M → ‖a‖ ≤ A → ‖z‖ < D.time →
      IsSourceArrow
        (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
        (ActualRecordOriginalField.freeFields (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
        (z • ActualOriginalLeadingFamily.tangentPoint a) S
        (spinPullbackFreeLists S
          (ActualRecordOriginalField.freeFields
            (ActualGroupedAnalyticRecordSpace.toFamily D.primitive.radius
              (OriginalJointRecordSeries.jointSum R D.primitive.radius ((X₀, a), z)))))) ∧
  (∀ (R : ℝ), 0 < R → ∀ (X₀ : ActualGroupedAnalyticRecordSpace.Record R),
    ∃ δ > 0, ∀ a ∈ Metric.ball (0 : Point) δ, ∀ S : FullSpinGroup.Spin,
      ∃ V : Spinor.FreeLists ℂ,
        IsSourceArrow
          (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
          (ActualRecordOriginalField.freeFields (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
          a S V)

end ProjectiveTwistorEinsteinGerms.Cards
