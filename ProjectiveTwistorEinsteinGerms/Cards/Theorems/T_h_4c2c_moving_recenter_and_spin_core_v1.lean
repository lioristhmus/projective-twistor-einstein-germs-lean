module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H1a1): Object-Level `calPullbackAdm`, Moving-Basepoint
Recentering `O2_pb`, §8.3 Double-Shift Spin `K_AB`, and Direct `IsCalibratedAffinePhysicalArrow`
for `g2_pb` (`T_h_4c2c_moving_recenter_and_spin_core_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 4 registered `D_*` cards;
single public proposition) for ALL `Lam : ℂ` (including `Lam = 0`, zero division by `Lam`, zero
legacy predicates) supplying Clause (0) and the object/spin/base-pullback core of Clause (1) of S2:

0. **Object-level admissible canonical normal charts (`calPullbackAdm`)** chosen BEFORE morphisms
   (existence + shrinking).
1. **Moving-basepoint recentering & §8.3 double-shift spin admission**: uniform `δ > 0`,
   `IsIndependentOperatorObjectV2 Lam O2_pb`, `h4HasLocalSkyModuleDataV1 O2_pb 0`,
   `h4HasLocalSkyModuleDataV1 O3 x3`, `∀ᶠ u in 𝓝 x3, h4MovingAffineClockAtV1 O3 u`,
   `h4c2c_chartsCoverSky` on source and target, affine sky-map germ `h4c2c_affineSkyMapAt`,
   phase/domain transfer equations, unique §8.3 `(c_end, K_AB)`, and direct
   `IsCalibratedAffinePhysicalArrow` for `g2_pb` (zero extra physicality hypothesis).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H1a1): object-level `calPullbackAdm` existence/shrinking,
moving-basepoint recentering `O2_pb`, sky-cover & affine-clock propagation, unique §8.3
double-shift spin `(c_end, K_AB)`, and direct physicality of `g2_pb` across all `Lam : ℂ`. -/
def T_h_4c2c_moving_recenter_and_spin_core_v1 : Prop :=
  let calPullbackAdm :=
    fun {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (g hN : MetricField) (ρ : ℝ)
        (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point) =>
      IsCanonicalNormalChartOf Λ g hN ρ E φ ψ ∧
      ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψ (F 0) ∈ Metric.ball (0 : Point) ρ →
        φ (ψ (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C) ∧
        CalibratedAffineRecovers (calibratedAffineBasePullback F C)
          (ActualNonlinearMetricPullback.pullback F g)
  -- (0) Object-level admissible canonical normal charts (chosen BEFORE any morphisms).
  (∀ {Lam : ℂ} {ι : Type} [Fintype ι] (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O →
      let C := opToCalibratedAffine O
      (∃ (g hN : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
        CalibratedAffineRecovers C g ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
        calPullbackAdm Lam C g hN ρ E φ ψ) ∧
      (∀ (g hN : MetricField) (ρ₀ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
        CalibratedAffineRecovers C g →
        IsCanonicalNormalChartOf Lam g hN ρ₀ E φ ψ →
        ∃ ρ > 0, ρ ≤ ρ₀ ∧ calPullbackAdm Lam C g hN ρ E φ ψ)) ∧
  -- (1) Moving-basepoint recentering `O2_pb`, §8.3 double-shift spin `K_AB`, and direct `g2_pb` physicality.
  (∀ {Lam : ℂ} {ι₂ ι₃ α₂₀ α₃₀ : Type}
      [Fintype ι₂] [Fintype ι₃] [Fintype α₂₀] [Fintype α₃₀]
      {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
      {g2 g3 hN2 hN3 : MetricField} {rho2 rho3 : ℝ}
      {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
      {c2 : OpPhysicalComparison ι₂ ι₃}
      {r2₀ : MPt → ι₂ → H3ModQ → Prop} {r3₀ : MPt → ι₃ → H3ModQ → Prop}
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂₀) (fun _ => O2) (fun _ => (0 : MPt)) r2₀)
      (C3_y3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃₀) (fun _ => O3)
        (fun _ => c2.affHom.base 0) r3₀),
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      CalibratedAffineRecovers (opToCalibratedAffine O2) g2 →
      CalibratedAffineRecovers (opToCalibratedAffine O3) g3 →
      calPullbackAdm Lam (opToCalibratedAffine O2) g2 hN2 rho2 E2 phi2 psi2 →
      calPullbackAdm Lam (opToCalibratedAffine O3) g3 hN3 rho3 E3 phi3 psi3 →
      h4HasLocalSkyModuleDataV1 O3 (c2.affHom.base 0) →
      (∀ᶠ u in 𝓝 (c2.affHom.base 0), h4MovingAffineClockAtV1 O3 u) →
      IsRootedOpPhysicalComparisonV1 O2 O3 rho3 E3 phi3 psi3 c2 C2_0 C3_y3 →
      ∃ δ > 0, δ ≤ rho2 ∧
        ∀ {ι₁ α₁ α₂ : Type} [Fintype ι₁] [Fintype α₁] [Fintype α₂]
          {O1 : IndependentOperatorTuple ι₁} {c1 : OpPhysicalComparison ι₁ ι₂}
          {r1 : MPt → ι₁ → H3ModQ → Prop}
          {r2x : MPt → ι₂ → H3ModQ → Prop}
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
          (C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2)
            (fun _ => c1.affHom.base 0) r2x),
          let x2 : MPt := c1.affHom.base 0
          let x3 : MPt := c2.affHom.base x2
          let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
          let g2_pb : CalibratedAffineHom ι₂ ι₃ :=
            { c2.affHom with base := fun u => c2.affHom.base (c1.affHom.base u) }
          IsIndependentOperatorObjectV2 Lam O1 →
          psi2 x2 ∈ Metric.ball (0 : Point) δ →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
          IsIndependentOperatorObjectV2 Lam O2_pb ∧
          opToCalibratedAffine O2_pb =
            calibratedAffineBasePullback c1.affHom.base (opToCalibratedAffine O2) ∧
          h4HasLocalSkyModuleDataV1 O2_pb 0 ∧
          h4HasLocalSkyModuleDataV1 O3 x3 ∧
          (∀ᶠ u in 𝓝 x3, h4MovingAffineClockAtV1 O3 u) ∧
          h4c2c_chartsCoverSky O2_pb 0 id g2_pb.Vsrc ∧
          h4c2c_chartsCoverSky O3 x3 id g2_pb.Vtgt ∧
          (∀ᶠ u in 𝓝 (0 : MPt),
            h4c2c_affineSkyMapAt (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) g2_pb u) ∧
          (∀ j k,
            opCompPhaseMap O2_pb g2_pb j k = opCompPhaseMap O2 c2.affHom j k ∧
            opCompDtgt O2_pb O3 g2_pb j k = opCompDtgt O2 O3 c2.affHom j k ∧
            opCompModDsrcV2 O2_pb O3 g2_pb j k = h4ModSrcAtV1 O2 O3 c2.affHom x2 j k ∧
            opCompModDtgtV2 O2_pb O3 g2_pb j k = h4ModTgtAtV1 O2 O3 c2.affHom x2 j k) ∧
          ∃ (c_end : Point) (K_AB : FullSpinGroup.Spin),
            (∀ (c' : Point) (s' : FullSpinGroup.Spin),
              IsArrowComposite hN3 rho3 E3 (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin c' s' →
              c' = c_end ∧ s' = K_AB) ∧
            IsArrowComposite hN3 rho3 E3 (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin c_end K_AB ∧
            c_end = psi3 x3 ∧ c_end ∈ Metric.ball (0 : Point) rho3 ∧ phi3 c_end = x3 ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 g2_pb K_AB)

end ProjectiveTwistorEinsteinGerms.Cards

end
