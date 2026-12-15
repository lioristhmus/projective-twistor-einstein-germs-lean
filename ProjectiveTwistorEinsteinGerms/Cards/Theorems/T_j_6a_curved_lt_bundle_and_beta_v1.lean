module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Helper Card J.6a: Simultaneous Output Diagram `𝒫(O)`, Pre-Admission Raywise Equivalence,
Curved Local-Twistor Cocycle & Canonical Model Builders, and Comparison `β_O = Q(θ_O) ∘ ρ_O`
(`T_j_6a_curved_lt_bundle_and_beta_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) extracting:
1. The exact Part II conjunction of **Theorem J.6** (`T_j_6_simultaneous_diagram_comparisons_v1`):
   - uniqueness of numerical `Λ` on `IsIndependentOperatorObjectV2 Λ O`;
   - existence of the simultaneous output diagram `J6SimultaneousOutputDiagram Λ O gE`;
   - genuine pre-admission raywise equivalence on every `J2IsRegularAffineDomain D`
     (without assuming Einstein admission);
   - full simultaneous comparison `J6SimultaneousBetaComparison Λ O x_s Cs gE`
     (`β_O = Q(θ_O) ∘ ρ_O` with exact `h4CompAffHom` factorizations and mutual-inverse roundtrips);
   - finite root-chart restriction from `J6HasLocalRootedCalibration`;
   - off-shell J.1/I.3/J.2 spin-connection / exterior-square / transported optical pencil bridge.
2. The reusable curved local-twistor & canonical-model builders (`j6FrameConn` `η`-skewness and
   trace-free `j6EinsteinLTConn`, curved descended local-twistor cocycle `P_LT` + reparameterization
   semigroup on any `IsMarkedEinsteinGerm Λ gE`, fixed-metric `J6SimultaneousOutputDiagram Λ O gE`,
   canonical model builder `J6CanonicalModel Λ g`, and fixed-base canonical-and-`β` builder) shared
   by downstream J.6 naturality and source-side assembly cards.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Helper Theorem J.6a: exact Part II clauses of Theorem J.6 (simultaneous output diagram `𝒫(O)`,
pre-admission raywise equivalence, comparison `β_O = Q(θ_O) ∘ ρ_O`, finite root-chart restriction,
and off-shell spin/pencil bridge) together with the curved local-twistor cocycle and canonical
model builders used in naturality and source-side comparison assembly. -/
def T_j_6a_curved_lt_bundle_and_beta_v1 : Prop :=
  -- =========================================================================
  -- (1) Exact Part II of Theorem J.6
  -- =========================================================================
  ((∀ (Λ₁ Λ₂ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ₁ O → IsIndependentOperatorObjectV2 Λ₂ O → Λ₁ = Λ₂) ∧
   (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ O →
      ∃ gE : MetricField, J6SimultaneousOutputDiagram Λ O gE) ∧
   -- Genuine pre-admission raywise equivalence on regular affine domains (NO admission assumed)
   (∀ (ι : Type) (D : I2ProjectiveInfinityData ι),
      J2IsRegularAffineDomain D →
      let C := i2ToCalibratedAffine D
      ∃ g : MetricField,
        CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
        ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
          let gAux := normalRescaledMetric g ω
          let I := normalProlongationI gAux ω
          let Λ := normalProlongationLambda gAux ω 0
          (∀ᶠ x in 𝓝 (0 : Point),
            ∀ s : Point → Fin 6 → ℂ,
              (J2IsSkyRayParallelAt C gAux s x ↔ J2IsNullRayParallelAt gAux s x) ∧
              (J2IsNullRayParallelAt gAux s x ↔ ∀ v : Point, normalTractorD gAux s x v = 0)) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            ∀ᶠ x in 𝓝 (0 : Point), J2IsSkyRayParallelAt C gAux I x) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0)) ∧
   (∀ (Λ : ℂ) (ι α : Type) [Fintype α] (O : IndependentOperatorTuple ι) (x_s : MPt → MPt)
      {rs : MPt → ι → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs),
      IsIndependentOperatorObjectV2 Λ O →
      J6SkyCoveringRootAtlas O x_s Cs →
      ∃ gE : MetricField, J6SimultaneousBetaComparison Λ O x_s Cs gE) ∧
   (∀ (Λ : ℂ) (ι α : Type) (O : IndependentOperatorTuple ι) (x : MPt → MPt)
      (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ => O) x),
      IsIndependentOperatorObjectV2 Λ O →
      J6HasLocalRootedCalibration O x R_old →
      ∃ (n : ℕ) (Q_FO : IndependentOperatorTuple (Fin n))
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (Froot : Finset α),
        let keep : MPt → Fin n → H3ModQ → Prop :=
          fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_FO.modDom 0 i
        IsIndependentOperatorObjectV2 Λ Q_FO ∧ h4HasOrder0SymbolLaw Q_FO ∧
        Q_FO.e0 = O.e0 ∧ Q_FO.beta0 = O.beta0 ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_FO) h_to ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Q_FO) (opToCalibratedAffine O) h_from ∧
        h_to.base = id ∧ h_from.base = id ∧
        ∃ A_Q : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n)
            (fun _ : MPt => Q_FO) (fun _ => (0 : MPt)) keep,
          h4FixedRootChartSelectedPhysicalCounitV1 Λ O Q_FO 1 (fun _ => 1) id id h_to h_from
            x (fun _ => (0 : MPt)) (h1LocalSlitFiniteRestrictionV1 R_old Froot) A_Q) ∧
   -- Off-shell J.1/I.3/J.2 bridge & curved transported optical point-plane pencil along Ex
   ((∀ (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ),
      j1FullSpinConn U V (c • θ) θ = i3FullLTConn c U V θ) ∧
    (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      j1ExteriorSquareMap σ μ ρ = i3ExteriorSquareMap σ μ ρ) ∧
    (∀ (g inverse : MetricField) (x : Point),
      x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) →
      (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
      ∀ (a : Index) (Λ : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
        let U := ActualSpinConnection.unprimed g inverse x a
        let V := ActualSpinConnection.primed g inverse x a
        SpinConnectionAlgebra.TraceFree U ∧ SpinConnectionAlgebra.TraceFree V ∧
        (j1FullSpinConn U V ((Λ / 6) • θ) θ).trace = 0 ∧
        i3CovExtDeriv (i3FullLTConn (Λ / 6) U V θ) 0 (i3InfinityCov (Λ / 6)) = 0) ∧
    (∀ (T_LT Ex Ex' : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
      T_LT * Ex = Ex' →
      Submodule.map (Matrix.toLin' T_LT) (j6TransportedPencilPlane Ex μ a b) =
        j6TransportedPencilPlane Ex' μ a b) ∧
    (∀ (Ex : Matrix (Fin 4) (Fin 4) ℂ) (k : Point) (a b : ℂ),
      Ex.det = 1 → k ≠ 0 → metricPair FixedTangent.metric k k = 0 →
      (a ≠ 0 ∨ b ≠ 0) →
      Module.finrank ℂ (j6TransportedPencilPlane Ex (i3SolderMat k) a b) = 2 ∧
      (j6TransportedPencilPlane Ex (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex
          (j4PencilMat (i3SolderMat k) a b))) : Set (Fin 4 → ℂ)) ∧
      (j6TransportedPencilPlane Ex (i3SolderMat k) 1 0 : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex (i3ExteriorSquareOfTractor trX))) :
          Set (Fin 4 → ℂ))))) ∧
  -- =========================================================================
  -- (2) Reusable Curved Local-Twistor Cocycle & Canonical Model Builders
  -- =========================================================================
  ((∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (ρ : ℝ) (y : Point),
      ‖y‖ < ρ →
      (∀ z : Point, ‖z‖ < ρ →
        (∀ a b, AnalyticAt ℂ (fun x => g x a b) z) ∧
        (∀ a b, g z a b = g z b a) ∧ (g z).det ≠ 0) →
      IsRadialFrameOn g ρ F →
      ∀ v : Point,
        let ω := j6FrameConn g F y v
        SpinConnectionAlgebra.EtaSkew ω ∧
        SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.alpha ω) ∧
        SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.beta ω) ∧
        ω = SpinConnectionAlgebra.tensorSum
          (SpinConnectionAlgebra.alpha ω) (SpinConnectionAlgebra.beta ω) ∧
        (j6EinsteinLTConn Λ g F y v).trace = 0) ∧
   (∀ (Λ : ℂ) (gE : MetricField), IsMarkedEinsteinGerm Λ gE →
      ∀ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        (ρ₀ R K T r_cap T_cap : ℝ),
        0 < R → 3 * R ≤ T → R < ρ₀ → 0 < K → 0 < r_cap → 0 < T_cap →
        (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
          (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0) →
        (∀ r Tm : ℝ, 0 < r → r ≤ R → Tm ≤ T →
          IsRadialFrameOn gE r F ∧ IsGeodesicFlowOn gE r K Tm γ ∧
          (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
            ‖(F y).mulVec (nullDir d z)‖ < K) ∧
          (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀)) →
        AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) →
        (∀ y : Point, ‖y‖ < R → ∀ a b : Index,
          ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
          ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) →
        (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
          ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
          metricPair (gE (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (gE x) k k) →
        IsHitFlowData gE F γ ρ₀ R K T →
        (∀ r Tm : ℝ, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
          ∀ (ι : Type) (e : ι ≃ Bool × Bool),
            IsHitTransition F γ Tm r e (hitTransition F γ Tm r e) ∧
            ∀ φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ), IsHitTransition F γ Tm r e φ →
              IsHoloAtlas 5 (fun i => canonChart r (e i))
                (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ) →
        ∃ (r Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
          let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
          let φ := hitTransition F γ Tm r e
          let U := fun i => canonChart r (e i)
          let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
          let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
          r ≤ min R r_cap ∧ Tm ≤ min T T_cap ∧
          IsHitFlowData gE F γ R r K Tm ∧
          IsRadialFrameOn gE R F ∧
          IsHitTransition F γ Tm r e φ ∧
          (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
            (flowDom r K Tm)) ∧
          (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
            J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
              (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
            ∀ t : ℂ, ‖t‖ < Tm →
              j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
              j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
                i3InfinityContra (Λ / 6)) ∧
          (∀ (x k : Point) (τ a : ℂ), ‖x‖ < r → ‖k‖ < K → ‖τ‖ < Tm →
            ‖γ x k τ‖ < r → ‖a • deriv (γ x k) τ‖ < K →
            (P_LT x k τ).det = 1 ∧
            ∀ s : ℂ, ‖s‖ < Tm → ‖τ + a * s‖ < Tm →
              P_LT (γ x k τ) (a • deriv (γ x k) τ) s * P_LT x k τ = P_LT x k (τ + a * s)) ∧
          J2IsDescendedLTBundleCocycle U O_hit φ T_LT) ∧
   (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (gE : MetricField),
      IsIndependentOperatorObjectV2 Λ O →
      CalibratedAffineRecovers (opToCalibratedAffine O) gE →
      IsMarkedEinsteinGerm Λ gE →
      J6SimultaneousOutputDiagram Λ O gE) ∧
   (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
      ∃ (κ_can : Type) (_ : Fintype κ_can) (n_can : ℕ)
        (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
        (Q_can : IndependentOperatorTuple (Fin n_can))
        (h_can_to : CalibratedAffineHom κ_can (Fin n_can))
        (h_can_from : CalibratedAffineHom (Fin n_can) κ_can),
        let keep_can : MPt → Fin n_can → H3ModQ → Prop :=
          fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom 0 i
        J6CanonicalModel Λ g S_can C_can Q_can h_can_to h_can_from ∧
        ∃ A_can : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_can)
            (fun _ : MPt => Q_can) (fun _ => (0 : MPt)) keep_can,
          J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can) ∧
   (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (g : MetricField),
      IsIndependentOperatorObjectV2 Λ O →
      CalibratedAffineRecovers (opToCalibratedAffine O) g →
      IsMarkedEinsteinGerm Λ g →
      ∃ (κ_can : Type) (_ : Fintype κ_can) (n_can : ℕ)
        (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
        (Q_can : IndependentOperatorTuple (Fin n_can))
        (h_can_to : CalibratedAffineHom κ_can (Fin n_can))
        (h_can_from : CalibratedAffineHom (Fin n_can) κ_can)
        (h_beta : CalibratedAffineHom ι (Fin n_can))
        (h_betaInv : CalibratedAffineHom (Fin n_can) ι),
        let C_O := opToCalibratedAffine O
        let C_Qcan := opToCalibratedAffine Q_can
        J6CanonicalModel Λ g S_can C_can Q_can h_can_to h_can_from ∧
        IsCalibratedAffineComparison C_O C_Qcan h_beta ∧ h_beta.base = id ∧
        IsCalibratedAffineComparison C_Qcan C_O h_betaInv ∧ h_betaInv.base = id ∧
        h_betaInv.Vsrc = h_beta.Vtgt ∧
        CalibratedAffineComparisonGermEq C_O C_O
          (h4CompAffHom C_Qcan h_beta h_betaInv) (idCalibratedAffineHom C_O) ∧
        CalibratedAffineComparisonGermEq C_Qcan C_Qcan
          (h4CompAffHom C_O h_betaInv h_beta) (idCalibratedAffineHom C_Qcan)))

end ProjectiveTwistorEinsteinGerms.Cards

end
