module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The same prescribed tensor is used on every null ray, even before
the admission test. On admission the two transported forms live on
the same holomorphic flagged bundle, including at zero label. -/
def T_j_2_regular_selected_descent_v6 : Prop :=
  ∀ (ι : Type) (D : I2ProjectiveInfinityData ι), J2IsRegularAffineDomain D →
    let C := i2ToCalibratedAffine D
    ∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = metric ∧
      (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
      ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
        let L := normalProlongationLambda (normalRescaledMetric g ω) ω
        (∀ᶠ x in 𝓝 (0 : Point), j2SelectedCovV6 g ω x = i3InfinityCov (L x / 6)) ∧
        let Φ := j2SelectedCovV6 g ω
        ∀ δ : ℝ, 0 < δ →
          ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
            (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
            let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
            let φ := hitTransition F γ Tm r e
            let U := fun i => canonChart r (e i)
            let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
            let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
            IsHitFlowData g F γ ρ₀ r K Tm ∧
            IsRadialFrameOn g ρ₀ F ∧
            IsHitTransition F γ Tm r e φ ∧
            IsHoloAtlas 5 U O_hit φ ∧
            r ≤ δ / 4 ∧
            (∀ x k t, ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < δ) ∧
            (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
              (flowDom r K Tm)) ∧
            (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
              J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
                (fun t => j2RegularLTConnV6 g F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t)) ∧
            (I2IsAdmittedProjectiveInfinity (L 0) D ↔
              ∀ᶠ x in 𝓝 (0 : Point), ∀ k : Point, ‖k‖ < K → metricPair (g x) k k = 0 →
                ∀ᶠ t in 𝓝 (0 : ℂ), Φ (γ x k t) = j3PullbackTwoForm (P_LT x k t) (Φ x)) ∧
            (I2IsAdmittedProjectiveInfinity (L 0) D →
              IsMarkedEinsteinGerm (L 0) g ∧
              (∀ x : Point, ‖x‖ < r → L x = L 0 ∧ Φ x = i3InfinityCov (L 0 / 6)) ∧
              (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
                J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
                  (fun t => j6EinsteinLTConn (L 0) g F (γ x k t) (deriv (γ x k) t)) (P_LT x k) ∧
                ∀ t : ℂ, ‖t‖ < Tm →
                  Φ (γ x k t) = j3PullbackTwoForm (P_LT x k t) (Φ x) ∧
                  j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (L 0 / 6)) = i3InfinityCov (L 0 / 6) ∧
                  j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (L 0 / 6)) =
                    i3InfinityContra (L 0 / 6)) ∧
              ∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
                Φ (hitBase j (φ i j w)) = j3PullbackTwoForm (T_LT i j w) (Φ (hitBase i w)) ∧
                j3PullbackTwoForm (T_LT i j w) (i3InfinityCov (L 0 / 6)) = i3InfinityCov (L 0 / 6) ∧
                j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra (L 0 / 6)) =
                  i3InfinityContra (L 0 / 6)) ∧
            J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
            (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
              let w' := φ i j w
              let κ_i := p1Spinor i.1 (w 3)
              let π_i := p1Spinor i.2 (w 4)
              let κ_j := p1Spinor j.1 (w' 3)
              let π_j := p1Spinor j.2 (w' 4)
              (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = hitSpeed F γ Tm e φ i j w ∧
                (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧
                Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
              (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) =
                (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
              (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) =
                (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
              (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) =
                (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
              ∀ v : MPt,
                j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i))
                  (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v =
                (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
            ∀ x : Point, ‖x‖ < r / 5 →
              let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
                let br := skyBranch F γ Tm r x (a, b) z
                P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2
              let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
                (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
              let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
                Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
              (∀ a b : Bool, ∀ p q : Fin 4, DifferentiableOn ℂ (fun z => Ex a b z p q)
                {z : ℂ × ℂ | ‖z.1‖ < 5 / 4 ∧ ‖z.2‖ < 5 / 4}) ∧
              (∀ a b : Bool, ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
                let br := skyBranch F γ Tm r x (a, b) z
                let w := br.1
                let s_x := br.2.1
                let κ_w := p1Spinor a (w 3)
                let π_w := p1Spinor b (w 4)
                let μ := i3SolderMat (nullDir (a, b) z)
                (Ex a b z).det = 1 ∧
                LinearIndependent ℂ (fun m : Fin 4 => (Ex a b z).mulVec (j2SkyTrivialBasis m a b z)) ∧
                ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0 ∧
                (Matrix.toLin' (Ex a b z) '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) =
                  (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
                (Matrix.toLin' (Ex a b z) '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
                  (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
                (Matrix.toLin' ((Ex a b z)⁻¹).transpose ''
                    (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
                  (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
                ℓ_x a b z ∈ j2FlagLine π_w ∧
                α_x a b z ∈ j2FlagAnnLine κ_w ∧
                (∀ v : MPt, j2FlagLinePairing (ℓ_x a b z) (α_x a b z) v =
                  s_x * rayKodModel κ_w π_w v) ∧
                ∀ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
                  Module.finrank ℂ (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) = 2 ∧
                  (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ : Set (Fin 4 → ℂ)) =
                    (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (Ex a b z)
                      (j4PencilMat μ c₁ c₂))) : Set (Fin 4 → ℂ)) ∧
                  j2FlagLine π_w ≤ j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ∧
                  j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ≤ j2FlagHyperplane κ_w) ∧
              (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
                ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
                P1P1Same a b z a' b' z' →
                let w := (skyBranch F γ Tm r x (a, b) z).1
                w ∈ O_hit (a, b) (a', b') ∧
                T_LT (a, b) (a', b') w * Ex a b z = Ex a' b' z' ∧
                ∀ (μ : Matrix (Fin 2) (Fin 2) ℂ) (c₁ c₂ : ℂ),
                  Submodule.map (Matrix.toLin' (T_LT (a, b) (a', b') w))
                    (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) =
                    j6TransportedPencilPlane (Ex a' b' z') μ c₁ c₂) ∧
              (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
                let w := (skyBranch F γ Tm r x (false, b) z).1
                (T_LT (false, b) (true, b) w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧
                Matrix.vecMul (α_x false b z) (T_LT (false, b) (true, b) w)⁻¹ =
                  z.1 • α_x true b (z.1⁻¹, z.2)) ∧
              (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
                let w := (skyBranch F γ Tm r x (a, false) z).1
                (T_LT (a, false) (a, true) w).mulVec (ℓ_x a false z) =
                  z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧
                Matrix.vecMul (α_x a false z) (T_LT (a, false) (a, true) w)⁻¹ =
                  α_x a true (z.1, z.2⁻¹))

end ProjectiveTwistorEinsteinGerms.Cards

end
