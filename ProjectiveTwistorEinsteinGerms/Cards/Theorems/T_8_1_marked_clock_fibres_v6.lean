module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_optical_frame_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

/-- In the selected metric scale, the incident clock itself is a
joint holomorphic coordinate on all short fibres through a moving
ray label. Its two Cauchy columns are (1,t), with the original
initial value. In a radial frame the same homogeneous coordinates
(c,d) give d X + (c - t d) D X at time t. The physical evaluation
(t,1) thus has exactly the point plane as kernel. -/
def T_8_1_marked_clock_fibres_v6 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Λ : ℂ} (C : CalibratedAffineTuple ι) (g : MetricField)
    (p : GenerationParam k) (a b : Bool) (z : R4Z) (i : ι) (N : Set (MPt × R4Z))
    (Q : GenerationParam k × (MPt × R4Z) → R4Y) (τ : GenerationParam k × (MPt × R4Z) → ℂ),
    IsCalibratedAffineObject Λ C → CalibratedAffineRecovers C g → C.e0 = 1 →
    AnalyticAt ℂ Q (p,(0,z)) → AnalyticAt ℂ τ (p,(0,z)) →
    N ∈ 𝓝 ((0 : MPt),z) →
    (∀ v ∈ N, AtlasInChart C.O (C.Q v.1 a b v.2) i ∧
      Q (p,v) = atlasCoord C.phi (C.Q v.1 a b v.2) i ∧ C.tau v.1 a b v.2 i = τ (p,v)) →
    let o := (p,(0,z))
    let A := fun v : GenerationParam k × (MPt × R4Z) => ((v.1,Q v),τ v)
    let w := Q o
    let t₀ := τ o
    ∃ (B : (GenerationParam k × R4Y) × ℂ → MPt × R4Z)
      (σ : (GenerationParam k × R4Y) × ℂ → ℂ) (ρ : ℝ) (F : Point → Matrix Index Index ℂ),
      0 < ρ ∧ IsRadialFrameOn g ρ F ∧
      (∀ᶠ v in 𝓝 o, B (A v) = v.2) ∧
      (∀ᶠ m in 𝓝 (A o), AnalyticAt ℂ B m ∧ A (m.1.1,B m) = m ∧
        σ m = C.e0 ∧ IsJointOpticalFrameV6 Prod.snd σ m) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball w δ,
        let η := fun t => (B ((p,y),t)).1
        let ξ := fun t => (B ((p,y),t)).2
        let D := ball t₀ δ
        let κ := fun t => metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t)
        J4IsParallelOpticalFunctional κ D (opticalCauchyJet (fun _ => (1 : ℂ))) ∧
        J4IsParallelOpticalFunctional κ D (opticalCauchyJet id) ∧
        (∀ a b : ℂ, ∀ u ∈ D, j4CurveTractorD g η
          (fun t => b • trX + (a - t*b) • trTheta (deriv η t)) u = 0) ∧
        ∀ t ∈ D,
          let v := (η t,ξ t)
          let l := deriv η t
          let l' := (F (η t))⁻¹.mulVec l
          let μ := i3SolderMat l'
          v ∈ N ∧ AnalyticAt ℂ B ((p,y),t) ∧
          A (p,v) = ((p,y),t) ∧ B (A (p,v)) = v ∧
          AtlasInChart C.O (C.Q v.1 a b v.2) i ∧ atlasCoord C.phi (C.Q v.1 a b v.2) i = y ∧
          C.tau v.1 a b v.2 i = t ∧
          AnalyticAt ℂ η t ∧ AnalyticAt ℂ ξ t ∧ η t ∈ ball (0 : Point) ρ ∧
          l ≠ 0 ∧ metricPair (g (η t)) l l = 0 ∧
          HasDerivAt (deriv η) (-christoffelAction g (η t) l l) t ∧
          κ t = 0 ∧ j4CurveTractorD g η (fun _ => trX) t = trTheta l ∧
          Module.finrank ℂ (j4OpticalPlane l) = 2 ∧
          trFormAt (g (η t)) (trI Λ) trX = C.e0 ∧
          trFormAt (g (η t)) (trI Λ) (trTheta l) = 0 ∧
          trX ∈ j4AffineSlice (g (η t)) (trI Λ) l ∧
          σ ((p,y),t) = C.e0 ∧ IsJointOpticalFrameV6 Prod.snd σ ((p,y),t) ∧
          j4IsNullWithUnit μ ∧
          (∀ c d : ℂ, (d,d*t+(c-t*d)) = (d,c) ∧
            d • i3ExteriorSquareOfTractor trX + (c-t*d) • i3ExteriorSquareOfTractor (trTheta l') =
              j4PencilMat μ d (c-t*d)) ∧
          j4PencilKer μ 1 (t-t*1) = j4PointPlaneOver ℂ ∧
          ∃ r α e f : Fin 2 → ℂ, μ = j4Outer2 r α ∧ j4IsPrimitiveVec2 r ∧
            dotProduct α e = 0 ∧ dotProduct α f = 1 ∧
            (!![e 0,f 0; e 1,f 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
            (∀ c d : ℂ, j4IsPrimitivePair c d →
              j4PencilLineOver e ≤ j4PencilKer μ d (c-t*d) ∧
              j4PencilKer μ d (c-t*d) ≤ j4PencilHyperplaneOver r e f) ∧
            ∀ K : Submodule ℂ (Fin 4 → ℂ), j4IsIntermediatePencilPlane r e f K ↔
              ∃ c d : ℂ, j4IsPrimitivePair c d ∧ K = j4PencilKer μ d (c-t*d)

end ProjectiveTwistorEinsteinGerms.Cards
end
