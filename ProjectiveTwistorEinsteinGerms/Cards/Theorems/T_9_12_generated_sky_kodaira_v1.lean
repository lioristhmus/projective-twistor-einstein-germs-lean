module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/-- J.6, the original side of the mixed comparison. In every chart of
the retained affine sky the physical sky has precisely the stored Moser
coordinate. The contact Kodaira covector pulls back with the Hilbert
frame sign and the actual nonvanishing Moser and sky factors. The
neighborhood in the point variable may depend on the fibre. -/
def T_9_12_generated_sky_kodaira_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
    ∀ C : CalibratedAffineTuple K5Chart,
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      (∀ i j, C.O i j ⊆ (B.ray p ε).2.1 i j) →
      HasH5StoredSkyRestriction C (B.ray p ε) →
      let Y := B.Y p ε
      let E := storedEval Y true
      let S := W.ray p ε
      let e := P.physicalChart
      let F := W.frame p ε
      let γ := W.geodesic p ε
      let T := W.timeRadius
      let R := W.chartRadius
      AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (q : ℂ × ℂ) (l : K5Chart),
        AtlasInChart C.O (C.Q x a b q) l →
        let y := atlasCoord C.phi (C.Q x a b q) l
        let u := (-q.1,-q.2)
        let τ := skyTwist F γ T R e (hitTransition F γ T R e) (E x) (!a) (!b) u l
        let μ := Y (.moserMultiplier l false) y
        AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 (E x) (!a) (!b) u)
          (l,storedMoser Y l false y) ∧
        μ ≠ 0 ∧ τ ≠ 0 ∧
        ∀ v : MPt, μ * skyKod C.phi C.alpha C.Q x v a b q l =
          generationHilbertFrameSign l * (τ * metricPair (W.metric p ε (E x))
            ((F (E x)).mulVec (nullDir (!a,!b) u)) (fderiv ℂ E x v))

end ProjectiveTwistorEinsteinGerms.Cards
end
