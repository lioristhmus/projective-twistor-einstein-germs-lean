module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2

/-!
# Statement Card: Joint Analyticity of Material Sky Branches for a Single Witness (Track 6.2-U)

Single-witness, arbitrary-radius (`1 < Tb < Tin`) counterpart of `T_6_2_an9_material_sky_hit_v2`,
accepting any `W : CartanGenerationWitness k` satisfying `IsProp61AnalyticWitness P a Tb Tin W`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1276).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Joint analyticity of the material sky branch in every presentation chart for any single
Proposition 6.1 analytic witness `W` on its open parent amplitude disk `ball 0 Tin`. -/
def T_6_2_material_sky_single_witness_v1 : Prop :=
  ∀ (Tb Tin : ℝ) (P : GenerationPresentation) {k : ℕ} (a : GenerationInput k),
    IsGenerationInput a →
    ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
      ∀ (i : K5Chart),
        AnalyticOnNhd ℂ
          (materialSkyBranch (an9Frame W) (an9Geodesic W)
            W.timeRadius W.chartRadius (P.physicalChart i))
          (materialSkyDomain (a.base ×ˢ Metric.ball (0 : ℂ) Tin) W.chartRadius)

end ProjectiveTwistorEinsteinGerms.Cards

end
