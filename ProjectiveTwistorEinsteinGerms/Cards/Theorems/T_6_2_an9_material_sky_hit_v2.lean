module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2

/-!
# Statement card: joint analyticity of material sky branches for an original family (Section 6.2, AN9)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1277).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Joint analyticity of the material sky branch in every presentation chart for any original
physical family on its open parent amplitude disk. -/
def T_6_2_an9_material_sky_hit_v2 : Prop :=
  ∀ {Wfn : ConstructedPhysicalFamily} {Tb Tin : ℝ},
    IsOriginalPhysicalFamily Wfn Tb Tin →
    ∀ (P : GenerationPresentation) {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
      (i : K5Chart),
      AnalyticOnNhd ℂ
        (materialSkyBranch (an9Frame (Wfn P k a ha)) (an9Geodesic (Wfn P k a ha))
          (Wfn P k a ha).timeRadius (Wfn P k a ha).chartRadius (P.physicalChart i))
        (materialSkyDomain (a.base ×ˢ Metric.ball (0 : ℂ) Tin) (Wfn P k a ha).chartRadius)

end ProjectiveTwistorEinsteinGerms.Cards
