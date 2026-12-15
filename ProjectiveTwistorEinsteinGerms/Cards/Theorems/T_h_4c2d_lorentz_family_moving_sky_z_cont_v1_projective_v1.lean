module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.3x-C: Moving Sky Continuity in Affine Sky Coordinates
(`T_h_4c2d_lorentz_family_moving_sky_z_cont_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; single public
proposition; `set_option autoImplicit false`).

At every parameter `p_c` with `(p_c, 0)` in the compact point core of a relative bounded
independent family `F` (Def. H.1 L4557–4567):
1. for every affine sky chart `(ab1, ab2)` and every `z₀ : ℂ²` whose sky point `Q_{p_c}(0, ab, z₀)`
   lies in chart `i`, nearby `(p, z)` stay in chart `i`, and the contact coordinate
   `(p, z) ↦ atlasCoord (O p).phiY ((O p).Q 0 ab z) i` is continuous at `(p_c, z₀)`;
2. two affine representatives of the same point of `ℙ¹ × ℙ¹` (`P1P1Same`) have the same chart
   membership and the same contact coordinate in every chart.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology

/-- S3 Helper S3.3x-C: moving sky continuity in `(p, z)` and `P1P1Same` invariance of sky
coordinates at point-core parameters. -/
def T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p_c : H1PassiveParameterV1 k),
    (p_c, (0 : MPt)) ∈ F.base.pointCore →
    (∀ (ab1 ab2 : Bool) (z₀ : ℂ × ℂ) (i : ι),
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z₀) i →
      (∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p_c, z₀),
        AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) i) ∧
      ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) =>
        atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) i) (p_c, z₀)) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (i : ι),
      P1P1Same ab1 ab2 z ab1' ab2' z' →
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i →
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1' ab2' z') i ∧
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1' ab2' z') i =
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i)

end ProjectiveTwistorEinsteinGerms.Cards

end
