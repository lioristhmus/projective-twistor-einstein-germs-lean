module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Regular normality of the canonical tractor connection and the recovered metric (manuscript
549, 601). For a marked Einstein germ `g`, at every point `x` near the mark, the frame data
`A = trConnCLM Λ g` (the canonical tractor connection in coordinate components), `ιI = I`,
`ξ = X` and `Hm y = trFormMatAt (g y)` (the coordinate tractor form `σρ' + ρσ' + g_y(μ, μ')`)
satisfy `IsRegularNormalAt Λ`, and the recovered metric `rayMetric` equals `g x`. (This is
about the data `(A, ιI, ξ, Hm)` only; the frame conditions `IsRayFrameAt`, which involve the
sky family, are not included.) -/
def T_4_2_tractor_normal_core : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∀ᶠ x in 𝓝 (0 : Point),
      IsRegularNormalAt Λ (trConnCLM Λ g) (fun _ => trI Λ) (fun _ => trX)
        (fun y => trFormMatAt (g y)) x ∧
      rayMetric (trConnCLM Λ g) (fun _ => trX) (fun y => trFormMatAt (g y)) x = g x

end ProjectiveTwistorEinsteinGerms.Cards
