module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The three scalar graph observations at the prescribed angles and the
normal transverse coordinate determine the same re-hit base jet at adjacent
degrees once their spatial germs agree at the compared order. -/
def T_9_7_adjacent_rehit_basepoint_from_incidence_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
  ∀ (i : K5Chart) (z : P9Pt) (N : ℕ)
    (g g' : ℂ → MPt → K5Dir → ℂ) (χ χ' : ℂ → MPt → MPt)
    (X X' : ℂ → MPt),
    let q : K5Dir := ![z 2, z 4]
    let a := (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
    let x₀ := ft2RayBase i z
    let obs := fun (g : ℂ → MPt → K5Dir → ℂ) (χ : ℂ → MPt → MPt) (p : ℂ × MPt) =>
      let y := k5Jet1 (g p.1 p.2) q
      ![y 0, y 1, y 3, χ p.1 p.2 a]
    let F := obs g χ
    let G := obs g' χ'
    AnalyticAt ℂ F (0, x₀) → AnalyticAt ℂ G (0, x₀) →
    (∀ᶠ x in 𝓝 x₀, k5Jet1 (g 0 x) q = k5Jet1 (ft2FlatScalar i x) q ∧ χ 0 x = x) →
    AnalyticAt ℂ X 0 → AnalyticAt ℂ X' 0 → X 0 = x₀ → X' 0 = x₀ →
    (∀ᶠ x in 𝓝 x₀, jetTruncVec N (fun ε => F (ε, x)) = jetTruncVec N (fun ε => G (ε, x))) →
    jetTruncVec N (fun ε => F (ε, X ε)) = jetTruncVec N (fun ε => G (ε, X' ε)) →
    jetTruncVec N X = jetTruncVec N X'

end ProjectiveTwistorEinsteinGerms.Cards

end
