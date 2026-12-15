module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

abbrev H1StoredSkyBaseV1 (k : ℕ) := (GenerationParam k × ℂ) × MPt

def h1StoredLaunchMapV1 {k : ℕ} (B : AnalyticGenerationNormalization k) (i : K5Chart)
    (s : H1StoredSkyBaseV1 k × K5Dir) : K5Dir :=
  let z := generationLaunchLabel (B.Y s.1.1.1 s.1.1.2) i s.1.2 s.2
  ![z.1,z.2]

def h1StoredSkyGraphV1 {k : ℕ} (B : AnalyticGenerationNormalization k) (i : K5Chart)
    (s : H1StoredSkyBaseV1 k × K5Dir) : ℂ :=
  B.Y s.1.1.1 s.1.1.2 (.graph i) (s.1.2,s.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
