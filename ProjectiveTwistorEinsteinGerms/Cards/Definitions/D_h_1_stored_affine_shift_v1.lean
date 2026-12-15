module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- The actual translation read at zero in the original stored affine map. -/
def h1StoredAffineShiftV1 (Y : StoredRayTuple ℂ) (i j : K5Chart) (y : P9Pt) : ℂ :=
  Y (.affine i j (Fin.last 5)) (y,0)

/-- The joint analytic parent of the zero-affine-height evaluations. -/
def h1StoredAffineShiftParentV1 {k : ℕ} (B : AnalyticGenerationNormalization k)
    (i j : K5Chart) : Set (GenerationParam k × ℂ × P9Pt) :=
  {s | s.1 ∈ B.nearby ∧ s.2.1 ∈ ball 0 B.Tc ∧
    (s.2.2, (0 : ℂ)) ∈ B.D.parent (.affine i j (Fin.last 5))}

end ProjectiveTwistorEinsteinGerms.Cards

end
