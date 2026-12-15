module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_hausdorff_open_germ_restriction_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- The moving original chart domain used in the exact open quotient, before contact shrinking. -/
def h4c2dActualGermChartV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω : Set (H1PassiveParameterV1 k)) (i : ι) : Set (H1PassiveParameterV1 k × P9Pt) :=
  {x | x.1 ∈ Ω ∧ x.2 ∈ (O x.1.1 x.1.2).UY i}

/-- The original transition retains its actual parameter and contact-coordinate formula. -/
def h4c2dActualGermStepV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (i j : ι) (x : H1PassiveParameterV1 k × P9Pt) : H1PassiveParameterV1 k × P9Pt :=
  (x.1, (O x.1.1 x.1.2).phiY i j x.2)

/-- The cap in the original coordinate space: keep exactly the chart points whose
images in the exact quotient lie in the supplied open germ. -/
def h4c2dActualGermCapV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω : Set (H1PassiveParameterV1 k))
    (r : Setoid (Sigma fun i : ι => ↥(h4c2dActualGermChartV1 O Ω i)))
    (W : Set (Quotient r)) (i : ι) : Set (H1PassiveParameterV1 k × P9Pt) :=
  {x | ∃ hx : x ∈ h4c2dActualGermChartV1 O Ω i,
    h4c2dGermQuotientChartV1 r i ⟨x, hx⟩ ∈ W}

/-- Induced overlap in the original coordinates: a source cap point lies in the old
overlap and its actual transition value lies in the target cap. -/
def h4c2dActualGermOverlapV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω : Set (H1PassiveParameterV1 k))
    (r : Setoid (Sigma fun i : ι => ↥(h4c2dActualGermChartV1 O Ω i)))
    (W : Set (Quotient r)) (i j : ι) : Set (H1PassiveParameterV1 k × P9Pt) :=
  {x | x ∈ h4c2dActualGermCapV1 O Ω r W i ∧
    x.2 ∈ (O x.1.1 x.1.2).OY i j ∧
    h4c2dActualGermStepV1 O i j x ∈ h4c2dActualGermCapV1 O Ω r W j}

end ProjectiveTwistorEinsteinGerms.Cards
end
