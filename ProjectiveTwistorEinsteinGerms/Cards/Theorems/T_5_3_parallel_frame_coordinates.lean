module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- In a parallel frame, the ordinary derivative of the components of a
field is the vector of components of its covariant derivative. -/
def T_5_3_parallel_frame_coordinates : Prop :=
  ∀ (g : MetricField) (f v : ℂ → Point) (H : ℂ → Matrix Index Index ℂ) (T : ℝ),
    (∀ t : ℂ, ‖t‖ < T → (H t).det ≠ 0 ∧ ∀ j : Index,
      HasDerivAt (fun s => (H s).col j) (-christoffelAction g (f t) (v t) ((H t).col j)) t) →
    ∀ (U : ℂ → Point) (t : ℂ) (B : Point), ‖t‖ < T →
    HasDerivAt U (B - christoffelAction g (f t) (v t) (U t)) t →
    HasDerivAt (fun s => (H s)⁻¹.mulVec (U s)) ((H t)⁻¹.mulVec B) t

end ProjectiveTwistorEinsteinGerms.Cards
