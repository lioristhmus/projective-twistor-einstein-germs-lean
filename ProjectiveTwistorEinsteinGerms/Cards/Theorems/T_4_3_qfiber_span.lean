module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The `M`-components of the `q`-fiber directions span `T_x M` (manuscript 613–615, R10–R13:
the projected ray lines are the kernels of the first-jet evaluations and give the complete
Segre null quadric). For a sky incidence and every `x` near the mark: the vectors `v` such that
`(v, w)` is killed by the derivative at `(x, z)` of the chart-`i` coordinates of
`(y, z') ↦ Q y a b z'`, for some sky point `(a, b, z)`, some `w`, and some chart `i` that
contains the image of a whole neighborhood of `(x, z)` and in which these coordinates are
complex differentiable at `(x, z)`, span `MPt`. -/
def T_4_3_qfiber_span : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), Submodule.span ℂ {v : MPt | ∃ (a b : Bool) (z : ℂ × ℂ) (i : ι)
      (w : ℂ × ℂ), (∀ᶠ p in nhds (x, z), AtlasInChart O (Q p.1 a b p.2) i) ∧
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) (x, z) ∧
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) (x, z) (v, w) = 0} = ⊤

end ProjectiveTwistorEinsteinGerms.Cards
