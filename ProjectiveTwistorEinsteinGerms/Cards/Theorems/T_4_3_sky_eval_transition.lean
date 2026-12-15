module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Evaluation of six untwisted sky sections respects the original
bundle transition when both the spin chart and the ray chart are changed.
The two angular arguments are identified by the embedding of the actual
sky, and their evaluation uses the supplied transitions. -/
def T_4_3_sky_eval_transition : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (E : Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)),
    IsHoloAtlas 5 U O φ → IsSkyChartCompatible O φ Q → IsSkyEmbedding O φ Q →
    (∀ k, IsSkyVecSection O φ G Q 0 0 (E k)) →
    ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ) (i j : ι) (y y' : Fin 5 → ℂ),
      AtlasSame O φ (Q a b z) (i,y) → AtlasSame O φ (Q a' b' z') (j,y') →
      AtlasSame O φ (i,y) (j,y') →
      Matrix.of (fun l k => E k a' b' z' j l) =
        G i j y * Matrix.of (fun l k => E k a b z i l)

end ProjectiveTwistorEinsteinGerms.Cards
