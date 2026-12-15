module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_adapted_artin_graph_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_ideal_sections

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

noncomputable section

variable {X E ι κ A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Fintype κ] [DecidableEq κ] [CommRing A] [Algebra ℂ A]
  {H : D1AnalyticAtlas X (E × (κ → ℂ)) ι} {Q : Set X}
  {P : D1AdaptedGraphCharts H Q} {residue : A →ₐ[ℂ] ℂ}

/-- The ideal of actual shifted normal equations on one ambient chart. -/
def d1_artinGraphPatchIdeal (G : D1ArtinGraphPatch A P residue) (i : ι) (x : P.patch i) :
    Ideal (H.ArtinStalk A x.1) :=
  Ideal.span (Set.range fun k => (G.equation i k).val x)

/-- The ambient chart transition used to compare two normalized embedded graphs.
It compares the same intrinsic stalk, written in the two given coordinates. -/
def d1_adaptedArtinTransition (A : Type) [CommRing A] [Algebra ℂ A]
    (P : D1AdaptedGraphCharts H Q) (i j : ι) (x : X) (hi : x ∈ P.patch i)
    (hj : x ∈ P.patch j) (hx : x ∈ Q) :
    (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Ambient) ≃ₐ[A]
      (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) j x).Ambient) :=
  (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx).symm.trans
    (d1_adaptedArtinStalkEquiv A P j ⟨x, hj⟩ hx)

/-- Compatibility of the corrected graph ideals on actual chart overlaps. -/
def D1CompatibleArtinGraphPatch (G : D1ArtinGraphPatch A P residue) : Prop :=
  ∀ (i j : ι) (x : X) (hi : x ∈ P.patch i) (hj : x ∈ P.patch j) (hx : x ∈ Q),
    RingHom.ker (G.graph i ⟨x, hi⟩ hx).extend.toRingHom =
      (RingHom.ker (G.graph j ⟨x, hj⟩ hx).extend.toRingHom).comap
        (d1_adaptedArtinTransition A P i j x hi hj hx).toAlgHom.toRingHom

/-- The ideal used to define the embedded lift at each point of the ambient. -/
def d1_gluedArtinGraphIdeal (G : D1ArtinGraphPatch A P residue) (x : X) :
    Ideal (H.ArtinStalk A x) :=
  H.artinGluedStalk A (d1_artinGraphPatchIdeal G) x

end

end ProjectiveTwistorEinsteinGerms.Cards
