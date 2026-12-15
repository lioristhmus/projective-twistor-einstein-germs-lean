module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- A separated holomorphic contact atlas over a neighbourhood of zero,
with a single ordered polarized Legendrian sky in the central fibre.
The graph condition is relative closedness inside the product of the two
chart domains over the base. No map of the sky is specified away from zero. -/
structure RelativeContactSeed (B ι : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] where
  V : Set B
  op : IsOpen V
  zero : (0 : B) ∈ V
  U : B → ι → Set (Fin 5 → ℂ)
  O : B → ι → ι → Set (Fin 5 → ℂ)
  phi : B → ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)
  alpha : B → ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)
  c : B → ι → ι → (Fin 5 → ℂ) → ℂ
  atlas : ∀ b ∈ V, IsHoloAtlas 5 (U b) (O b) (phi b)
  contact : ∀ b ∈ V, IsHoloContact (U b) (O b) (phi b) (alpha b) (c b)
  overlap : ∀ i j, IsOpen {p : B × (Fin 5 → ℂ) | p.1 ∈ V ∧ p.2 ∈ O p.1 i j}
  transition : ∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => phi p.1 i j p.2)
    {p | p.1 ∈ V ∧ p.2 ∈ O p.1 i j}
  form : ∀ i, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => alpha p.1 i p.2)
    {p | p.1 ∈ V ∧ p.2 ∈ U p.1 i}
  multiplier : ∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => c p.1 i j p.2)
    {p | p.1 ∈ V ∧ p.2 ∈ O p.1 i j}
  separated : ∀ b ∈ V, ∀ i j, ∀ x ∈ U b i, ∀ y ∈ U b j,
    ¬ (x ∈ O b i j ∧ phi b i j x = y) →
    ∀ᶠ p in 𝓝 (b,x,y), ¬ (p.2.1 ∈ O p.1 i j ∧ phi p.1 i j p.2.1 = p.2.2)
  sky : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)
  holomorphic : ∀ a b, IsAtlasHolOn (O 0) (phi 0) Set.univ (sky a b)
  compatible : IsSkyChartCompatible (O 0) (phi 0) sky
  embedded : IsSkyEmbedding (O 0) (phi 0) sky
  legendrian : ∀ a b z i, AtlasInChart (O 0) (sky a b z) i → ∀ w : ℂ × ℂ,
    alpha 0 i (atlasCoord (phi 0) (sky a b z) i)
      (fderiv ℂ (fun z' => atlasCoord (phi 0) (sky a b z') i) z w) = 0
  polarized : ∃ s, IsSkyLineSection (O 0) (phi 0) (c 0) sky (-1) (-1) s ∧
    SkyNowhereZero (O 0) sky s

namespace RelativeContactSeed

variable {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (s : RelativeContactSeed B ι)

/-- Restriction to the fibre over zero, keeping the marked parametrization. -/
def central : RawCentralContactSeed ι where
  U := s.U 0
  O := s.O 0
  phi := s.phi 0
  alpha := s.alpha 0
  c := s.c 0
  sky := s.sky
  atlas := s.atlas 0 s.zero
  contact := s.contact 0 s.zero
  holomorphic := s.holomorphic
  compatible := s.compatible
  embedded := s.embedded
  legendrian := s.legendrian
  polarized := s.polarized

/-- In the chosen coordinates, the passive parameter is retained. -/
abbrev changeChart (i j : ι) (p : B × (Fin 5 → ℂ)) := s.phi p.1 i j p.2

/-- Joint holomorphy in one specified original chart. -/
def HolAt (Q : (B × MPt) → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (a b : Bool) (t : B × MPt) (z : ℂ × ℂ) (i : ι) : Prop :=
  (∀ᶠ p in 𝓝 (t,z), AtlasInChart (s.O p.1.1) (Q p.1 a b p.2) i) ∧
  AnalyticAt ℂ (fun p : (B × MPt) × (ℂ × ℂ) =>
    atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i) (t,z)

end RelativeContactSeed
end ProjectiveTwistorEinsteinGerms.Cards
