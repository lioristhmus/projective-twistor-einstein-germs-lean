module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- H.3, lines 4649–4665. Center the four point directions on the
prescribed holomorphic maps, including their ordered angular coordinates.
The four original contact observations detect all vertical directions. -/
def T_h_3_centered_slice_v6 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (S : B → RawCentralContactSeed ι),
    S 0 = s.central →
    (∀ᶠ b in 𝓝 0, (S b).O = s.O b ∧ (S b).phi = s.phi b) →
    (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
      (∀ᶠ p in 𝓝 ((0 : B),z), AtlasInChart (s.O p.1) ((S p.1).sky a b p.2) i) ∧
      AnalyticAt ℂ (fun p : B × (ℂ × ℂ) =>
        atlasCoord (s.phi p.1) ((S p.1).sky a b p.2) i) (0,z)) →
    ∃ Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
    (∀ b, Q (b,0) = (S b).sky) ∧
    (∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b z i,
      AtlasInChart (s.O t.1) (Q t a b z) i → s.HolAt Q a b t z i) ∧
    (∀ᶠ t in 𝓝 (0 : B × MPt), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t)) ∧
    let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
    ∀ v : MPt, (∀ j i, AtlasInChart (s.O 0) (s.sky false false (grid j)) i →
      skyKod (s.phi 0) (s.alpha 0) (fun u => Q (0,u)) 0 v false false (grid j) i = 0) → v = 0

end ProjectiveTwistorEinsteinGerms.Cards
