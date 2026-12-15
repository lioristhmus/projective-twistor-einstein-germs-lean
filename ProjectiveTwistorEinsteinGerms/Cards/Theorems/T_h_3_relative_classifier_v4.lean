module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- H.3 L4665, L4689–4691. For the given four-dimensional incidence,
an arbitrary holomorphic family parametrized on the ordered quadric through
the same marked central sky has a holomorphic classifying map. On one
neighbourhood both supports have the same image in the original ambient
fibre. The point map is unique even among continuous germs through zero.
The input parametrizations need neither a gauge condition nor a bound in
any chosen cochain norm. -/
def T_h_3_relative_classifier_v4 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι)
    (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = s.sky →
    IsSkyAt (s.O 0) (s.phi 0) (s.alpha 0) (s.c 0) (fun x => Q (0,x)) 0 →
    (∀ᶠ t in 𝓝 (0 : B × MPt), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t)) →
    (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i → s.HolAt Q a b 0 z i) →
    let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
    (∀ᶠ t in 𝓝 (0 : (B × MPt) × MPt),
      (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
        (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2) →
    ∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
      (ρ : R → B) (F : R → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
      AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
      (∀ a b z, AtlasSame (s.O 0) (s.phi 0) (F 0 a b z) (s.sky a b z)) →
      (∀ᶠ r in 𝓝 0, IsSkyChartCompatible (s.O (ρ r)) (s.phi (ρ r)) (F r)) →
      (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
        (∀ᶠ p in 𝓝 ((0 : R),z), AtlasInChart (s.O (ρ p.1)) (F p.1 a b p.2) i) ∧
        AnalyticAt ℂ (fun p : R × (ℂ × ℂ) =>
          atlasCoord (s.phi (ρ p.1)) (F p.1 a b p.2) i) (0,z)) →
      let image := fun (x : R → MPt) (r : R) =>
        (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r))
          (F r a b z) (Q (ρ r,x r) c d w)) ∧
        (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r))
          (Q (ρ r,x r) a b z) (F r c d w))
      ∃ x : R → MPt, AnalyticAt ℂ x 0 ∧ x 0 = 0 ∧ (∀ᶠ r in 𝓝 0, image x r) ∧
        ∀ y : R → MPt, ContinuousAt y 0 → y 0 = 0 →
          (∀ᶠ r in 𝓝 0, image y r) → y =ᶠ[𝓝 0] x

end ProjectiveTwistorEinsteinGerms.Cards
