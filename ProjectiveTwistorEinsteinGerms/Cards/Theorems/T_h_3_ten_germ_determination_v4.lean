module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- H.3, L4665 and L4689. Ten fixed central observations determine analytic
germs of parametrized quadrics over the same base map. The same observations
detect first variations with the base fixed between the two families.
Compatibility is required only as a germ at each pair of representatives,
so moving the angular coordinates in their own affine charts is allowed. -/
def T_h_3_ten_germ_determination_v4 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (s : RelativeContactSeed B ι),
    let M := Fin 4 ⊕ Fin 6
    ∃ (a b : M → Bool) (z : M → ℂ × ℂ) (i : M → ι) (L : M → (Fin 5 → ℂ) →L[ℂ] ℂ),
      (∀ m, AtlasInChart (s.O 0) (s.sky (a m) (b m) (z m)) (i m)) ∧
      ∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
        (ρ : R → B), AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
        let Sky := Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)
        let read := fun (F : R → Sky) a b z i (r : R) =>
          atlasCoord (s.phi (ρ r)) (F r a b z) i
        let mark := fun (F : R → Sky) m (r : R) =>
          L m (read F (a m) (b m) (z m) (i m) r)
        let adm := fun (F : R → Sky) =>
          (∀ a b z, AtlasSame (s.O 0) (s.phi 0) (F 0 a b z) (s.sky a b z)) ∧
          (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
            (∀ᶠ p in 𝓝 ((0 : R),z), AtlasInChart (s.O (ρ p.1)) (F p.1 a b p.2) i) ∧
            AnalyticAt ℂ (fun p : R × (ℂ × ℂ) => read F a b p.2 i p.1) (0,z)) ∧
          ∀ a b z c d w, P1P1Same a b z c d w →
            ∀ᶠ r in 𝓝 0, AtlasSame (s.O (ρ r)) (s.phi (ρ r)) (F r a b z) (F r c d w)
        ∀ F G, adm F → adm G →
          (∀ v : R, (∀ m, fderiv ℂ (mark F m) 0 v = fderiv ℂ (mark G m) 0 v) →
            ∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
              fderiv ℂ (read F a b z i) 0 v = fderiv ℂ (read G a b z i) 0 v) ∧
          ((∀ m, mark F m =ᶠ[𝓝 0] mark G m) →
            ∀ a b z, ∀ᶠ p in 𝓝 ((0 : R),z),
              AtlasSame (s.O (ρ p.1)) (s.phi (ρ p.1)) (F p.1 a b p.2) (G p.1 a b p.2))

end ProjectiveTwistorEinsteinGerms.Cards
