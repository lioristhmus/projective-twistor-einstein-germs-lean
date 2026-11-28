module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_is_open_material_sky_domain

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology BigOperators

private theorem isOpen_materialSkyDomain {E : Type} [TopologicalSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (r : ℝ) : IsOpen (materialSkyDomain Ω r) := by
  exact (hΩ.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.snd.fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.snd.snd.norm continuous_const)))

/-- The card `T_6_3_is_open_material_sky_domain`. -/
theorem S_6_3_is_open_material_sky_domain_v1 :
    T_6_3_is_open_material_sky_domain := by
  unfold T_6_3_is_open_material_sky_domain
  intro E x_2 Ω hΩ r
  exact @isOpen_materialSkyDomain E x_2 Ω hΩ r

end ProjectiveTwistorEinsteinGerms.Cards
