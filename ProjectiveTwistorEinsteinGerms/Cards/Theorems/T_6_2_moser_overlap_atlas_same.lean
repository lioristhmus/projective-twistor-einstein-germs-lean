module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_moser_overlap_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option autoImplicit false

/-- For two representatives in the respective chart sources, the conjugated
transition identifies them exactly when the physical transition identifies
their forward images. The required inverse is the same left inverse used
in the conjugated transition. -/
def T_6_2_moser_overlap_atlas_same : Prop :=
  ∀ (ι : Type) (V : ι → Set P9Pt) (O : ι → ι → Set P9Pt)
    (φ : ι → ι → P9Pt → P9Pt) (M J : ι → P9Pt → P9Pt),
    (∀ i x, x ∈ V i → J i (M i x) = x) →
    ∀ (v w : ι × P9Pt), v.2 ∈ V v.1 → w.2 ∈ V w.1 →
      let S := fun i j => moserConjugateOverlap V (O i) (φ i j) (M i) i j (M j)
      let ψ := fun i j x => J j (φ i j (M i x))
      let forward := fun (p : ι × P9Pt) => (p.1,M p.1 p.2)
      AtlasSame S ψ v w ↔ AtlasSame O φ (forward v) (forward w)

end ProjectiveTwistorEinsteinGerms.Cards
