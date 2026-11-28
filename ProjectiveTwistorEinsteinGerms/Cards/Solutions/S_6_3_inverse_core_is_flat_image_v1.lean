module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_core_is_flat_image
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- The two presentations of the retained sky point use different
coordinates. In the physical chart the angles occupy slots 3 and 4. -/
private theorem inverseCoreIsFlatImage (i : K5Chart) (w : P9Pt)
    (hw : w ∈ StoredSkyCore (.moser i true 0)) :
    ∃ z, CompactModelSky z ∧ generationFlatToPhysical z = w := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hw
  let z : P9Pt := ![0,0,-w 3,0,-w 4]
  refine ⟨z,⟨⟨rfl,rfl,rfl⟩,?_,?_⟩,?_⟩
  · simpa [z] using h3
  · simpa [z] using h4
  · funext j
    fin_cases j <;> simp [generationFlatToPhysical,z,h0,h1,h2]

/-- The card `T_6_3_inverse_core_is_flat_image`. -/
theorem S_6_3_inverse_core_is_flat_image_v1 :
    T_6_3_inverse_core_is_flat_image := by
  unfold T_6_3_inverse_core_is_flat_image
  intro i w hw
  exact @inverseCoreIsFlatImage i w hw

end ProjectiveTwistorEinsteinGerms.Cards
