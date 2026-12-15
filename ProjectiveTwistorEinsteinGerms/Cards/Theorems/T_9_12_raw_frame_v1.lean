module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_raw_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- On each original parent every point has a frame realizing both
ordered rulings and the normalized vertical pairing in that same frame.
At the marked origin the frame can be taken to be the given identity.
The conclusion is pointwise and makes no regularity claim for a choice
of frames. See Definition 5.6, Appendix D.7 and the retained skies in H.4. -/
def T_9_12_raw_frame_v1 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι},
    IsIndependentOperatorObjectV2 Λ O →
    ∀ Z : Set MPt, IsOpen Z → 0 ∈ Z → IsPreconnected Z →
    (∀ a b, IsAtlasHolOn O.OY O.phiY (Z ×ˢ Set.univ)
      (fun q : MPt × (ℂ × ℂ) => O.Q q.1 a b q.2)) →
    (∀ y ∈ Z, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q y) →
    (∀ y ∈ Z, Thm912LiftAtV1 (opToCalibratedAffine O) y) →
    h1ProjectiveExtensionOn (opToCalibratedAffine O) Z →
    ∀ x ∈ Z, ∃ e : MPt ≃L[ℂ] MPt,
      Thm912RawParentV1 O x Z e ∧ (x = 0 → e = ContinuousLinearEquiv.refl ℂ MPt)

end ProjectiveTwistorEinsteinGerms.Cards
end
