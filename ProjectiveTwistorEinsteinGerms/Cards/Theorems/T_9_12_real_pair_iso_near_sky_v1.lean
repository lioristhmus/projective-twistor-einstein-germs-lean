module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_normalized_paste_v2

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- G.5, H.4 and J.6–7, fixed-mark comparison step for Theorem 9.12.
Compare a rooted representative with the chosen leg over the two original
roots, for the same base germ and trivial spin. Each refinement has a
calibrated map back over the identity. The common refinement restricts
the supplied representative literally and transports the chosen leg by
chart changes, with no global overlap requirement on the supplied charts. -/
def T_9_12_real_pair_iso_near_sky_v1 : Prop :=
  ∀ (Λ : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀] {m n : ℕ}
    (O : IndependentOperatorTuple ι) (Q : IndependentOperatorTuple κ)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q 0)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (L : J6eFixedMarkLegData Λ O Q)
    (R : IndependentOperatorTuple (Fin m)) (S : IndependentOperatorTuple (Fin n))
    (r : Fin m → ι) (t : Fin n → κ)
    (c : OpPhysicalComparison (Fin m) (Fin n)),
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ Q →
    IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q) h →
    IsValidJ6eFixedMarkLegData Λ O Q h g oldS oldT L →
    IsIndependentOperatorObjectV2 Λ R → IsIndependentOperatorObjectV2 Λ S →
    IsOpFiniteRefinementV2 O R r → IsOpFiniteRefinementV2 Q S t →
    (∃ h_from : CalibratedAffineHom (Fin m) ι, h_from.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from) →
    (∃ h_from : CalibratedAffineHom (Fin n) κ, h_from.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine S) (opToCalibratedAffine Q) h_from) →
    c.spin = 1 → c.affHom.base =ᶠ[𝓝 (0 : MPt)] h.base →
    ∀ (hc0 : c.affHom.base 0 = 0),
    (∃ (k1 k2 : ℕ)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ : MPt => R)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a))
      (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ : MPt => S)
        (fun _ => c.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ S.modDom (c.affHom.base 0) b)),
      j6eRefRootSliceAnchoredTo r oldS C1 ∧
      j6eRefRootSliceAnchoredTo t oldT (hc0 ▸ C2) ∧
      IsRootedOpPhysicalComparisonV1 R S 1 (fun _ => 1) id id c C1 C2) →
    J6eNormalizedRefinementIso Λ O Q R S L.srcObj L.tgtObj r t L.srcRef L.tgtRef
      1 (fun _ => 1) id id 1 c L.cTo 0 oldS oldT

end ProjectiveTwistorEinsteinGerms.Cards

end
