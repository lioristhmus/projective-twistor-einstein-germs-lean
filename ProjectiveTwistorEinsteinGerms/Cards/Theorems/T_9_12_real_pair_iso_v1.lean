module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_normalized_paste_v2

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- G.5, H.4 and J.6–7, fixed-mark comparison step for Theorem 9.12.
Given a chosen leg and a rooted representative with the same base germ
and trivial spin, compare them over the original two roots. Both supplied
refinements of the representative must retain the full contact overlaps
of their parent charts. On the common cover the representative restricts
literally, while the chosen leg is transported by the chart changes. -/
def T_9_12_real_pair_iso_v1 : Prop :=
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
    (∀ a b, O.OY (r a) (r b) ∩ R.UY a ∩ O.phiY (r a) (r b) ⁻¹' R.UY b ⊆ R.OY a b) →
    (∀ a b, Q.OY (t a) (t b) ∩ S.UY a ∩ Q.phiY (t a) (t b) ⁻¹' S.UY b ⊆ S.OY a b) →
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
