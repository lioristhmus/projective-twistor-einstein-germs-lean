module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- G.5, H.4 and J.6–7 at the fixed mark. On each fine chart meeting the
mark, the retained original chart has the same index after refinement,
contains its angles, and supplies its standard and its line at one.
For the same operator comparison, including its actual module maps,
one can use full finite slices anchored at the two given endpoint roots.
There is no compatibility requirement on raw frames outside the slits. -/
def T_9_12_reattach_real_marked_slices_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {m n : ℕ}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
    (r1 : Fin m → ι) (r2 : Fin n → κ)
    (c : OpPhysicalComparison (Fin m) (Fin n)) (hc0 : c.affHom.base 0 = 0)
    (oldS : H4OriginalRootAtEndpointV1 (α := α) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β) O2 0)
    (Cs_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
    (Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 b))
    (old1 : γ → α) (old2 : δ → β),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
    IsOpFiniteRefinementV2 O1 O1' r1 → IsOpFiniteRefinementV2 O2 O2' r2 →
    (∀ a, 0 ∈ Cs_raw.X a →
      0 ∈ oldS.atlas.X (old1 a) ∧ oldS.atlas.index (old1 a) = r1 (Cs_raw.index a) ∧
      Cs_raw.V a ⊆ oldS.atlas.V (old1 a) ∧
      (∀ v, Cs_raw.standard a 0 v = oldS.atlas.standard (old1 a) 0 v) ∧
      (∀ q, (Cs_raw.line a).frame.line (0, q) 1 = (oldS.atlas.line (old1 a)).frame.line (0, q) 1)) →
    (∀ b, 0 ∈ Ct_raw.X b →
      0 ∈ oldT.atlas.X (old2 b) ∧ oldT.atlas.index (old2 b) = r2 (Ct_raw.index b) ∧
      Ct_raw.V b ⊆ oldT.atlas.V (old2 b) ∧
      (∀ v, Ct_raw.standard b 0 v = oldT.atlas.standard (old2 b) 0 v) ∧
      (∀ q, (Ct_raw.line b).frame.line (0, q) 1 = (oldT.atlas.line (old2 b)).frame.line (0, q) 1)) →
    IsRootedOpPhysicalComparisonV1 O1' O2' 1 (fun _ => 1) id id c Cs_raw Ct_raw →
    ∃ (k1 k2 : ℕ)
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O1') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O2') (fun _ => c.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) b)),
      j6eRefRootSliceAnchoredTo r1 oldS Cs ∧ j6eRefRootSliceAnchoredTo r2 oldT (hc0 ▸ Ct) ∧
      IsRootedOpPhysicalComparisonV1 O1' O2' 1 (fun _ => 1) id id c Cs Ct

end ProjectiveTwistorEinsteinGerms.Cards

end
