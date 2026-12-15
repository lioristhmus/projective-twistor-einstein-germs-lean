module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- H.1, H.4. On the original charts selected by any fixed finite refinement,
the principal action law on a given nearby sky suffices to construct a
projectively calibrated root there. Every supplied root
pulls back with all its original slit readings, including for an arbitrary
index type and without assuming a principal action law. -/
def T_h_4_moving_endpoint_roots_v6 : Prop :=
  (∀ {Λ : ℂ} {ι κ : Type} [Fintype κ] (O : IndependentOperatorTuple ι)
      (R : IndependentOperatorTuple κ) (r : κ → ι),
      IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ R →
      IsOpFiniteRefinementV2 O R r →
      ∀ᶠ x in 𝓝 (0 : MPt), h4HasOrder0SymbolLawAt O x →
        ∃ K : H4OriginalRootAtEndpointV1 (α := κ) O x,
          K.keep = (fun _ i q => (∃ a, r a = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x i) ∧
          K.atlas.index = r ∧
          (∀ a, K.atlas.X a = univ ∧
            K.atlas.V a = {q | ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x (r a)}) ∧
          (∀ a s, K.atlas.standard a s = id) ∧
          (∀ s, K.atlas.flat s = K.atlas.flat 0)) ∧
  ∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} (F : MPt → MPt)
    (old : H4OriginalRootAtEndpointV1 (α := α) O (F 0)),
    ∃ new : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O F) 0,
      Thm912ReindexedRootV1 F old new ∧ (F = id → HEq old new)

end ProjectiveTwistorEinsteinGerms.Cards
end
