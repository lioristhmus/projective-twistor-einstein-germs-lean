module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- Pull back every sufficiently small hit atlas along the recognition
map θ used by the *fixed* β. The chart family covers every nearby
complete sky. The pullback coordinates and the metric hit transitions
are the specified maps, with the same coordinate change on overlaps. -/
def T_j_6_fixed_theta_sky_windows_v6 : Prop :=
  ∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (Can : J6eCanonicalModelAssignment) (B : J6eObjectBetaEntry Λ O root Can),
    let M := Can Λ B.gE B.hgE
    let C := opToCalibratedAffine O
    let θ := B.data.h_theta
    IsValidJ6eObjectBetaEntry Λ O root Can B →
    IsValidJ6eCanonicalModelData Λ B.gE M →
    ∀ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    IsHitFlowData B.gE F γ ρ R K T →
    let lab := Equiv.refl (Bool × Bool)
    let ψ := hitTransition F γ T R lab
    IsHitTransition F γ T R lab ψ →
    IsHoloAtlas 5 (fun i => canonChart R i) (fun i j => hitOverlap F γ T R i j) ψ →
    ∀ δ : ℝ, 0 < δ →
    let Y := fun (i : ι) (j : M.κ_can) (y : Fin 5 → ℂ) =>
      atlasCoord M.C_can.phi (θ.f (i,y)) j
    ∃ (e : M.κ_can ≃ Bool × Bool) (V : ι → M.κ_can → Set (Fin 5 → ℂ)),
      (∀ i j, IsOpen (V i j) ∧ V i j ⊆ θ.Vsrc i ∧
        DifferentiableOn ℂ (Y i j) (V i j) ∧
        ∀ y ∈ V i j, Y i j y ∈ canonChart R (e j) ∧ Y i j y ∈ canonChart δ (e j)) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
        ∃ i j y, AtlasSame C.O C.phi (C.Q x a b z) (i,y) ∧ y ∈ V i j ∧
          ∃ a' b' z', AtlasSame M.S_can.2.1 M.C_can.phi (j,Y i j y)
            (M.C_can.Q x a' b' z')) ∧
      ∀ i j k l y w, y ∈ V i j → w ∈ V k l → AtlasSame C.O C.phi (i,y) (k,w) →
        AtlasSame (fun a b => hitOverlap F γ T R a b) ψ (e j,Y i j y) (e l,Y k l w)

end ProjectiveTwistorEinsteinGerms.Cards

end
