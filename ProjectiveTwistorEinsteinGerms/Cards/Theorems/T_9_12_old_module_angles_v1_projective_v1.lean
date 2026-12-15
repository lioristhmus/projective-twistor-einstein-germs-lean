module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6. On the same nonempty old module overlap, supply
the two ruling changes, a holomorphic square root of their forward
Jacobian, the actual contact scale and the independently prescribed
module mark. Both angular windows can be arbitrarily small around
the marked pair. Every matched open restriction retains the same
old operator tag, both module cones and the original root charts. -/
def T_9_12_old_module_angles_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c d : α) (b : β) (σ τ : P1P1Chart)
    (Ω : Set (H1PassivePointV1 k)) (W Z : Set H3ModQ),
    H912OldModuleOverlapV1Projective F c d b σ τ Ω W Z →
    ∀ s₀ ∈ Ω, ∀ q₀ ∈ W,
    let B := H1PassivePointV1 k
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let Q := fun s : B => O s.1.1 s.1.2
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    let Y := fun p : B × H3ModQ =>
      atlasCoord (Q p.1).phiY ((Q p.1).Q p.1.2 ((Q p.1).modPatch i).1
        ((Q p.1).modPatch i).2 (p.2 0,p.2 1)) i
    let f := fun p : B × H3ModQ => (Q p.1).cY i j (Y p)
    let m := h912OldMarkV1Projective F c d σ τ
    AnalyticOnNhd ℂ χ W ∧ AnalyticOnNhd ℂ χ' Z ∧
    MapsTo χ W Z ∧ MapsTo χ' Z W ∧ LeftInvOn χ' χ W ∧ LeftInvOn χ χ' Z ∧
    AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.2) (Ω ×ˢ W) ∧
    AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ' p.2) (Ω ×ˢ Z) ∧
    AnalyticOnNhd ℂ Y (Ω ×ˢ W) ∧ AnalyticOnNhd ℂ f (Ω ×ˢ W) ∧
    AnalyticOnNhd ℂ (fun p => (f p)⁻¹) (Ω ×ˢ W) ∧
    AnalyticOnNhd ℂ m (Ω ×ˢ W) ∧
    AnalyticOnNhd ℂ (fun s => m (s,q₀)) Ω ∧
    (∀ s ∈ Ω, m (s,q₀) ≠ 0) ∧
    ∃ J : H3ModQ → ℂ, AnalyticOnNhd ℂ J W ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => J p.2) (Ω ×ˢ W) ∧
      (∀ s ∈ Ω, ∀ q ∈ W,
        χ q ∈ Z ∧ χ' (χ q) = q ∧ (f (s,q))⁻¹ ≠ 0 ∧ J q ≠ 0 ∧
        (J q) ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
      (∀ q ∈ W, (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) ∧
        P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (χ q 0,χ q 1) ∧
        ∀ s ∈ Ω, f (s,q) ≠ 0 ∧ m (s,q) ≠ 0 ∧
          ∀ t : ℂ, t ≠ 0 → (f (s,q))⁻¹ * t ≠ 0 ∧
            ((q 0,q 1),t) ∈ (Q s).modDom s.2 i ∧
            ((χ q 0,χ q 1),(f (s,q))⁻¹ * t) ∈ (Q s).modDom s.2 j) ∧
      (∀ X ⊆ W, χ '' X ⊆ Z ∧ χ' '' (χ '' X) = X ∧
        MapsTo χ' (χ '' X) X ∧
        (IsOpen X ↔ IsOpen (χ '' X)) ∧
        (IsPreconnected X ↔ IsPreconnected (χ '' X)) ∧
        (q₀ ∈ X ↔ χ q₀ ∈ χ '' X) ∧
        ∀ Δ ⊆ Ω, IsOpen Δ → IsOpen X →
          H912OldModuleOverlapV1Projective F c d b σ τ Δ X (χ '' X)) ∧
      ∀ W₀ ∈ 𝓝 q₀, ∀ Z₀ ∈ 𝓝 (χ q₀),
      ∃ Vt Vs : Set H3ModQ, IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
        Vt ⊆ W ∧ Vt ⊆ W₀ ∧ Vs = χ '' Vt ∧ IsOpen Vs ∧ IsPreconnected Vs ∧
        χ q₀ ∈ Vs ∧ Vs ⊆ Z ∧ Vs ⊆ Z₀ ∧ MapsTo χ Vt Vs ∧ MapsTo χ' Vs Vt ∧
        H912OldModuleOverlapV1Projective F c d b σ τ Ω Vt Vs

end ProjectiveTwistorEinsteinGerms.Cards
end
