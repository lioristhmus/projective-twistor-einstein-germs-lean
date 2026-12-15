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

/-- H.1 and H.4. At any two old root cores representing the same angle,
open the actual module overlap in the prescribed charts. The angles are
related by inverse ruling changes. Both entire punctured cones lift into
one of the supplied operator buffers. Arbitrary prior open restrictions
on the base and on both angles are respected. -/
def T_9_12_actual_module_pair_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c d : α) (s₀ : H1PassivePointV1 k) (q₀ : H3ModQ),
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let σ := (O s₀.1.1 s₀.1.2).modPatch i
    let τ := (O s₀.1.1 s₀.1.2).modPatch j
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    (s₀,q₀) ∈ F.base.rootCore c →
    (s₀,χ q₀) ∈ F.base.rootCore d →
    (σ.1 ≠ τ.1 → q₀ 0 ≠ 0) → (σ.2 ≠ τ.2 → q₀ 1 ≠ 0) →
    ∀ Ω₀ ∈ 𝓝 s₀, ∀ W₀ ∈ 𝓝 q₀, ∀ Z₀ ∈ 𝓝 (χ q₀),
    ∃ (b : β) (Ω : Set (H1PassivePointV1 k)) (W Z : Set H3ModQ),
      H912OldModuleOverlapV1Projective F c d b σ τ Ω W Z ∧
      s₀ ∈ Ω ∧ Ω ⊆ Ω₀ ∧ q₀ ∈ W ∧ W ⊆ W₀ ∧ χ q₀ ∈ Z ∧ Z ⊆ Z₀ ∧
      AnalyticOnNhd ℂ χ W ∧ AnalyticOnNhd ℂ χ' Z ∧
      MapsTo χ W Z ∧ MapsTo χ' Z W ∧ LeftInvOn χ' χ W ∧ LeftInvOn χ χ' Z ∧
      AnalyticOnNhd ℂ (fun p : H1PassivePointV1 k × H3ModQ =>
        let Q := O p.1.1.1 p.1.1.2
        atlasCoord Q.phiY (Q.Q p.1.2 (Q.modPatch i).1 (Q.modPatch i).2 (p.2 0,p.2 1)) i)
        (Ω ×ˢ W) ∧
      AnalyticOnNhd ℂ (fun p : H1PassivePointV1 k × H3ModQ =>
        let Q := O p.1.1.1 p.1.1.2
        atlasCoord Q.phiY (Q.Q p.1.2 (Q.modPatch j).1 (Q.modPatch j).2 (p.2 0,p.2 1)) j)
        (Ω ×ˢ Z)

end ProjectiveTwistorEinsteinGerms.Cards
end

