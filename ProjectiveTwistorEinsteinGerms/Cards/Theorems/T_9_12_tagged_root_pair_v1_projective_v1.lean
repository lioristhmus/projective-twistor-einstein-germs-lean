module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_operator_comparison_windows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4. Keep two original roots of the same angular point on an
actual module pair. At every point of this pair the original tag works
at every nonzero scale. The point in the other chart has the transformed
scale, not in general the same scale. The old operator and its local
inverse give a pointed return window against any quantizer on that
same phase and those domains, including the original one itself. -/
def T_9_12_tagged_root_pair_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c d : α) (s₀ : H1PassivePointV1 k) (q₀ : H3ModQ),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let σ := (Q s₀.1).modPatch i
    let τ := (Q s₀.1).modPatch j
    let χ := h912OldAngleV1 σ τ
    let Φ (i j : ι) (p : H1PassiveParameterV1 k) :=
      f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    let φ (p : H1PassiveParameterV1 k) := (Q p).phiOp i j
    (s₀,q₀) ∈ F.base.rootCore c →
    (s₀,χ q₀) ∈ F.base.rootCore d →
    (σ.1 ≠ τ.1 → q₀ 0 ≠ 0) → (σ.2 ≠ τ.2 → q₀ 1 ≠ 0) →
    ∀ Ω₀ ∈ 𝓝 s₀, ∀ W₀ ∈ 𝓝 q₀, ∀ Z₀ ∈ 𝓝 (χ q₀),
    ∃ (b : β) (Ω : Set (H1PassivePointV1 k)) (W Z : Set H3ModQ),
      H912OldModuleOverlapV1Projective F c d b σ τ Ω W Z ∧
      s₀ ∈ Ω ∧ Ω ⊆ Ω₀ ∧ q₀ ∈ W ∧ W ⊆ W₀ ∧ χ q₀ ∈ Z ∧ Z ⊆ Z₀ ∧
      AnalyticOnNhd ℂ χ W ∧ MapsTo χ W Z ∧ LeftInvOn (h912OldAngleV1 τ σ) χ W ∧
      ∀ s ∈ Ω, ∀ q ∈ W, ∀ t : ℂ, t ≠ 0 →
        let p := s.1
        let R := Q p
        let u := R.Q s.2 σ.1 σ.2 (q 0,q 1)
        let v := R.Q s.2 τ.1 τ.2 (χ q 0,χ q 1)
        let y := atlasCoord R.phiY u i
        let z := atlasCoord R.phiY v j
        let r := (R.cY i j y)⁻¹ * t
        let x := f1ContactToPhase y t
        let x' := f1ContactToPhase z r
        p ∈ F.param ∧ p ∈ (F.base.opParent b).param ∧
        AtlasInChart R.OY u i ∧ AtlasInChart R.OY u j ∧ AtlasSame R.OY R.phiY u v ∧
        R.phiY i j y = z ∧ r ≠ 0 ∧ Φ i j p x = x' ∧
        x ∈ (F.base.opParent b).U_i ∧ x' ∈ (F.base.opParent b).U_j ∧
        ∃ (B : Set (H1PassiveParameterV1 k)) (S T N I : Set F1PhasePt)
            (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
          IsOpen B ∧ p ∈ B ∧ B ⊆ F.param ∧ x ∈ I ∧ x' ∈ N ∧
          (∀ a ∈ B, S ⊆ (Q a).UOp j ∧ T ⊆ (Q a).OOp i j ∧ N ⊆ (Q a).OOp j i) ∧
          h912InverseEdgeV1 B S T N I (Φ i j) (Φ j i) φ ψ ∧
          ∀ A, h912ForwardEdgeV1 B S T (Φ i j) A →
            ∃ (Γ : Set (H1PassiveParameterV1 k)) (G : Set F1PhasePt),
              IsOpen Γ ∧ p ∈ Γ ∧ Γ ⊆ B ∧ IsOpen G ∧ f1IsConic G ∧ x ∈ G ∧ G ⊆ I ∧
              ∀ Δ D, IsOpen Δ → Δ ⊆ Γ → IsOpen D → f1IsConic D → D ⊆ G →
                h912ReturnWindowsV1 Δ S D (Φ i j) A φ (fun _ => id) (fun _ => id)

end ProjectiveTwistorEinsteinGerms.Cards
end
