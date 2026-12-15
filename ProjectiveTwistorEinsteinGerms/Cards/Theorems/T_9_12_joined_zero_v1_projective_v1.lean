module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- At an actual pair of retained roots take the two supplied charts,
including charts centred elsewhere. The old transition and a genuine inverse
in those charts transport joint families on the zero section. -/
def T_9_12_joined_zero_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ {c d : α} {si sj : H1PassivePointV1 k} {qi rj : H3ModQ}
      {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
      (I : Thm912MovingModuleChartV1Projective F c si qi Bi Ui)
      (J : Thm912MovingModuleChartV1Projective F d sj rj Bj Uj)
      (p₀ : H1PassiveParameterV1 k) (q r : H3ModQ),
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let z := fun p : P => (p,(0 : MPt))
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let σ := (Q p₀).modPatch i
    let τ := (Q p₀).modPatch j
    let ρ := h912OldAngleV1 σ τ
    let ρ' := h912OldAngleV1 τ σ
    let tr := fun p => (Q p).tauMod 0 i j
    let A := fun p v => I.iso (z p) (tr p (J.isoInv (z p) v))
    (z p₀,q) ∈ F.base.rootCore c → (z p₀,r) ∈ F.base.rootCore d →
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    z p₀ ∈ I.Ω → z p₀ ∈ J.Ω → q ∈ Metric.ball qi I.rV → r ∈ Metric.ball rj J.rV →
    ρ q = r ∧
    ∃ (Ω : Set P) (U V : Set H3ModQ) (R : P → OpModSec → OpModSec),
      let A' := fun p v => J.iso (z p) (R p (I.isoInv (z p) v))
      IsOpen Ω ∧ p₀ ∈ Ω ∧ MapsTo z Ω I.Ω ∧ MapsTo z Ω J.Ω ∧
      IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball qi I.rV ∧
      IsOpen V ∧ r ∈ V ∧ V ⊆ Metric.ball rj J.rV ∧
      (∃ (b : γ) (Ω₀ : Set (H1PassivePointV1 k)), MapsTo z Ω Ω₀ ∧
        H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ U V) ∧
      (∀ p ∈ Ω, ∀ X Y, OpModOvPair (Q p) 0 i j Y X → OpModOvPair (Q p) 0 j i X Y →
        (∀ l v, opModIsAnalytic l Y v → opModIsAnalytic l X (tr p v) ∧ opModEqOn Y (R p (tr p v)) v) ∧
        ∀ l w, opModIsAnalytic l X w → opModIsAnalytic l Y (R p w) ∧ opModEqOn X (tr p (R p w)) w) ∧
      ρ '' U = V ∧ MapsTo ρ' V U ∧
      ∀ X Y : Set H3ModQ, IsOpen X → X ⊆ U → IsOpen Y → Y ⊆ V →
        MapsTo ρ X Y →
        (MapsTo ρ' Y X → ∀ p ∈ Ω,
          (∀ l v, opModIsAnalytic l (h1SymbolCone Y) v →
            opModEqOn (h1SymbolCone X) (A p (J.iso (z p) v)) (I.iso (z p) (tr p v)) ∧
            opModEqOn (h1SymbolCone Y) (A' p (A p v)) v) ∧
          ∀ l w, opModIsAnalytic l (h1SymbolCone X) w →
            opModEqOn (h1SymbolCone Y) (A' p (I.iso (z p) w)) (J.iso (z p) (R p w)) ∧
            opModEqOn (h1SymbolCone X) (A p (A' p w)) w) ∧
        ∀ Δ, IsOpen Δ → Δ ⊆ Ω →
          (∀ l v, h4JointModuleFamilyV1 Δ Y l v →
            h4JointModuleFamilyV1 Δ X l (fun p => A p (v p))) ∧
          (MapsTo ρ' Y X → ∀ l w, h4JointModuleFamilyV1 Δ X l w →
            h4JointModuleFamilyV1 Δ Y l (fun p => A' p (w p)))

end ProjectiveTwistorEinsteinGerms.Cards
end
