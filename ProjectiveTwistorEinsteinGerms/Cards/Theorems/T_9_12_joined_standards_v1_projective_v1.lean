module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6 in the chosen mixed charts. The original angle can be
away from the centre on each side. On the same moving open sets the
transported transitions have genuine inverses and satisfy the comparison
and associativity laws, with the old associator and its transported
action, including mixed jets. The auxiliary cover supplies only the
old transition in the prescribed standard frames. -/
def T_9_12_joined_standards_v1_projective_v1 : Prop :=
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
    let old (e : α) (q : H3ModQ) :=
      let κ := (Q p₀).modPatch (F.base.rootAtlas.index e)
      (p₀,skySpinChart κ.1 κ.2 (q 0,q 1))
    let ray (m : ι) (r : H3ModQ) := h912LegCoordV1 (Q p₀) m (r 0,r 1)
    (z p₀,q) ∈ F.base.rootCore c → (z p₀,r) ∈ F.base.rootCore d → old c q = old d r →
    z p₀ ∈ I.Ω → z p₀ ∈ J.Ω → q ∈ Metric.ball qi I.rV → r ∈ Metric.ball rj J.rV →
    ∀ {Ωi Ωj : Set P} {Ti Si Tj Sj : Set H3ModQ}
      {χi χj : P → H3ModQ → H3ModQ} {Fi Gi Fj Gj : P → OpModSec → OpModSec},
    h912JoinedChartV1 Ωi Ti Si χi Fi Gi → h912JoinedChartV1 Ωj Tj Sj χj Fj Gj →
    p₀ ∈ Ωi → p₀ ∈ Ωj → q ∈ Si → r ∈ Sj →
    let f := h912JoinedWordV1 Fi A Gj
    (∀ Di ∈ 𝓝 q, ∀ Dj ∈ 𝓝 r,
      ∃ (Ω : Set P) (X Y : Set H3ModQ) (R : P → OpModSec → OpModSec),
        let Yi := h912JoinedDomainV1 Ti χi X
        let Yj := h912JoinedDomainV1 Tj χj Y
        let A' := fun p v => J.iso (z p) (R p (I.isoInv (z p) v))
        let g := h912JoinedWordV1 Fj A' Gi
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ Ωi ∧ Ω ⊆ Ωj ∧ MapsTo z Ω I.Ω ∧ MapsTo z Ω J.Ω ∧
        IsOpen X ∧ q ∈ X ∧ X ⊆ Di ∧ X ⊆ Si ∧ IsOpen Y ∧ r ∈ Y ∧ Y ⊆ Dj ∧ Y ⊆ Sj ∧
        ρ '' X = Y ∧ MapsTo ρ' Y X ∧
        (∀ p ∈ Ω, OpModOvPair (Q p) 0 i j (h1SymbolCone Y) (h1SymbolCone X) ∧
          OpModOvPair (Q p) 0 j i (h1SymbolCone X) (h1SymbolCone Y) ∧
          h912JoinedInverseV1 Y (tr p) (R p) ∧ h912JoinedInverseV1 X (R p) (tr p)) ∧
        h912JoinedOpenV1 Ω Ti χi X ∧ h912JoinedOpenV1 Ω Tj χj Y ∧
        h912JoinedEdgeV1 Ω X Y Tj Yi Yj χj Fi Fj Gj A ∧
        h912JoinedEdgeV1 Ω Y X Ti Yj Yi χi Fj Fi Gi A' ∧
        h912JoinedLawV1 Ω Yj Yj (fun p => g p ∘ f p) (fun _ => id) ∧
        h912JoinedLawV1 Ω Yi Yi (fun p => f p ∘ g p) (fun _ => id)) ∧
    ∀ {e : α} {sl : H1PassivePointV1 k} {rl : H3ModQ}
      {Bl : Set (H1PassivePointV1 k)} {Ul : Set F1PhasePt}
      (K : Thm912MovingModuleChartV1Projective F e sl rl Bl Ul) (u : H3ModQ),
    let l := F.base.rootAtlas.index e
    let D := fun p v => J.iso (z p) ((Q p).tauMod 0 j l (K.isoInv (z p) v))
    let m := fun p v => (Q p).tauMod 0 i l (K.isoInv (z p) v)
    let H := fun p v => I.iso (z p) (m p v)
    (z p₀,u) ∈ F.base.rootCore e → old c q = old e u →
    z p₀ ∈ K.Ω → u ∈ Metric.ball rl K.rV →
    ∀ {Ωl : Set P} {Tl Sl : Set H3ModQ}
      {χl : P → H3ModQ → H3ModQ} {Fl Gl : P → OpModSec → OpModSec},
    h912JoinedChartV1 Ωl Tl Sl χl Fl Gl → p₀ ∈ Ωl → u ∈ Sl →
    ∀ {Bi' Bj' Bl' : Set P} {Si' Ui' Vi Wi Sj' Uj' Vj Wj Sl' Ul' Vl Wl : Set F1PhasePt}
      {gi ψi gj ψj gl ψl : P → F1PhasePt → F1PhasePt}
      {Ai ki Aj kj Al kl : P → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Bi' Si' Ui' Vi Wi gi ψi Ai ki → p₀ ∈ Bi' → f1ContactToPhase (ray i q) 1 ∈ Wi →
    h912InverseEdgeV1 Bj' Sj' Uj' Vj Wj gj ψj Aj kj → p₀ ∈ Bj' → f1ContactToPhase (ray j r) 1 ∈ Wj →
    h912InverseEdgeV1 Bl' Sl' Ul' Vl Wl gl ψl Al kl → p₀ ∈ Bl' → f1ContactToPhase (ray l u) 1 ∈ Wl →
    (∀ᶠ a in 𝓝 (z p₀), ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y) →
    ∀ t : ℂ, t ≠ 0 →
    let x := f1ContactToPhase (ray i q) t
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let C := fun p => (Q p).COp i j l
    let C' := fun p => ki p (C p)
    let left := fun p v => I.iso (z p) ((Q p).modAct 0 i (C p) (m p v))
    let right := fun p v => I.iso (z p) (h912RechartActV1 (Q p) 0 i (Ai p) (C' p) (m p v))
    let g := h912JoinedWordV1 Fj D Gl
    ∃ (Λ : Set P) (M Z T : Set F1PhasePt),
      IsOpen Λ ∧ p₀ ∈ Λ ∧ x ∈ M ∧ gi p₀ x ∈ Z ∧
      h912OriginalAssociatorV1 Λ M Q i j l ∧
      h912RechartedTriangleLawsV1 Λ T Z (h912RechartPhaseV1 ψi (Φ i l) gl)
        (h912RechartOpV1 ki (φ i j) Aj) (h912RechartOpV1 kj (φ j l) Al)
        (h912RechartOpV1 ki (φ i l) Al) ki C ∧
      ∀ Di ∈ 𝓝 q, ∀ Dj ∈ 𝓝 r, ∀ Dl ∈ 𝓝 u,
      ∃ (Ω : Set P) (X Y V : Set H3ModQ) (N : Set F1PhasePt),
        let Yi := h912JoinedDomainV1 Ti χi X
        let Yj := h912JoinedDomainV1 Tj χj Y
        let Yl := h912JoinedDomainV1 Tl χl V
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ Λ ∧ Ω ⊆ Ωi ∧ Ω ⊆ Ωj ∧ Ω ⊆ Ωl ∧
        MapsTo z Ω I.Ω ∧ MapsTo z Ω J.Ω ∧ MapsTo z Ω K.Ω ∧
        IsOpen X ∧ q ∈ X ∧ X ⊆ Di ∧ X ⊆ Si ∧
        IsOpen Y ∧ r ∈ Y ∧ Y ⊆ Dj ∧ Y ⊆ Sj ∧
        IsOpen V ∧ u ∈ V ∧ V ⊆ Dl ∧ V ⊆ Sl ∧
        x ∈ N ∧ N ⊆ M ∧
        (∀ p ∈ Ω, OpModOvPair (Q p) 0 i j (h1SymbolCone Y) (h1SymbolCone X) ∧
          OpModOvPair (Q p) 0 j l (h1SymbolCone V) (h1SymbolCone Y) ∧
          OpModOvPair (Q p) 0 i l (h1SymbolCone V) (h1SymbolCone X) ∧
          h1SymbolCone X ⊆ opModDom3 (Q p) 0 i j l ∧
          h912RechartedModuleV1 (Q p) 0 i (Ai p) N Z (h1SymbolCone X) ∧
          f1ZIsAnalytic 0 Z (C' p) ∧ f1FirstUnitClass Z (C' p)) ∧
        h912JoinedOpenV1 Ω Ti χi X ∧ h912JoinedOpenV1 Ω Tj χj Y ∧ h912JoinedOpenV1 Ω Tl χl V ∧
        h912JoinedEdgeV1 Ω X Y Tj Yi Yj χj Fi Fj Gj A ∧
        h912JoinedEdgeV1 Ω Y V Tl Yj Yl χl Fj Fl Gl D ∧
        h912JoinedEdgeV1 Ω X V Tl Yi Yl χl Fi Fl Gl H ∧
        h912JoinedLawV1 Ω Yi Yl (fun p => f p ∘ g p) (h912JoinedWordV1 Fi left Gl) ∧
        h912JoinedLawV1 Ω Yi Yl (fun p => f p ∘ g p) (h912JoinedWordV1 Fi right Gl)

end ProjectiveTwistorEinsteinGerms.Cards
end
