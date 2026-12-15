module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.1, H.4 and J.6 on one mixed chart. The two symbol maps are the
given contact quantization and inverse. The actual old sections are read
through the chosen straightening e. The target has its own standard action
via ki. Both composites of the module maps and both intertwining equations
hold on the moving cones and in all mixed jets on product tests.
The root symbol is the one prescribed by the old atlas. The scalar for
the standard comparison is left free. Physical labels are read separately
at each point, with the same B, C, e and inverse e. -/
def T_9_12_chart_iso_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {r : H3ModQ}
    {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s r B₀ U₀),
    let P := H1PassiveParameterV1 k
    let site := fun p : P => (p,(0 : MPt))
    let j := fun p => I.phi (site p)
    let j' := fun p => I.phiInv (site p)
    let kj := fun p => I.straight (site p)
    let kj' := fun p => I.straightInv (site p)
    let e := fun p => I.iso (site p)
    let e' := fun p => I.isoInv (site p)
    let std := fun p => F.base.rootAtlas.standard c (site p)
    let old := fun p : P => (O p.1 p.2).modAct 0 (F.base.rootAtlas.index c)
    let S₀ := h3Tube (Metric.ball r I.rV) I.rZ I.rTh
    ∀ {Bi Bj Δ Ω Γ : Set P} {Ni T₀ Li Wi Lj Wj Out Tgt V' W X Y M N : Set F1PhasePt}
      {i i' Φ Ψ : P → F1PhasePt → F1PhasePt}
      {ki ki' K A : P → F1ZSym → F1ZSym}
      {Vs Vt St Ss : Set H3ModQ} {zs hs zt ht z t : ℝ}
      {χ : P → H3ModQ → H3ModQ} {B C' : P → OpModSec → OpModSec},
    let S := h3Tube Vs zs hs
    let T := h3Tube Vt zt ht
    let ψ := h912RechartOpV1 ki K kj'
    let ψ' := h912RechartOpV1 kj A ki'
    let newAct := fun p H => h4GermStdModAct (ki p H)
    let f := fun p => B p ∘ e p
    let g := fun p => e' p ∘ C' p
    h912InverseEdgeV1 Bi Ni T₀ Li Wi i i' ki ki' →
    h912InverseEdgeV1 Bj I.U_rev S₀ Lj Wj j j' kj kj' →
    h912InverseEdgeV1 Δ Out Tgt V' W Φ Ψ K A →
    h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W V' i i' j j' Φ Ψ →
    Γ ⊆ Ω → Ω ⊆ Bi → Ω ⊆ Bj → Ω ⊆ Δ → MapsTo site Bj I.Ω →
    IsOpen Vs → Vs ⊆ Metric.ball r I.rV → IsOpen Vt → St ⊆ Vt → Ss ⊆ Vs →
    0 < zs → zs ≤ I.rZ → 0 < hs → hs ≤ I.rTh → 0 < zt → 0 < ht → 0 < z → 0 < t →
    h912JoinedChartV1 Γ St Ss χ B C' →
    (∀ p ∈ Γ, ∀ U Z : Set H3ModQ, IsOpen U → U ⊆ Ss → IsOpen Z → Z ⊆ St →
      χ p '' Z = U →
      h4IsOpModSemiOn (h3Tube U zs hs) (h1SymbolCone U) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct (ψ p) (B p) ∧
      h4IsOpModSemiOn (h3Tube Z z t) (h1SymbolCone Z) (h1SymbolCone U)
        h4GermStdModAct h4GermStdModAct (ψ' p) (C' p)) →
    (∀ Λ, IsOpen Λ → Λ ⊆ Γ → ∀ m,
      (∀ Q, f4FamilyIsAnalytic m Λ V' Q →
        f4FamilyIsAnalytic m Λ X (fun p => K p (Q p)) ∧
        h912SymbolEquationV1 m Λ Y (fun p => A p (K p (Q p))) Q) ∧
      ∀ H, f4FamilyIsAnalytic m Λ X H →
        f4FamilyIsAnalytic m Λ Y (fun p => A p (H p)) ∧
        h912SymbolEquationV1 m Λ M (fun p => K p (A p (H p))) H ∧
        h912SymbolEquationV1 m Λ T (fun p => ψ p (kj p (A p (H p)))) (fun p => ki p (H p))) ∧
    ∀ U : Set H3ModQ, IsOpen U → U ⊆ Ss →
    let Dm := h912JoinedDomainV1 St χ U
    let Xs := h1SymbolCone U
    let Ys := fun p => h1SymbolCone (Dm p)
    h912JoinedOpenV1 Γ St χ U ∧
    (∀ p ∈ Γ,
      h4IsOpModSemiOn V' Xs (Ys p) (old p) (newAct p) (K p) (f p) ∧
      h4IsOpModSemiOn X (Ys p) Xs (newAct p) (old p) (A p) (g p) ∧
      h912JoinedInverseV1 U (f p) (g p) ∧ h912JoinedInverseV1 (Dm p) (g p) (f p) ∧
      (∀ d w, opModIsAnalytic d (Ys p) w → opModEqOn Xs (e p (g p w)) (C' p w)) ∧
      (∀ m d H w, f1ZIsAnalytic m X H → opModIsAnalytic d (Ys p) w →
        opModEqOn (Ys p) (f p (old p (A p H) (g p w))) (newAct p H w)) ∧
      (∀ v, opModIsAnalytic 0 Xs v → ∀ q ∈ Xs,
        opModPrincipal 0 (e p v) q.1 q.2 = opModPrincipal 0 (std p v) q.1 q.2) ∧
      ∀ w, opModIsAnalytic 0 (Ys p) w → ∀ q ∈ Xs,
        opModPrincipal 0 (std p (g p w)) q.1 q.2 = opModPrincipal 0 (C' p w) q.1 q.2) ∧
    ∀ Λ, IsOpen Λ → Λ ⊆ Γ →
    (∀ d (v : P → OpModSec), (∀ p ∈ Λ, opModIsAnalytic d Xs (v p)) →
      h4JointModuleFamilyV1 Λ U d (fun p => e p (v p)) →
      h912JoinedEquationV1 Λ U d (fun p => e p (g p (f p (v p)))) (fun p => e p (v p)) ∧
      ∀ Z, IsOpen Z → (∀ p ∈ Λ, Z ⊆ Dm p) → Z ⊆ St →
        h4JointModuleFamilyV1 Λ Z d (fun p => f p (v p)) ∧
        ∀ m Q, f4FamilyIsAnalytic m Λ V' Q →
          h912JoinedEquationV1 Λ Z (m+d) (fun p => f p (old p (Q p) (v p)))
            (fun p => newAct p (K p (Q p)) (f p (v p)))) ∧
    ∀ Z, IsOpen Z → (∀ p ∈ Λ, Dm p ⊆ Z) → Z ⊆ St →
      ∀ d w, h4JointModuleFamilyV1 Λ Z d w →
      h912JoinedEquationV1 Λ U d (fun p => e p (g p (w p))) (fun p => C' p (w p)) ∧
      (∀ W', IsOpen W' → W' ⊆ Z → (∀ p ∈ Λ, W' ⊆ Dm p) →
        h912JoinedEquationV1 Λ W' d (fun p => f p (g p (w p))) w) ∧
      ∀ m H, f4FamilyIsAnalytic m Λ X H →
        h912JoinedEquationV1 Λ U (m+d) (fun p => e p (g p (newAct p (H p) (w p))))
          (fun p => e p (old p (A p (H p)) (g p (w p))))

end ProjectiveTwistorEinsteinGerms.Cards
end
