module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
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

/-- H.1, H.4 and J.6. At any incidence of the given quantized cover, a
single independent re-marking gives a moving standard module chart whose
whole product lies in the chosen window. On a pair, use any two such
charts containing the specified points, even with different centres.
The original overlap, the actual old operator edge and a genuine inverse
of the old module transition work before choosing smaller angular opens.
In the given standard frames both directions preserve joint analytic
families, with the original symbols, inverse laws and comparisons with
old sections in every mixed finite jet. -/
def T_9_12_quantized_module_pairs_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let idx := F.base.rootAtlas.index
    let i := idx c
    let w := W c u
    let σ := (Q s).modPatch i
    let y := atlasCoord (Q s).phiY ((Q s).Q s.2 σ.1 σ.2 (q 0,q 1)) i
    (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
    w.i = i ∧ w.patch = σ ∧ thm912WindowRayV1 w s q = y ∧
    Thm912QuantizedAtV1 Can β L O w s q ∧
    ((∃ e : MPt ≃L[ℂ] MPt,
        let P := thm912MarkInV1 s.2 e
        P 0 = s.2 ∧ IsIndependentOperatorObjectV2 (L s.1.1 s.1.2) (h4ReindexPointV1 (Q s) P)) →
      ∃ (Bi : Set (H1PassivePointV1 k)) (I : Thm912MovingModuleChartV1Projective F c s q Bi w.tgt),
        IsOpen Bi ∧ s ∈ Bi ∧ Bi ⊆ F.skyParent ∧
        Bi ×ˢ Metric.ball q I.rV ⊆ thm912WindowDomainV1 w ∧
        ∀ p ∈ I.Ω, ∀ z ∈ Metric.ball q I.rV, Thm912QuantizedAtV1 Can β L O w p z) ∧
    ∀ (d : α) (v : Fin (N d)) (r : H3ModQ),
    let j := idx d
    let wj := W d v
    let τ := (Q s).modPatch j
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    let Φ := h912OldPhaseV1 Q i j
    let Ψ := h912OldPhaseV1 Q j i
    let A := h912OldOpV1 Q i j
    let x := f1ContactToPhase y 1
    ((s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 wj ∧
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)) →
    χ q = r ∧ wj.i = j ∧ wj.patch = τ ∧ Thm912QuantizedAtV1 Can β L O wj s r ∧
    ∃ (b : γ) (Ω₀ : Set (H1PassivePointV1 k)) (W₀ Z₀ : Set H3ModQ)
      (B : Set (H1PassivePointV1 k)) (P Uo V' R₀ : Set F1PhasePt)
      (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let A' := fun p : H1PassivePointV1 k => ψ p.1
    H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ W₀ Z₀ ∧
    s ∈ Ω₀ ∧ q ∈ W₀ ∧ r ∈ Z₀ ∧ Ω₀ ×ˢ W₀ ⊆ thm912WindowDomainV1 w ∧
    Ω₀ ×ˢ Z₀ ⊆ thm912WindowDomainV1 wj ∧
    IsOpen B ∧ s ∈ B ∧ B ⊆ thm912PackPointV1 ⁻¹' (w.inner ∩ wj.inner) ∧
    x ∈ R₀ ∧ Φ s x ∈ V' ∧
    (∀ p ∈ B, Uo ⊆ (Q p).OOp i j ∧ V' ⊆ (Q p).OOp j i) ∧
    h912InverseEdgeV1 B P Uo V' R₀ Φ Ψ A A' ∧
    ∀ {si sj : H1PassivePointV1 k} {qi rj : H3ModQ}
      {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
      (I : Thm912MovingModuleChartV1Projective F c si qi Bi Ui)
      (J : Thm912MovingModuleChartV1Projective F d sj rj Bj Uj),
    s ∈ I.Ω → s ∈ J.Ω → q ∈ Metric.ball qi I.rV → r ∈ Metric.ball rj J.rV →
    let T₀ := h3Tube (Metric.ball qi I.rV) I.rZ I.rTh
    let G := h912RechartPhaseV1 I.phi Φ J.phiInv
    let H := h912RechartPhaseV1 J.phi Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A J.straightInv
    let K' := h912RechartOpV1 J.straight A' I.straightInv
    let lam := fun p z => (G p (h1ChosenStraighteningAxisV1 z 1)).2 0
    let tr := fun p => (Q p).tauMod p.2 i j
    let Lf := fun p v => I.iso p (tr p (J.isoInv p v))
    let mark := h912OldMarkV1Projective F c d σ τ
    let Inverse := fun Rv : H1PassivePointV1 k → OpModSec → OpModSec =>
      ∀ p ∈ Ω₀, ∀ U V, OpModOvPair (Q p) p.2 i j U V → OpModOvPair (Q p) p.2 j i V U →
        (∀ l v, opModIsAnalytic l U v →
          opModIsAnalytic l V (tr p v) ∧ opModEqOn U (Rv p (tr p v)) v) ∧
        (∀ l w, opModIsAnalytic l V w →
          opModIsAnalytic l U (Rv p w) ∧ opModEqOn V (tr p (Rv p w)) w)
    let Equation := fun (Δ : Set (H1PassivePointV1 k)) (Z : Set H3ModQ) (l : ℤ)
        (v w : H1PassivePointV1 k → OpModSec) =>
      (∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) ∧
      h4JointModuleFamilyV1 Δ Z l v ∧ h4JointModuleFamilyV1 Δ Z l w ∧
      ∀ (a : ℤ) (n : ℕ) (z : H1PassivePointV1 k × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
        h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
    (∃ Rv, Inverse Rv) ∧ ∀ Rv, Inverse Rv →
    ∀ W₁ Z₁ : Set H3ModQ, IsOpen W₁ → q ∈ W₁ → IsOpen Z₁ → r ∈ Z₁ →
    let Lb := fun p w => J.iso p (Rv p (I.isoInv p w))
    ∃ (Ω Ω' : Set (H1PassivePointV1 k)) (Vt Vs St Ss : Set H3ModQ) (zt ht zs hs : ℝ),
      IsOpen Ω ∧ s ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ B ∧ Ω ⊆ I.Ω ∧ Ω ⊆ J.Ω ∧
      IsOpen Vt ∧ Vt ⊆ W₀ ∩ W₁ ∧ Vt ⊆ Metric.ball qi I.rV ∧
      IsOpen Vs ∧ Vs ⊆ Z₀ ∩ Z₁ ∧ Vs ⊆ Metric.ball rj J.rV ∧
      0 < zt ∧ zt ≤ I.rZ ∧ 0 < ht ∧ ht ≤ I.rTh ∧
      0 < zs ∧ zs ≤ J.rZ ∧ 0 < hs ∧ hs ≤ J.rTh ∧
      h912ForwardEdgeV1 Ω (h3Tube Vs zs hs) (h3Tube Vt zt ht) G K ∧
      h912ForwardEdgeV1 Ω T₀ (h3Tube Vs zs hs) H K' ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => lam z.1 z.2) (Ω ×ˢ Vt) ∧
      (∀ p ∈ Ω, ∀ z ∈ Vt, lam p z ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        G p (h1ChosenStraighteningAxisV1 z t) =
          h1ChosenStraighteningAxisV1 (χ z) (lam p z * t)) ∧
      (∀ μ ∈ Ω,
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ V2 V1 →
        MapsTo (G μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
          h4GermStdModAct h4GermStdModAct (K μ) (Lf μ)) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ' V1 V2 →
        MapsTo (H μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
          h4GermStdModAct h4GermStdModAct (K' μ) (Lb μ))) ∧
      IsOpen Ω' ∧ s ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen St ∧ IsPreconnected St ∧ q ∈ St ∧ St ⊆ Vt ∧
      IsOpen Ss ∧ IsPreconnected Ss ∧ r ∈ Ss ∧ Ss ⊆ Vs ∧
      χ '' St = Ss ∧ MapsTo χ' Ss St ∧
      H912OldModuleOverlapV1Projective F c d b σ τ Ω' St Ss ∧
      h4JointModuleFamilyV1 Ω' St 0 (fun p => Lf p opModGen0) ∧
      h4JointModuleFamilyV1 Ω' Ss 0 (fun p => Lb p opModGen0) ∧
      (∀ p ∈ Ω', ∀ z ∈ St, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (Lf p opModGen0) (z 0,z 1) t = mark (p,z) ∧ mark (p,z) ≠ 0) ∧
      (∀ p ∈ Ω', ∀ z ∈ Ss, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (Lb p opModGen0) (z 0,z 1) t = (mark (p,χ' z))⁻¹) ∧
      (∀ n, ∀ z ∈ Ω' ×ˢ h3ConeDom St, h5JetEq n z
        (fun x => opModPrincipal 0 (Lf x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => mark (x.1,x.2.1))) ∧
      (∀ n, ∀ z ∈ Ω' ×ˢ h3ConeDom Ss, h5JetEq n z
        (fun x => opModPrincipal 0 (Lb x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => (mark (x.1,χ' x.2.1))⁻¹)) ∧
      ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
        (∀ p ∈ Ω', MapsTo χ Y X → MapsTo χ' X Y →
          (∀ l v, opModIsAnalytic l (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone Y) (Lf p (J.iso p v)) (I.iso p (tr p v)) ∧
            opModEqOn (h1SymbolCone X) (Lb p (Lf p v)) v) ∧
          ∀ l w, opModIsAnalytic l (h1SymbolCone Y) w →
            opModEqOn (h1SymbolCone X) (Lb p (I.iso p w)) (J.iso p (Rv p w)) ∧
            opModEqOn (h1SymbolCone Y) (Lf p (Lb p w)) w) ∧
        ∀ Δ, IsOpen Δ → Δ ⊆ Ω' →
        (MapsTo χ Y X → ∀ l v, h4JointModuleFamilyV1 Δ X l v →
          h4JointModuleFamilyV1 Δ Y l (fun p => Lf p (v p))) ∧
        (MapsTo χ' X Y → ∀ l w, h4JointModuleFamilyV1 Δ Y l w →
          h4JointModuleFamilyV1 Δ X l (fun p => Lb p (w p))) ∧
        (MapsTo χ Y X → MapsTo χ' X Y →
          (∀ l v, h4JointModuleFamilyV1 Δ X l v →
            Equation Δ X l (fun p => Lb p (Lf p (v p))) v) ∧
          (∀ l w, h4JointModuleFamilyV1 Δ Y l w →
            Equation Δ Y l (fun p => Lf p (Lb p (w p))) w) ∧
          (∀ l (v : H1PassivePointV1 k → OpModSec), (∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone X) (v p)) →
            h4JointModuleFamilyV1 Δ X l (fun p => J.iso p (v p)) →
            Equation Δ Y l (fun p => Lf p (J.iso p (v p))) (fun p => I.iso p (tr p (v p)))) ∧
          ∀ l (w : H1PassivePointV1 k → OpModSec), (∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone Y) (w p)) →
            h4JointModuleFamilyV1 Δ Y l (fun p => I.iso p (w p)) →
            Equation Δ X l (fun p => Lb p (I.iso p (w p))) (fun p => J.iso p (Rv p (w p))))

end ProjectiveTwistorEinsteinGerms.Cards
end
