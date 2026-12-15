module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.4 and J.6, simultaneous rechoice on actual quantized windows.
The incidence and nonzero scale fix the old and new phase points.
Construct the normalized unit before any choice of moving frame or
smaller action domains. It intertwines the actual actions in both
directions and identifies compatible framed readings on all sections.
For each second such window one obtains a second unit with the same
properties. On matching overlaps the two supplied implementers satisfy
the change-of-quantization square with these very units. The joint
identities include adjoints and all mixed jets. -/
def T_9_12_paired_rechoice_at_window_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    (s : H1PassivePointV1 k),
    let E₀ := H1PassiveParameterV1 (k+4)
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let pack := @thm912PackPointV1 k
    let p₀ := pack s
    let image := fun (w : Thm912QuantizedWindowV1 k ι) (q : H3ModQ) (t : ℂ) =>
      thm912WindowPhaseV1 w p₀ (f1ContactToPhase (thm912WindowRayV1 w s q) t)
    let result := fun (c : α) (w : Thm912QuantizedWindowV1 k ι) (q : H3ModQ) (t : ℂ)
        (B' : Set E₀) (U' V' : Set F1PhasePt) (Φ' Ψ' : E₀ → F1PhasePt → F1PhasePt)
        (A' k' : E₀ → F1ZSym → F1ZSym) (Ω : Set E₀) (G : Set F1PhasePt) (P : E₀ → F1ZSym) =>
      let i := F.base.rootAtlas.index c
      let Φ := thm912WindowPhaseV1 w
      let Ψ := thm912WindowPhaseInvV1 w
      let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
      let z₀ := image w q t
      (IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ w.inner ∧ Ω ⊆ B' ∧
      IsOpen G ∧ f1IsConic G ∧ z₀ ∈ G ∧ G ⊆ w.rev ∧ G ⊆ V' ∧ G ⊆ f1ConicSector ∧
      (∀ p ∈ Ω, EqOn (Ψ' p) (Ψ p) G) ∧
      (∀ p ∈ Ω, ∀ z ∈ G, Ψ p z ∈ U' ∩ w.inv ∧ Φ p (Ψ p z) = z ∧ Φ' p (Ψ p z) = z) ∧
      h912InverseEdgeV1 Ω w.tgt w.rev w.inv G Ψ Φ w.kInv w.kQ ∧
      f4FamilyIsAnalytic 0 Ω G P ∧
      f4FamilyIsAnalytic 0 Ω G (fun p => f1ZAdjoint 0 (P p)) ∧
      (∀ p ∈ Ω, g5IsNormalizedUnitary G (P p)) ∧
      h912SymbolEquationV1 0 Ω G (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (P p)) (P p))
        (fun _ => f1ZOne) ∧
      h912SymbolEquationV1 0 Ω G (fun p => f1ZProd 0 0 (P p) (f1ZAdjoint 0 (P p)))
        (fun _ => f1ZOne) ∧
      h912GaugeLawV1 Ω (U' ∩ w.tgt) G Ψ k' w.kInv P ∧
      (∀ p ∈ Ω, ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ G →
        ∀ Q, g5IsNormalizedUnitary Y Q →
        ∀ D, IsOpen D → f1IsConic D → MapsTo (Ψ p) Y D →
        (∀ X, IsOpen X → f1IsConic X → X ⊆ D → X ⊆ U' ∩ w.tgt → MapsTo (Ψ p) Y X →
          ∀ R, f1ZIsAnalytic 0 X R → f1ZEqOn Y (k' p R) (g5Ad Q 0 (w.kInv p R))) →
        f1ZEqOn Y Q (P p)) ∧
      (∀ p ∈ Ω, ∀ {ι κ : Type} (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
          (c c' : OpPhysicalComparison ι κ) (Q : ι → κ → F1ZSym),
        OpNormalizedCompIsoV2 O I c c' Q →
        ∃ D : ι → κ → Set F1PhasePt,
          (∀ i j, IsOpen (D i j) ∧ f1IsConic (D i j) ∧
            D i j ⊆ opCompDtgt O I c.affHom i j ∩ opCompDtgt O I c'.affHom i j ∧
            EqOn (opCompPhaseMap O c.affHom i j) (opCompPhaseMap O c'.affHom i j) (D i j)) ∧
          (∀ i j a b y a' b' y' (t : ℂ), t ≠ 0 →
            let x := O.Q 0 a b y
            let x' := I.Q (c.affHom.base 0) a' b' y'
            AtlasInChart O.OY x i → AtlasInChart I.OY x' j →
            atlasCoord O.phiY x i ∈ c.affHom.Vsrc i → atlasCoord O.phiY x i ∈ c'.affHom.Vsrc i →
            atlasCoord I.phiY x' j ∈ c.affHom.Vtgt j → atlasCoord I.phiY x' j ∈ c'.affHom.Vtgt j →
            AtlasMapsTo O.OY O.phiY I.OY I.phiY c.affHom.Vsrc c.affHom.f x x' →
            AtlasMapsTo O.OY O.phiY I.OY I.phiY c'.affHom.Vsrc c'.affHom.f x x' →
            f1ContactToPhase (atlasCoord I.phiY x' j) t ∈ D i j) ∧
          ∀ i j, w.kInv p = c.kOp i j → k' p = c'.kOp i j →
            ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ G → Y ⊆ D i j →
            EqOn (opCompPhaseMap O c.affHom i j) (Ψ p) Y →
            ∀ X, IsOpen X → f1IsConic X → X ⊆ O.UOp i → MapsTo (Ψ p) Y X →
            f1ZEqOn Y (Q i j) (P p)) ∧
      ∀ Δ Y, IsOpen Δ → Δ ⊆ Ω → IsOpen Y → f1IsConic Y → Y ⊆ G →
        ∀ Q : E₀ → F1ZSym, (∀ p ∈ Δ, f1ZEqOn Y (Q p) (P p)) →
        h912SymbolEquationV1 0 Δ Y P Q ∧ h912SymbolEquationV1 0 Δ Y
          (fun p => f1ZAdjoint 0 (P p)) (fun p => f1ZAdjoint 0 (Q p))) ∧
      ∀ {s₀ : H1PassivePointV1 k} {q₀ : H3ModQ} {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt}
        (I : Thm912MovingModuleChartV1Projective F c s₀ q₀ B₀ U₀),
      s ∈ I.Ω → q ∈ Metric.ball q₀ I.rV →
      ∀ (Λ : Set (H1PassivePointV1 k)) (V₀ : Set H3ModQ) (X N : Set F1PhasePt),
      IsOpen Λ → s ∈ Λ → IsOpen V₀ → q ∈ V₀ →
      IsOpen X → f1IsConic X → x ∈ X → IsOpen N → f1IsConic N → z₀ ∈ N →
      ∃ (Δ : Set (H1PassivePointV1 k)) (V₁ : Set H3ModQ) (M Z : Set F1PhasePt) (z h : ℝ),
      let act := fun p => h912RechartActV1 (Q p) p.2 i (w.kQ (pack p))
      let act' := fun p => h912RechartActV1 (Q p) p.2 i (A' (pack p))
      let f := fun p => act p (P (pack p))
      let g := fun p => act p (f1ZAdjoint 0 (P (pack p)))
      let st := fun p R => I.straight p (w.kQ (pack p) R)
      IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ Λ ∧ Δ ⊆ I.Ω ∧ Δ ⊆ pack ⁻¹' Ω ∧
      IsOpen V₁ ∧ q ∈ V₁ ∧ V₁ ⊆ V₀ ∧ V₁ ⊆ Metric.ball q₀ I.rV ∧
      Δ ×ˢ V₁ ⊆ thm912WindowDomainV1 w ∧
      IsOpen M ∧ f1IsConic M ∧ x ∈ M ∧ M ⊆ X ∧ M ⊆ w.inv ∧ M ⊆ U' ∧
      IsOpen Z ∧ f1IsConic Z ∧ z₀ ∈ Z ∧ Z ⊆ N ∧ Z ⊆ G ∧
      0 < z ∧ z ≤ I.rZ ∧ 0 < h ∧ h ≤ I.rTh ∧
      (∀ p ∈ Δ, MapsTo (I.phi p) (h3Tube V₁ z h) M ∧ MapsTo (Φ (pack p)) M Z ∧
        EqOn (Φ' (pack p)) (Φ (pack p)) M ∧
        ∀ u ∈ V₁, ∀ b : ℂ, b ≠ 0 →
          let y := f1ContactToPhase (thm912WindowRayV1 w p u) b
          y ∈ M ∧ Φ (pack p) y ∈ Z ∧ Ψ (pack p) (Φ (pack p) y) = y) ∧
      ∀ Δ' Y, IsOpen Δ' → Δ' ⊆ Δ → IsOpen Y → Y ⊆ V₁ →
      let W := h1SymbolCone Y
      let T := h3Tube Y z h
      (∀ p ∈ Δ',
        let μ := pack p
        let R := st p (P μ)
        let old := (Q p).modAct p.2 i
        h912RechartedModuleV1 (Q p) p.2 i (w.kQ μ) M Z W ∧
        h912RechartedModuleV1 (Q p) p.2 i (A' μ) M Z W ∧
        g5IsNormalizedUnitary Z (P μ) ∧ g5IsNormalizedUnitary T R ∧
        f1IsConeLocalSystemIso ((Q p).coneLocSys p.2) ((Q p).coneLocSys p.2) (fun _ _ => 1) ∧
        1 * (Q p).coneFrame p.2 = (Q p).coneFrame p.2 ∧
        (∀ u ∈ W, (Q p).skyFrame p.2 i u.1 ≠ 0) ∧
        h4IsOpModSemiOn Z W W (act' p) (act p) id (f p) ∧
        h4IsOpModSemiOn Z W W (act p) (act' p) id (g p) ∧
        (∀ D, IsOpen D → f1IsConic D → D ⊆ U' ∩ w.tgt → MapsTo (Ψ μ) Z D →
          h4IsOpModSemiOn D W W old (act p) (w.kInv μ) id ∧
          h4IsOpModSemiOn D W W old (act' p) (k' μ) id ∧
          h4IsOpModSemiOn D W W old (act p) (k' μ) (f p)) ∧
        (∀ l b, opModIsAnalytic l W b →
          opModEqOn W (g p (f p b)) b ∧ opModEqOn W (f p (g p b)) b ∧
          opModEqOn W (f p b) (act' p (P μ) b) ∧
          opModEqOn W (g p b) (act' p (f1ZAdjoint 0 (P μ)) b)) ∧
        (∀ b : H1SymbolSection W,
          (∀ u ∈ W, opModPrincipal 0 (f p b.val) u.1 u.2 = opModPrincipal 0 b.val u.1 u.2 ∧
            opModPrincipal 0 (g p b.val) u.1 u.2 = opModPrincipal 0 b.val u.1 u.2) ∧
          ∃ (hf : opModIsAnalytic 0 W (f p b.val)) (hg : opModIsAnalytic 0 W (g p b.val)),
          ∀ u (hu : u ∈ W) (L : OpModDomLiftsInto (Q p) p.2 i M W),
            (Quot.mk _ ⟨M,W,L,hu,⟨f p b.val,hf⟩⟩ : H1RootGermV1 (Q p) p.2 i u) =
              Quot.mk _ ⟨M,W,L,hu,b⟩ ∧
            (Quot.mk _ ⟨M,W,L,hu,⟨g p b.val,hg⟩⟩ : H1RootGermV1 (Q p) p.2 i u) =
              Quot.mk _ ⟨M,W,L,hu,b⟩) ∧
        ∀ (V : Set H3ModQ) (r t : ℝ) (ψ ψ' : F1ZSym → F1ZSym)
          (B B' C : OpModSec → OpModSec),
          let W₀ := h1SymbolCone V
          let S := h3Tube V r t
          IsOpen V → IsPreconnected V → V.Nonempty → 0 < r → 0 < t →
          h4IsOpModSemiOn S W₀ W h4GermStdModAct h4GermStdModAct ψ B →
          h4IsOpModSemiOn S W₀ W h4GermStdModAct h4GermStdModAct ψ' B' →
          (∀ m A, f1ZIsAnalytic m S A → f1ZIsAnalytic m T (ψ A) ∧
            f1ZIsAnalytic m T (ψ' A) ∧ f1ZEqOn T (ψ' A) (g5Ad R m (ψ A))) →
          (∀ d v, opModIsAnalytic d W₀ v → opModEqOn W₀ (C (B v)) v) →
          (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W₀ (C v) ∧ opModEqOn W (B (C v)) v) →
          (∀ d u v, opModIsAnalytic d W u → opModIsAnalytic d W v → opModEqOn W u v →
            opModEqOn W₀ (C u) (C v)) →
          (∀ d a v, opModIsAnalytic d W v → opModEqOn W₀ (C (opModSmul a v)) (opModSmul a (C v))) →
          (∃ u ∈ W, opModPrincipal 0 (B opModGen0) u.1 u.2 ≠ 0 ∧
            opModPrincipal 0 (B' opModGen0) u.1 u.2 = opModPrincipal 0 (B opModGen0) u.1 u.2) →
          ∀ d v, opModIsAnalytic d W₀ v →
            opModEqOn W (B' v) (h4GermStdModAct R (B v)) ∧
            ∀ b, opModIsAnalytic d W b → opModEqOn W (B v) (I.iso p b) →
              opModEqOn W (B' v) (I.iso p (f p b))) ∧
      ∀ l (b : H1PassivePointV1 k → OpModSec),
        (∀ p ∈ Δ', opModIsAnalytic l W (b p)) →
        h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (b p)) →
        ∀ R : E₀ → F1ZSym, R = P ∨ R = (fun μ => f1ZAdjoint 0 (P μ)) →
          let L := fun p => st p (R (pack p))
          let a := fun p => I.iso p (act p (R (pack p)) (b p))
          let model := fun p => opStdModAct 0 l (L p) (I.iso p (b p))
          f4FamilyIsAnalytic 0 Δ' T L ∧
          (∀ p ∈ Δ', opModEqOn W (a p) (model p)) ∧
          h4JointModuleFamilyV1 Δ' Y l a ∧ h4JointModuleFamilyV1 Δ' Y l model ∧
          ∀ v : H1PassivePointV1 k → OpModSec, (∀ p ∈ Δ', opModEqOn W (v p) (a p)) →
            h4JointModuleFamilyV1 Δ' Y l v ∧
            ∀ (m : ℤ) (n : ℕ) (x : H1PassivePointV1 k × H3ModPt), x ∈ Δ' ×ˢ h3ConeDom Y →
              h5JetEq n x (fun y => v y.1 m (y.2.1 0,y.2.1 1) y.2.2)
                (fun y => model y.1 m (y.2.1 0,y.2.1 1) y.2.2)
    ∀ {c : α} {w : Thm912QuantizedWindowV1 k ι},
    Thm912ValidQuantizedWindowV1Projective Can β F c w →
    ∀ (q : H3ModQ) (t : ℂ), (s,q) ∈ thm912WindowDomainV1 w → t ≠ 0 →
    ∀ {B' : Set E₀} {S' U' V' W' : Set F1PhasePt}
      {Φ' Ψ' : E₀ → F1PhasePt → F1PhasePt} {A' k' : E₀ → F1ZSym → F1ZSym},
    h912InverseEdgeV1 B' S' U' V' W' Φ' Ψ' A' k' →
    p₀ ∈ B' → image w q t ∈ V' →
    ∀ H : Set (E₀ × F1PhasePt), IsOpen H → (p₀,image w q t) ∈ H →
    (∀ x ∈ H, Ψ' x.1 x.2 = thm912WindowPhaseInvV1 w x.1 x.2) →
    ∃ (Ω : Set E₀) (G : Set F1PhasePt) (P : E₀ → F1ZSym),
      result c w q t B' U' V' Φ' Ψ' A' k' Ω G P ∧
    ∀ {cj : α} {wj : Thm912QuantizedWindowV1 k ι},
    Thm912ValidQuantizedWindowV1Projective Can β F cj wj →
    ∀ (qj : H3ModQ) (tj : ℂ), (s,qj) ∈ thm912WindowDomainV1 wj → tj ≠ 0 →
    ∀ {Bj : Set E₀} {Sj Uj Vj Wj : Set F1PhasePt}
      {Φj Ψj : E₀ → F1PhasePt → F1PhasePt} {Aj kj : E₀ → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Bj Sj Uj Vj Wj Φj Ψj Aj kj →
    p₀ ∈ Bj → image wj qj tj ∈ Vj →
    ∀ Hj : Set (E₀ × F1PhasePt), IsOpen Hj → (p₀,image wj qj tj) ∈ Hj →
    (∀ x ∈ Hj, Ψj x.1 x.2 = thm912WindowPhaseInvV1 wj x.1 x.2) →
    ∃ (Ωj : Set E₀) (Gj : Set F1PhasePt) (Pj : E₀ → F1ZSym),
      result cj wj qj tj Bj Uj Vj Φj Ψj Aj kj Ωj Gj Pj ∧
    let Ψ := thm912WindowPhaseInvV1 w
    let Φ₁ := thm912WindowPhaseV1 wj
    let Ψ₁ := thm912WindowPhaseInvV1 wj
    let z₀ := image w q t
    ∀ {B B₁ Bt Δ₀ Δ₁ : Set E₀}
      {X J M Z N X' J' M' Z' N' St Ut S₁ S₂ D₀ D₁ : Set F1PhasePt}
      {Φ τ : E₀ → F1PhasePt → F1PhasePt}
      {φ φt : E₀ → F1ZSym → F1ZSym} {T T' : E₀ → F1ZSym},
    h912RechartedEdgeV1 B X J M Z N Ψ Φ Φ₁ Ψ₁ w.kInv φ wj.kQ wj.kInv →
    h912RechartedEdgeV1 B₁ X' J' M' Z' N' Ψ' Φ Φj Ψj k' φ Aj kj →
    h912ForwardEdgeV1 Bt St Ut τ φt →
    h912GaugedEdgeV1 Δ₀ X J S₁ D₀ N Ψ Φ Φ₁ Ψ₁ τ w.kInv φ wj.kQ wj.kInv φt T →
    h912GaugedEdgeV1 Δ₁ X' J' S₂ D₁ N' Ψ' Φ Φj Ψj τ k' φ Aj kj φt T' →
    Δ₀ ⊆ B → Δ₀ ⊆ wj.inner → Δ₀ ⊆ Bt → Δ₁ ⊆ B₁ → D₀ ⊆ Z → D₀ ⊆ Ut → D₁ ⊆ Z' →
    (∀ p ∈ Δ₀, EqOn (h912RechartPhaseV1 Ψ Φ Φ₁ p) (τ p) D₀) →
    J ⊆ wj.tgt → N ⊆ wj.rev → M' ∩ M ⊆ U' ∩ w.tgt → J' ∩ J ⊆ Uj ∩ wj.tgt →
    p₀ ∈ Δ₀ → p₀ ∈ Δ₁ → z₀ ∈ D₀ → z₀ ∈ D₁ → τ p₀ z₀ = image wj qj tj →
    let window (Δ : Set E₀) (W I : Set F1PhasePt) :=
      IsOpen Δ ∧ Δ ⊆ ((Δ₀ ∩ Δ₁) ∩ Ω) ∩ Ωj ∧
      IsOpen W ∧ f1IsConic W ∧ W ⊆ (D₀ ∩ D₁) ∩ G ∧
      IsOpen I ∧ f1IsConic I ∧ I ⊆ (N ∩ St) ∩ Gj ∧ ∀ p ∈ Δ, MapsTo (τ p) W I
    let lhs := fun p => f1ZProd 0 0 (T' p) (φt p (Pj p))
    let rhs := fun p => f1ZProd 0 0 (P p) (T p)
    (∃ Δ W I, p₀ ∈ Δ ∧ z₀ ∈ W ∧ τ p₀ z₀ ∈ I ∧ window Δ W I) ∧
    ∀ Δ W I, window Δ W I →
      (∀ p ∈ Δ, g5IsNormalizedUnitary W (lhs p) ∧ g5IsNormalizedUnitary W (rhs p)) ∧
      h912SymbolEquationV1 0 Δ W lhs rhs ∧
      h912SymbolEquationV1 0 Δ W (fun p => f1ZAdjoint 0 (lhs p)) (fun p => f1ZAdjoint 0 (rhs p))

end ProjectiveTwistorEinsteinGerms.Cards
end
