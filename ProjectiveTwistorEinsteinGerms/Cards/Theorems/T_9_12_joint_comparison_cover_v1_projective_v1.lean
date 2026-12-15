module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

set_option maxHeartbeats 2400000 in
/-- H.4 and J.6 for one bounded H.1 family. Fix the canonical models
and rooted comparisons before choosing a finite cover. Every such
cover has the following local laws for its own quantizers. These
include the transported module action, the gauge laws for independent
edges and the fibrewise readings of the given comparisons at any
compatible recentering. The smaller domains may depend on the incidence.
No holomorphic dependence of the assignment of legs is required. -/
def T_9_12_joint_comparison_cover_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites),
    (∃ (N : α → ℕ) (W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι),
      Thm912QuantizedBetaCoverV1Projective Can β F N W) ∧
    ∀ {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    -- (1) Original and transported operator laws through quadruple intersections.
    (∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
      let P := H1PassiveParameterV1 (k+4)
      let π := fun μ : P => (thm912UnpackPointV1 k μ).1
      let Q := fun μ : P => O (π μ).1 (π μ).2
      let p₀ := thm912PackPointV1 s
      let A := O s.1.1 s.1.2
      let idx := F.base.rootAtlas.index
      let i := idx c
      let w := W c u
      let σ := A.modPatch i
      let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
      let Φ := h912OldPhaseV1 Q
      let φ := h912OldOpV1 Q
      let G := @thm912WindowPhaseV1 k ι
      let Ψ := @thm912WindowPhaseInvV1 k ι
      let root (d : α) (v : Fin (N d)) (r : H3ModQ) :=
        let τ := A.modPatch (idx d)
        (s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 (W d v) ∧
        P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)
      let base (B : Set P) :=
        IsOpen B ∧ p₀ ∈ B ∧ B ⊆ π ⁻¹' F.param ∧
        ∀ μ ∈ B, IsIndependentOperatorObjectV2 (L (π μ).1 (π μ).2) (Q μ)
      let edge (B : Set P) (i j : ι) (z : F1PhasePt) :=
        (∃ b : γ, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
          s.1 ∈ (F.base.opParent b).param ∧ z ∈ (F.base.opParent b).U_i) ∧
        ∃ (S T V I : Set F1PhasePt) (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
          z ∈ I ∧ Φ i j p₀ z ∈ V ∧
          (∀ μ ∈ B, S ⊆ (Q μ).UOp j ∧ T ⊆ (Q μ).OOp i j ∧ V ⊆ (Q μ).OOp j i) ∧
          ∀ Γ, IsOpen Γ → Γ ⊆ B →
            h912InverseEdgeV1 Γ S T V I (Φ i j) (Φ j i) (φ i j) (ψ ∘ π)
      let face (B : Set P) (H : Set F1PhasePt) (i j l : ι) :=
        ∀ Γ Z, IsOpen Γ → Γ ⊆ B → IsOpen Z → f1IsConic Z → Z ⊆ H →
          h912OriginalAssociatorV1 Γ Z Q i j l
      (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
      π p₀ = s.1 ∧ Q p₀ = A ∧ w.i = i ∧ w.patch = σ ∧ thm912WindowRayV1 w s q = y ∧
      Thm912QuantizedAtV1 Can β L O w s q ∧
      s ∈ F.base.pointCore ∧ s ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c ∧
      (∃ Ω : Set (H1PassivePointV1 k), IsOpen Ω ∧ s ∈ Ω ∧ Ω ⊆ F.skyParent ∧
        IsOpen w.tgt ∧ f1IsConic w.tgt ∧
        (∀ r ∈ Ω, w.tgt ⊆ (O r.1.1 r.1.2).UOp i) ∧
        ∀ t : ℂ, t ≠ 0 → f1ContactToPhase y t ∈ w.inv ∧ f1ContactToPhase y t ∈ w.tgt) ∧
      ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
      let j := idx d
      let wj := W d v
      let τ := A.modPatch j
      let χ := h912OldAngleV1 σ τ
      χ q = r ∧ (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) ∧
      (∃ (b : γ) (Ω : Set (H1PassivePointV1 k)) (U V : Set H3ModQ),
        H912OldModuleOverlapV1Projective F c d b σ τ Ω U V ∧
        s ∈ Ω ∧ q ∈ U ∧ r ∈ V ∧ Ω ×ˢ U ⊆ thm912WindowDomainV1 w ∧
        Ω ×ˢ V ⊆ thm912WindowDomainV1 wj ∧
        AnalyticOnNhd ℂ χ U ∧ MapsTo χ U V ∧ LeftInvOn (h912OldAngleV1 τ σ) χ U ∧
        ∀ a ∈ Ω, ∀ z ∈ U, ∀ t : ℂ, t ≠ 0 →
          let p := thm912PackPointV1 a
          let y' := thm912WindowRayV1 w a z
          let x := f1ContactToPhase y' t
          let t' := ((Q p).cY i j y')⁻¹ * t
          let x' := f1ContactToPhase (thm912WindowRayV1 wj a (χ z)) t'
          t' ≠ 0 ∧ Φ i j p x = x' ∧ x ∈ w.inv ∧ x' ∈ wj.inv ∧
          x ∈ (F.base.opParent b).U_i ∧ x' ∈ (F.base.opParent b).U_j ∧
          ((z 0,z 1),t) ∈ (Q p).modDom a.2 i ∧
          ((χ z 0,χ z 1),t') ∈ (Q p).modDom a.2 j) ∧
      ∀ (t : ℂ), t ≠ 0 →
        let x := f1ContactToPhase y t
        let xj := Φ i j p₀ x
        x ∈ w.inv ∧ xj ∈ wj.inv ∧
        (∃ B, base B ∧ edge B i j x ∧
          ∃ (Ω : Set P) (D J M Z N X : Set F1PhasePt),
            IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧
            IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ w.inv ∧ J ⊆ wj.inv ∧
            Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
            (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N ∧
              h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj) p (G w p z) = G wj p (Φ i j p z)) ∧
            h912RechartedEdgeV1 Ω X J M Z N (Ψ w) (Φ i j) (G wj) (Ψ wj)
              w.kInv (φ i j) wj.kQ wj.kInv) ∧
        ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
        ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
        let l := idx e
        let wl := W e v'
        let xl := Φ i l p₀ x
        let a := h912RechartOpV1 w.kInv (φ i j) wj.kQ
        let b := h912RechartOpV1 wj.kInv (φ j l) wl.kQ
        let g := h912RechartOpV1 w.kInv (φ i l) wl.kQ
        let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
        let three (B : Set P) (H : Set F1PhasePt) :=
          base B ∧ IsOpen H ∧ f1IsConic H ∧ x ∈ H ∧
          edge B i j x ∧ edge B j l xj ∧ edge B i l x ∧
          Φ j l p₀ xj = xl ∧ face B H i j l
        xl ∈ wl.inv ∧
        (∃ B H, three B H ∧
          ∃ (Ω : Set P) (D M J K Z N T : Set F1PhasePt),
            IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Ω ⊆ wl.inner ∧
            IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
            M ⊆ w.inv ∧ J ⊆ wj.inv ∧ K ⊆ wl.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧ T ⊆ wl.rev ∧
            (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N ∧
              Φ i l p z ∈ K ∧ G wl p (Φ i l p z) ∈ T) ∧
            (∀ p ∈ Ω, ∀ z ∈ M, Φ j l p (Φ i j p z) = Φ i l p z) ∧
            h912RechartedTriangleLawsV1 Ω T Z ξ a b g w.kInv (fun p => (Q p).COp i j l)) ∧
        ∀ (f : α) (v'' : Fin (N f)) (r'' : H3ModQ), root f v'' r'' →
          let n := idx f
          let xn := Φ i n p₀ x
          xn ∈ (W f v'').inv ∧
          ∃ B H R, three B H ∧ IsOpen R ∧ f1IsConic R ∧ xj ∈ R ∧
            edge B i n x ∧ edge B j n xj ∧ edge B l n xl ∧
            Φ l n p₀ xl = xn ∧ Φ j n p₀ xj = xn ∧ Φ l n p₀ (Φ j l p₀ xj) = Φ j n p₀ xj ∧
            (∀ μ ∈ B, H ⊆ (Q μ).O4Op i j l n) ∧
            face B H i l n ∧ face B H i j n ∧ face B R j l n ∧
            ∃ (Ω : Set P) (D M J Z N : Set F1PhasePt),
              IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧
              IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
              M ⊆ w.inv ∧ J ⊆ wj.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
              (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N) ∧
              h912RechartedAssociatorV1 Ω Z w.kInv (fun p => (Q p).COp i j l) ∧
              h912RechartedAssociatorV1 Ω Z w.kInv (fun p => (Q p).COp i l n) ∧
              h912RechartedAssociatorV1 Ω Z w.kInv (fun p => (Q p).COp i j n) ∧
              h912RechartedAssociatorV1 Ω N wj.kInv (fun p => (Q p).COp j l n) ∧
              h912SymbolEquationV1 0 Ω Z
                (fun p => f1ZProd 0 0 (w.kInv p ((Q p).COp i j l)) (w.kInv p ((Q p).COp i l n)))
                (fun p => f1ZProd 0 0 (a p (wj.kInv p ((Q p).COp j l n))) (w.kInv p ((Q p).COp i j n)))) ∧

    -- (2) The two module cones, root readings and inverse in the transported chart.
    (∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ)
        (d : α) (v : Fin (N d)) (r : H3ModQ),
      let P := H1PassiveParameterV1 (k+4)
      let π := fun μ : P => (thm912UnpackPointV1 k μ).1
      let Q := fun μ : P => O (π μ).1 (π μ).2
      let p₀ := thm912PackPointV1 s
      let A := O s.1.1 s.1.2
      let R := F.base.rootAtlas
      let i := R.index c
      let j := R.index d
      let w := W c u
      let wj := W d v
      let σ := A.modPatch i
      let τ := A.modPatch j
      let χ := h912OldAngleV1 σ τ
      let mark := h912OldMarkV1Projective F c d σ τ
      let Φ := h912OldPhaseV1 Q i j
      let φ := h912OldOpV1 Q i j
      let G := @thm912WindowPhaseV1 k ι
      let Ψ := @thm912WindowPhaseInvV1 k ι
      let K := h912RechartOpV1 w.kInv φ wj.kQ
      (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
      (s,r) ∈ F.base.rootCore d → (s,r) ∈ thm912WindowDomainV1 wj →
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
      ∀ (t : ℂ), t ≠ 0 →
      let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
      χ q = r ∧ w.i = i ∧ wj.i = j ∧ w.patch = σ ∧ wj.patch = τ ∧
      ∃ (b : γ) (Ω : Set P) (Δ : Set (H1PassivePointV1 k)) (Ui Uj : Set H3ModQ)
        (I J M Z N X : Set F1PhasePt),
      H912OldModuleOverlapV1Projective F c d b σ τ Δ Ui Uj ∧
      s ∈ Δ ∧ q ∈ Ui ∧ r ∈ Uj ∧ Uj = χ '' Ui ∧
      Δ ×ˢ Ui ⊆ thm912WindowDomainV1 w ∧ Δ ×ˢ Uj ⊆ thm912WindowDomainV1 wj ∧
      AnalyticOnNhd ℂ mark (Δ ×ˢ Ui) ∧
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Δ ⊆ thm912PackPointV1 ⁻¹' Ω ∧
      IsOpen I ∧ f1IsConic I ∧ x ∈ I ∧ Φ p₀ x ∈ J ∧ I ⊆ M ∧
      M ⊆ w.inv ∧ J ⊆ wj.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
      (∀ p ∈ Ω, M ⊆ (Q p).OOp i j ∧ X ⊆ (Q p).UOp j ∧
        ∀ z ∈ I, G w p z ∈ Z ∧ Φ p z ∈ J ∧ G wj p (Φ p z) ∈ N ∧
          h912RechartPhaseV1 (Ψ w) Φ (G wj) p (G w p z) = G wj p (Φ p z)) ∧
      h912RechartedEdgeV1 Ω X J M Z N (Ψ w) Φ (G wj) (Ψ wj) w.kInv φ wj.kQ wj.kInv ∧
      ∀ h ∈ Δ,
      let p := thm912PackPointV1 h
      let B := O h.1.1 h.1.2
      let tr := B.tauMod h.2 i j
      let act := h912RechartActV1 B h.2 i (w.kQ p)
      let actJ := h912RechartActV1 B h.2 j (wj.kQ p)
      let F₀ : OpModSec → OpModSec := id
      Q p = B ∧ OpIsLocallyStandardModuleAtV2 B h.2 ∧
      f1IsConeLocalSystemIso (B.coneLocSys h.2) (B.coneLocSys h.2) (fun _ _ => 1) ∧
      1 * B.coneFrame h.2 = B.coneFrame h.2 ∧ F₀ opModGen0 = opModGen0 ∧
      (∀ z ∈ Ui, ∀ l : ℂ, l ≠ 0 →
        let y := thm912WindowRayV1 w h z
        let ξ := f1ContactToPhase y l
        let l' := (B.cY i j y)⁻¹ * l
        let η := f1ContactToPhase (thm912WindowRayV1 wj h (χ z)) l'
        ξ ∈ I ∧ l' ≠ 0 ∧ Φ p ξ = η ∧ η ∈ J ∧ mark (h,z) ≠ 0 ∧
        opModPrincipal 0 (tr opModGen0) (z 0,z 1) l = h912OldRootV1Projective F c d (h,z) ∧
        B.cY i j y * B.skyFrame h.2 i (z 0,z 1) =
          h912OldRootV1Projective F c d (h,z) * B.skyFrame h.2 j (χ z 0,χ z 1)) ∧
      ∃ Rv : OpModSec → OpModSec, ∀ Y ⊆ Ui, IsOpen Y →
        let Zi := h1SymbolCone Y
        let Zj := h1SymbolCone (χ '' Y)
        OpModOvPair B h.2 i j Zj Zi ∧ OpModOvPair B h.2 j i Zi Zj ∧
        h912RechartedModuleV1 B h.2 i (w.kQ p) I Z Zi ∧
        h912RechartedModuleV1 B h.2 j (wj.kQ p) J N Zj ∧
        (∀ m l P v, f1ZIsAnalytic m M P → opModIsAnalytic l Zi v →
          f1ZIsAnalytic m Z (w.kInv p P) ∧
          opModEqOn Zi (F₀ (B.modAct h.2 i P v)) (act (w.kInv p P) (F₀ v))) ∧
        (∀ l v, opModIsAnalytic l Zj v →
          opModIsAnalytic l Zi (tr v) ∧ opModEqOn Zj (Rv (tr v)) v ∧
          opModEqOn Zi (F₀ (tr v)) (act f1ZOne (tr (F₀ v))) ∧
          ∀ m P, f1ZIsAnalytic m N P →
            f1ZIsAnalytic m Z (K p P) ∧
            opModEqOn Zi (tr (actJ P v)) (B.modAct h.2 i (φ p (wj.kQ p P)) (tr v)) ∧
            opModEqOn Zi (tr (actJ P v)) (act (K p P) (tr v))) ∧
        (∀ l v, opModIsAnalytic l Zi v →
          opModIsAnalytic l Zj (Rv v) ∧ opModEqOn Zi (tr (Rv v)) v ∧
          opModEqOn Zj (F₀ (Rv v)) (actJ f1ZOne (Rv (F₀ v))) ∧
          (∀ u, opModIsAnalytic l Zj u → opModEqOn Zi (tr u) v → opModEqOn Zj u (Rv v)) ∧
          ∀ m P, f1ZIsAnalytic m N P →
            opModEqOn Zj (Rv (act (K p P) v)) (actJ P (Rv v))) ∧
        ∀ (Li : OpModDomLiftsInto B h.2 i I Zi) (Lj : OpModDomLiftsInto B h.2 j J Zj)
          (a₀ : h ∈ R.X c) (b₀ : h ∈ R.X d)
          (z z' : (ℂ × ℂ) × ℂ), p1p1Coord σ τ z.1 = z'.1 →
          ∀ (hz : z ∈ Zi) (hz' : z' ∈ Zj)
            (ri : z ∈ h1SymbolCone (R.V c)) (rj : z' ∈ h1SymbolCone (R.V d))
            (v : H1SymbolSection Zj) (hv : opModIsAnalytic 0 Zi (tr v.val)),
          h1GermAngularReadV1 (R.line c) h a₀ z ri
            (Quot.mk _ ⟨I,Zi,Li,hz,⟨tr v.val,hv⟩⟩) =
          B.rootTrans i j h.2 σ.1 σ.2 z.1 *
            h1GermAngularReadV1 (R.line d) h b₀ z' rj (Quot.mk _ ⟨J,Zj,Lj,hz',v⟩)) ∧

    -- (3) The old associator and its image act on the same sections on a triple.
    (∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
      let P := H1PassiveParameterV1 (k+4)
      let π := fun μ : P => (thm912UnpackPointV1 k μ).1
      let Q := fun μ : P => O (π μ).1 (π μ).2
      let p₀ := thm912PackPointV1 s
      let A := O s.1.1 s.1.2
      let idx := F.base.rootAtlas.index
      let i := idx c
      let w := W c u
      let σ := A.modPatch i
      let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
      let Φ := h912OldPhaseV1 Q
      let φ := h912OldOpV1 Q
      let G := @thm912WindowPhaseV1 k ι
      let Ψ := @thm912WindowPhaseInvV1 k ι
      let root (d : α) (v : Fin (N d)) (r : H3ModQ) :=
        let τ := A.modPatch (idx d)
        (s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 (W d v) ∧
        P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)
      let base (B : Set P) :=
        IsOpen B ∧ p₀ ∈ B ∧ B ⊆ π ⁻¹' F.param ∧
        ∀ μ ∈ B, IsIndependentOperatorObjectV2 (L (π μ).1 (π μ).2) (Q μ)
      let edge (B : Set P) (i j : ι) (z : F1PhasePt) :=
        (∃ b : γ, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
          s.1 ∈ (F.base.opParent b).param ∧ z ∈ (F.base.opParent b).U_i) ∧
        ∃ (S T V I : Set F1PhasePt) (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
          z ∈ I ∧ Φ i j p₀ z ∈ V ∧
          (∀ μ ∈ B, S ⊆ (Q μ).UOp j ∧ T ⊆ (Q μ).OOp i j ∧ V ⊆ (Q μ).OOp j i) ∧
          ∀ Γ, IsOpen Γ → Γ ⊆ B →
            h912InverseEdgeV1 Γ S T V I (Φ i j) (Φ j i) (φ i j) (ψ ∘ π)
      let face (B : Set P) (H : Set F1PhasePt) (i j l : ι) :=
        ∀ Γ Z, IsOpen Γ → Γ ⊆ B → IsOpen Z → f1IsConic Z → Z ⊆ H →
          h912OriginalAssociatorV1 Γ Z Q i j l
      (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
      ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
      let j := idx d
      let wj := W d v
      ∀ (t : ℂ), t ≠ 0 →
        let x := f1ContactToPhase y t
        let xj := Φ i j p₀ x
        ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
        ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
        let l := idx e
        let wl := W e v'
        let xl := Φ i l p₀ x
        let a := h912RechartOpV1 w.kInv (φ i j) wj.kQ
        let b := h912RechartOpV1 wj.kInv (φ j l) wl.kQ
        let g := h912RechartOpV1 w.kInv (φ i l) wl.kQ
        let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
        let χ := h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj)
        let η := h912RechartPhaseV1 (Ψ wj) (Φ j l) (G wl)
        let three (B : Set P) (H : Set F1PhasePt) :=
          base B ∧ IsOpen H ∧ f1IsConic H ∧ x ∈ H ∧
          edge B i j x ∧ edge B j l xj ∧ edge B i l x ∧
          Φ j l p₀ xj = xl ∧ face B H i j l
        π p₀ = s.1 ∧ Q p₀ = A ∧ thm912WindowRayV1 w s q = y ∧
        x ∈ w.inv ∧ xj ∈ wj.inv ∧ xl ∈ wl.inv ∧
        ∃ B H, three B H ∧
          ∃ (Ω : Set P) (D M J X K Z N T : Set F1PhasePt),
            IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Ω ⊆ wl.inner ∧
            IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
            M ⊆ w.inv ∧ J ⊆ wj.inv ∧ K ⊆ wl.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧ T ⊆ wl.rev ∧
            (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N ∧
              Φ i l p z ∈ K ∧ G wl p (Φ i l p z) ∈ T ∧
              χ p (G w p z) = G wj p (Φ i j p z) ∧ ξ p (G w p z) = G wl p (Φ i l p z)) ∧
            h912RechartedEdgeV1 Ω X J M Z N (Ψ w) (Φ i j) (G wj) (Ψ wj)
              w.kInv (φ i j) wj.kQ wj.kInv ∧
            h912ForwardEdgeV1 Ω K X (Φ j l) (φ j l) ∧
            h912ForwardEdgeV1 Ω K M (Φ i l) (φ i l) ∧
            h912ForwardEdgeV1 Ω T K (G wl) wl.kQ ∧
            h912ForwardEdgeV1 Ω T N η b ∧ h912ForwardEdgeV1 Ω T Z ξ g ∧
            AnalyticOnNhd ℂ (fun u : P × F1PhasePt => η u.1 u.2) (Ω ×ˢ N) ∧
            AnalyticOnNhd ℂ (fun u : P × F1PhasePt => ξ u.1 u.2) (Ω ×ˢ Z) ∧
            (∀ p ∈ Ω, ∀ z ∈ M, Φ j l p (Φ i j p z) = Φ i l p z) ∧
            (∀ p ∈ Ω, ∀ z ∈ Z, η p (χ p z) = ξ p z) ∧
            h912RechartedTriangleLawsV1 Ω T Z ξ a b g w.kInv (fun p => (Q p).COp i j l) ∧
            h912OriginalAssociatorV1 Ω M Q i j l ∧
            ∀ Vi ∈ 𝓝 q, ∀ Vj ∈ 𝓝 r, ∀ Vl ∈ 𝓝 r',
            ∃ (Δ : Set (H1PassivePointV1 k)) (Uᵢ Uⱼ Uₗ : Set H3ModQ),
              IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ F.skyParent ∧ MapsTo thm912PackPointV1 Δ Ω ∧
              IsOpen Uᵢ ∧ q ∈ Uᵢ ∧ Uᵢ ⊆ Vi ∧ Δ ×ˢ Uᵢ ⊆ thm912WindowDomainV1 w ∧
              IsOpen Uⱼ ∧ r ∈ Uⱼ ∧ Uⱼ ⊆ Vj ∧ Δ ×ˢ Uⱼ ⊆ thm912WindowDomainV1 wj ∧
              IsOpen Uₗ ∧ r' ∈ Uₗ ∧ Uₗ ⊆ Vl ∧ Δ ×ˢ Uₗ ⊆ thm912WindowDomainV1 wl ∧
              ∀ z ∈ Δ,
                let p := thm912PackPointV1 z
                let R := Q p
                let Zi := h1SymbolCone Uᵢ
                let Zj := h1SymbolCone Uⱼ
                let Zl := h1SymbolCone Uₗ
                let C := R.COp i j l
                let C' := w.kInv p C
                R = O z.1.1 z.1.2 ∧
                OpModOvPair R z.2 i j Zj Zi ∧ OpModOvPair R z.2 j l Zl Zj ∧
                OpModOvPair R z.2 i l Zl Zi ∧ Zi ⊆ opModDom3 R z.2 i j l ∧
                h912RechartedModuleV1 R z.2 i (w.kQ p) D Z Zi ∧
                h912RechartedModuleV1 R z.2 j (wj.kQ p) J N Zj ∧
                h912RechartedModuleV1 R z.2 l (wl.kQ p) K T Zl ∧
                f1ZIsAnalytic 0 Z C' ∧ f1FirstUnitClass Z C' ∧
                ∀ d v, opModIsAnalytic d Zl v →
                  let m := R.tauMod z.2 i l v
                  let n := R.tauMod z.2 i j (R.tauMod z.2 j l v)
                  let act := h912RechartActV1 R z.2 i (w.kQ p)
                  opModIsAnalytic d Zi m ∧ opModIsAnalytic d Zi n ∧
                  opModEqOn Zi n (R.modAct z.2 i C m) ∧
                  opModEqOn Zi (R.modAct z.2 i C m) (act C' m) ∧
                  opModEqOn Zi n (act C' m)) ∧

    -- (4) An inverse edge at each double and unique comparison with another quantization.
    (∀ (c : α) (u : Fin (N c)) (d : α) (v : Fin (N d)),
      let P := H1PassiveParameterV1 (k+4)
      let π := fun μ : P => (thm912UnpackPointV1 k μ).1
      let Q := fun μ : P => O (π μ).1 (π μ).2
      let i := F.base.rootAtlas.index c
      let j := F.base.rootAtlas.index d
      let w := W c u
      let wj := W d v
      let Φ := h912OldPhaseV1 Q i j
      let φ := h912OldOpV1 Q i j
      let G := @thm912WindowPhaseV1 k ι
      let Ψ := @thm912WindowPhaseInvV1 k ι
      let χ := h912RechartPhaseV1 (Ψ w) Φ (G wj)
      let K := h912RechartOpV1 w.kInv φ wj.kQ
      let edge (B : Set P) (X J M Z N : Set F1PhasePt) :=
        h912RechartedEdgeV1 B X J M Z N (Ψ w) Φ (G wj) (Ψ wj) w.kInv φ wj.kQ wj.kInv
      (∀ {B X J M Z N}, edge B X J M Z N →
        B ⊆ wj.inner → J ⊆ wj.inv → Z ⊆ w.rev → N ⊆ wj.rev →
        ∀ {Bt St Ut Vt Wt} {f g : P → F1PhasePt → F1PhasePt} {A R : P → F1ZSym → F1ZSym},
        h912InverseEdgeV1 Bt St Ut Vt Wt f g A R →
        ∀ p₀ ∈ B, p₀ ∈ Bt → ∀ z₀ ∈ Z, z₀ ∈ Wt →
        ∀ H : Set (P × F1PhasePt), IsOpen H → (p₀,z₀) ∈ H →
        (∀ y ∈ H, χ y.1 y.2 = f y.1 y.2) →
        ∃ (Ω : Set P) (D : Set F1PhasePt) (U : P → F1ZSym),
          IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bt ∧
          IsOpen D ∧ f1IsConic D ∧ z₀ ∈ D ∧ D ⊆ Z ∧ D ⊆ Wt ∧ D ⊆ f1ConicSector ∧
          (∀ p ∈ Ω, EqOn (χ p) (f p) D) ∧
          h912GaugedEdgeV1 Ω X J (N ∩ St) D N (Ψ w) Φ (G wj) (Ψ wj) f
            w.kInv φ wj.kQ wj.kInv A U ∧
          (∀ p ∈ Ω, ∀ z ∈ D, Ψ w p z ∈ M ∧ Φ p (Ψ w p z) ∈ J ∧
            f p z ∈ N ∩ Vt ∧ f p z ∈ St ∧ Ψ wj p (f p z) = Φ p (Ψ w p z) ∧ g p (f p z) = z) ∧
          (∀ p ∈ Ω, J ⊆ (Q p).UOp j) ∧
          (∀ p ∈ Ω, ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ D →
            ∀ T, g5IsNormalizedUnitary Y T →
            (∀ V, IsOpen V → f1IsConic V → V ⊆ J → MapsTo (fun z => Φ p (Ψ w p z)) Y V →
              ∀ P, f1ZIsAnalytic 0 V P →
                f1ZEqOn Y (w.kInv p (φ p P)) (g5Ad T 0 (A p (wj.kInv p P)))) →
            f1ZEqOn Y T (U p)) ∧
          (∀ {B' X' J' M' Z' N' Ω' S' D' U'}, edge B' X' J' M' Z' N' →
            h912GaugedEdgeV1 Ω' X' J' S' D' N' (Ψ w) Φ (G wj) (Ψ wj) f
              w.kInv φ wj.kQ wj.kInv A U' →
            ∀ p ∈ Ω, p ∈ B' → p ∈ Ω' → ∀ Y, IsOpen Y → f1IsConic Y →
              Y ⊆ D → Y ⊆ Z' → Y ⊆ D' → f1ZEqOn Y (U' p) (U p)) ∧
          (∀ p ∈ Ω, ∀ {κ : Type} (I : IndependentOperatorTuple κ)
              (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym)
              (T : ι → ι → κ → κ → F1ZSym),
            h4c2cHasOperatorOverlapUnits (Q p) I h k T →
            ∀ a b, w.kInv p = k i a → wj.kInv p = k j b → A p = I.phiOp a b →
            ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ D → Y ⊆ opCompDov (Q p) I h i j a b →
            EqOn (fun z => opCompPhaseMap (Q p) h j b
              (f1ContactSymplect (I.phiY a b) (I.cY a b) z)) (fun z => Φ p (Ψ w p z)) Y →
            f1ZEqOn Y (T i j a b) (U p)) ∧
          ∀ Δ Y, IsOpen Δ → Δ ⊆ Ω → IsOpen Y → f1IsConic Y → Y ⊆ D →
            ∀ T : P → F1ZSym, (∀ p ∈ Δ, f1ZEqOn Y (T p) (U p)) →
            h912SymbolEquationV1 0 Δ Y U T ∧ h912SymbolEquationV1 0 Δ Y
              (fun p => f1ZAdjoint 0 (U p)) (fun p => f1ZAdjoint 0 (T p))) ∧
      ∀ (s : H1PassivePointV1 k) (q r : H3ModQ),
        let p₀ := thm912PackPointV1 s
        let A := O s.1.1 s.1.2
        let σ := A.modPatch i
        let τ := A.modPatch j
        let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
        (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
        (s,r) ∈ F.base.rootCore d → (s,r) ∈ thm912WindowDomainV1 wj →
        P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
        ∀ t : ℂ, t ≠ 0 →
        let x := f1ContactToPhase y t
        let xj := Φ p₀ x
        let z₀ := G w p₀ x
        let zj := G wj p₀ xj
        Q p₀ = A ∧ thm912WindowRayV1 w s q = y ∧
        x ∈ w.inv ∧ xj ∈ wj.inv ∧ χ p₀ z₀ = zj ∧
        (∃ (B : Set P) (D X J M Z N : Set F1PhasePt),
          IsOpen B ∧ p₀ ∈ B ∧ B ⊆ w.inner ∧ B ⊆ wj.inner ∧
          IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧
          M ⊆ w.inv ∧ J ⊆ wj.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
          z₀ ∈ Z ∧ zj ∈ N ∧
          (∀ p ∈ B, ∀ z ∈ D, G w p z ∈ Z ∧ Φ p z ∈ J ∧ G wj p (Φ p z) ∈ N ∧
            χ p (G w p z) = G wj p (Φ p z)) ∧ edge B X J M Z N) ∧
        ∃ (Ω : Set P) (S U V I : Set F1PhasePt) (R : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
          p₀ ∈ Ω ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Ω ⊆ π ⁻¹' F.param ∧
          z₀ ∈ I ∧ zj ∈ V ∧
          h912InverseEdgeV1 Ω S U V I χ
            (h912RechartPhaseV1 (Ψ wj) (h912OldPhaseV1 Q j i) (G w)) K
            (h912RechartOpV1 wj.kInv (R ∘ π) w.kQ)) ∧

    -- (5) Three independent edges, their gauges and both associators with mixed jets.
    (∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
      let P := H1PassiveParameterV1 (k+4)
      let π := fun μ : P => (thm912UnpackPointV1 k μ).1
      let Q := fun μ : P => O (π μ).1 (π μ).2
      let p₀ := thm912PackPointV1 s
      let A := O s.1.1 s.1.2
      let idx := F.base.rootAtlas.index
      let i := idx c
      let w := W c u
      let σ := A.modPatch i
      let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
      let Φ := h912OldPhaseV1 Q
      let φ := h912OldOpV1 Q
      let G := @thm912WindowPhaseV1 k ι
      let Ψ := @thm912WindowPhaseInvV1 k ι
      let root (d : α) (v : Fin (N d)) (r : H3ModQ) :=
        let τ := A.modPatch (idx d)
        (s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 (W d v) ∧
        P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)
      (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
      ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
      let j := idx d
      let wj := W d v
      ∀ (t : ℂ), t ≠ 0 →
        let x := f1ContactToPhase y t
        let xj := Φ i j p₀ x
        ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
        ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
        let l := idx e
        let wl := W e v'
        let xl := Φ i l p₀ x
        let a := h912RechartOpV1 w.kInv (φ i j) wj.kQ
        let b := h912RechartOpV1 wj.kInv (φ j l) wl.kQ
        let g := h912RechartOpV1 w.kInv (φ i l) wl.kQ
        let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
        let χ := h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj)
        let η := h912RechartPhaseV1 (Ψ wj) (Φ j l) (G wl)
        let z₀ := G w p₀ x
        let zj := G wj p₀ xj
        let zl := G wl p₀ xl
        let Cs := fun p => (Q p).COp i j l
        π p₀ = s.1 ∧ Q p₀ = A ∧ thm912WindowRayV1 w s q = y ∧
        x ∈ w.inv ∧ xj ∈ wj.inv ∧ xl ∈ wl.inv ∧ Φ j l p₀ xj = xl ∧
        χ p₀ z₀ = zj ∧ η p₀ zj = zl ∧ ξ p₀ z₀ = zl ∧
        ∃ (Ω Ω₂ Ω₃ : Set P) (X J M Z N T X₂ J₂ M₂ Z₂ N₂ X₃ J₃ M₃ Z₃ N₃ : Set F1PhasePt),
          h912OriginalAssociatorV1 Ω M Q i j l ∧
          h912RechartedTriangleLawsV1 Ω T Z ξ a b g w.kInv Cs ∧
          h912RechartedEdgeV1 Ω X J M Z N (Ψ w) (Φ i j) (G wj) (Ψ wj)
            w.kInv (φ i j) wj.kQ wj.kInv ∧
          h912RechartedEdgeV1 Ω₂ X₂ J₂ M₂ Z₂ N₂ (Ψ wj) (Φ j l) (G wl) (Ψ wl)
            wj.kInv (φ j l) wl.kQ wl.kInv ∧
          h912RechartedEdgeV1 Ω₃ X₃ J₃ M₃ Z₃ N₃ (Ψ w) (Φ i l) (G wl) (Ψ wl)
            w.kInv (φ i l) wl.kQ wl.kInv ∧
          ∀ {A₁ A₂ A₃ : Set P} {S₁ D₁ V₁ W₁ S₂ D₂ V₂ W₂ S₃ D₃ V₃ W₃ : Set F1PhasePt}
            {f h m f' h' m' : P → F1PhasePt → F1PhasePt} {a' b' g' R₁ R₂ R₃ : P → F1ZSym → F1ZSym},
          h912InverseEdgeV1 A₁ S₁ D₁ V₁ W₁ f f' a' R₁ →
          h912InverseEdgeV1 A₂ S₂ D₂ V₂ W₂ h h' b' R₂ →
          h912InverseEdgeV1 A₃ S₃ D₃ V₃ W₃ m m' g' R₃ →
          p₀ ∈ A₁ → p₀ ∈ A₂ → p₀ ∈ A₃ → z₀ ∈ W₁ → zj ∈ W₂ → z₀ ∈ W₃ →
          (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,z₀), χ y.1 y.2 = f y.1 y.2) →
          (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,zj), η y.1 y.2 = h y.1 y.2) →
          (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,z₀), ξ y.1 y.2 = m y.1 y.2) →
          ∃ (B₁ B₂ B₃ : Set P) (G₁ G₂ G₃ : Set F1PhasePt) (Uij Ujl Uil : P → F1ZSym),
            h912GaugedEdgeV1 B₁ X J (N ∩ S₁) G₁ N (Ψ w) (Φ i j) (G wj) (Ψ wj)
              f w.kInv (φ i j) wj.kQ wj.kInv a' Uij ∧
            h912GaugedEdgeV1 B₂ X₂ J₂ (N₂ ∩ S₂) G₂ N₂ (Ψ wj) (Φ j l) (G wl) (Ψ wl)
              h wj.kInv (φ j l) wl.kQ wl.kInv b' Ujl ∧
            h912GaugedEdgeV1 B₃ X₃ J₃ (N₃ ∩ S₃) G₃ N₃ (Ψ w) (Φ i l) (G wl) (Ψ wl)
              m w.kInv (φ i l) wl.kQ wl.kInv g' Uil ∧
            p₀ ∈ B₁ ∧ p₀ ∈ B₂ ∧ p₀ ∈ B₃ ∧ z₀ ∈ G₁ ∧ zj ∈ G₂ ∧ z₀ ∈ G₃ ∧
            B₁ ⊆ Ω ∧ B₂ ⊆ Ω₂ ∧ B₃ ⊆ Ω₃ ∧ G₁ ⊆ Z ∧ G₂ ⊆ Z₂ ∧ G₃ ⊆ Z₃ ∧
            ∀ (B₀ : Set P) (D₀ L₀ : Set F1PhasePt) (Ct : P → F1ZSym),
            IsOpen B₀ → p₀ ∈ B₀ → IsOpen D₀ → f1IsConic D₀ → z₀ ∈ D₀ →
            IsOpen L₀ → f1IsConic L₀ → zl ∈ L₀ →
            (∀ p ∈ B₀, g5IsNormalizedUnitary D₀ (Ct p)) →
            (∀ p ∈ B₀, ∀ V Y, IsOpen V → f1IsConic V → V ⊆ L₀ →
              IsOpen Y → f1IsConic Y → Y ⊆ D₀ → MapsTo (m p) Y V →
              ∀ H, f1ZIsAnalytic 0 V H →
                f1ZEqOn Y (a' p (b' p H)) (g5Ad (Ct p) 0 (g' p H))) →
            ∃ (B : Set P) (D I L Y : Set F1PhasePt),
              IsOpen B ∧ p₀ ∈ B ∧ B ⊆ B₀ ∧ B ⊆ B₁ ∧ B ⊆ B₂ ∧ B ⊆ B₃ ∧
              B ⊆ A₁ ∧ B ⊆ A₂ ∧ B ⊆ A₃ ∧
              IsOpen D ∧ f1IsConic D ∧ z₀ ∈ D ∧ D ⊆ D₀ ∧ D ⊆ G₁ ∧ D ⊆ G₃ ∧ D ⊆ D₁ ∧ D ⊆ D₃ ∧
              IsOpen I ∧ f1IsConic I ∧ zj ∈ I ∧ I ⊆ N ∩ S₁ ∧ I ⊆ G₂ ∧ I ⊆ D₂ ∧
              IsOpen L ∧ f1IsConic L ∧ zl ∈ L ∧ L ⊆ L₀ ∧ L ⊆ T ∧ L ⊆ N₂ ∩ S₂ ∧ L ⊆ N₃ ∩ S₃ ∧
              (∀ p ∈ B, MapsTo (f p) D I ∧ MapsTo (h p) I L ∧ MapsTo (m p) D L ∧
                EqOn (χ p) (f p) D ∧ EqOn (η p) (h p) I ∧ EqOn (ξ p) (m p) D ∧
                ∀ z ∈ D, h p (f p z) = m p z) ∧
              IsOpen Y ∧ f1IsConic Y ∧ x ∈ Y ∧ Y ⊆ M ∧
              (∀ p ∈ B, ∀ z ∈ Y, G w p z ∈ D ∧
                G wj p (Φ i j p z) ∈ I ∧ G wl p (Φ i l p z) ∈ L ∧
                f p (G w p z) = G wj p (Φ i j p z) ∧ m p (G w p z) = G wl p (Φ i l p z) ∧
                Φ j l p (Φ i j p z) = Φ i l p z) ∧
              let R := fun p => f1ZProd 0 0 (Uij p) (a' p (Ujl p))
              let X' := fun p => f1ZProd 0 0 (R p) (Ct p)
              let Y' := fun p => f1ZProd 0 0 (w.kInv p (Cs p)) (Uil p)
              ∀ Δ H, IsOpen Δ → Δ ⊆ B → IsOpen H → f1IsConic H → H ⊆ D →
                (∀ p ∈ Δ, g5IsNormalizedUnitary H (X' p) ∧ g5IsNormalizedUnitary H (Y' p)) ∧
                h912SymbolEquationV1 0 Δ H X' Y' ∧
                h912SymbolEquationV1 0 Δ H (fun p => f1ZAdjoint 0 (X' p)) (fun p => f1ZAdjoint 0 (Y' p)) ∧
                h912SymbolEquationV1 0 Δ H Ct (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (R p)) (Y' p)) ∧
                f4FamilyIsAnalytic 0 Δ H (fun p => f1ZAdjoint 0 (Ct p))) ∧

    -- (6) The actual rho and beta on every compatible window, including inverse data.
    (∀ (s : H1PassivePointV1 k) (Λ : ℂ) (P R' : MPt → MPt),
      L s.1.1 s.1.2 = Λ → P 0 = s.2 → R' s.2 = 0 → AnalyticAt ℂ R' s.2 →
      (∀ᶠ y in 𝓝 s.2, P (R' y) = y) →
      let A := O s.1.1 s.1.2
      let Q := h4ReindexPointV1 A P
      ∀ (old : H4OriginalRootAtEndpointV1 (α := α) A s.2)
        (root : H4OriginalRootAtEndpointV1 (α := α) Q 0)
        (hQ : IsIndependentOperatorObjectV2 Λ Q),
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas s old →
      (∃ o : H4OriginalRootAtEndpointV1 (α := α) A (P 0),
        HEq old o ∧ Thm912ReindexedRootV1 P o root) →
      Thm912PhysicalSkyV1Projective Can β F N W s Λ P R' root hQ →
      let p := thm912PackPointV1 s
      let B := β Λ Q root hQ
      let M := Can Λ B.gE B.hgE
      let d := B.data
      let point := fun (c : α) (q : H3ModQ) (j : Fin (N c)) =>
        let w := W c j
        let y := thm912WindowRayV1 w s q
        let J := fun z => w.S (p,z)
        let τ := fun z => w.T w.patch.1 w.patch.2 w.i ((s.1,(J z).1),(J z).2)
        let v := F.base.localGenerator c s
        let den := opModPrincipal 0 (root.atlas.standard c 0 v) (q 0,q 1) 1
        root.atlas.index c = w.i ∧ 0 ∈ root.atlas.X c ∧ q ∈ root.atlas.V c ∧
        Q.modPatch w.i = w.patch ∧ h912LegCoordV1 Q w.i (q 0,q 1) = y ∧
        den ≠ 0 ∧ (∀ l,
          opModPrincipal 0 (root.atlas.standard c 0 (Q.modAct 0 w.i
            (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z l)) v)) (q 0,q 1) 1 / den = y l) ∧
        Thm912QuantizedAtV1 Can β L O w s q ∧
        Thm912BetaInWindowV1 Can β Λ A P R' root hQ w.patch w.i w.e J
          (w.phi p) (fun z => w.m (p,z)) τ y ∧
        ∀ t : ℂ, t ≠ 0 →
          let x := f1ContactToPhase (h912LegCoordV1 Q w.i (q 0,q 1)) t
          let t' := (w.m (p,y))⁻¹ * t
          let z := f1ContactToPhase (w.phi p y) t'
          t' ≠ 0 ∧ x ∈ w.inv ∧ x ∈ Q.UOp w.i ∧ ((q 0,q 1),t) ∈ Q.modDom 0 w.i ∧
          thm912WindowPhaseV1 w p x = z ∧ z ∈ w.rev ∧ thm912WindowPhaseInvV1 w p z = x
      let reads := fun {κ : Type} {I : IndependentOperatorTuple κ}
          (leg : J6eFixedMarkLegData Λ Q I) =>
        ∃ (h0 : leg.cTo.affHom.base 0 = 0) (g0 : leg.cFrom.affHom.base 0 = 0)
          (n : ℕ) (R₁ R₂ : IndependentOperatorTuple (Fin n))
          (outer : Fin n → Fin leg.m) (mid : Fin n → Fin leg.n)
          (X : Fin leg.m → Set P9Pt) (Z : Fin leg.n → Set P9Pt)
          (U₁ U₂ : Fin leg.m → Fin leg.n → F1ZSym) (UR US : Fin n → Fin n → F1ZSym)
          (TR TS : Fin n → Fin n → Fin n → Fin n → F1ZSym),
          let cR : OpPhysicalComparison (Fin n) (Fin n) :=
            ⟨idCalibratedAffineHom (opToCalibratedAffine R₁), 1,
              fun a b q => leg.cFrom.kOp (mid b) (outer b) (leg.cTo.kOp (outer a) (mid b) q), TR,
              fun a b v => leg.cFrom.FMod (mid b) (outer b) (leg.cTo.FMod (outer a) (mid b) v)⟩
          let cS : OpPhysicalComparison (Fin n) (Fin n) :=
            ⟨idCalibratedAffineHom (opToCalibratedAffine R₂), 1,
              fun a b q => leg.cTo.kOp (outer b) (mid b) (leg.cFrom.kOp (mid a) (outer b) q), TS,
              fun a b v => leg.cTo.FMod (outer b) (mid b) (leg.cFrom.FMod (mid a) (outer b) v)⟩
          IsOpFiniteRefinementV2 leg.srcObj R₁ outer ∧ IsOpFiniteRefinementV2 leg.tgtObj R₂ mid ∧
          OpNormalizedCompIsoV2 R₁ R₁ (h4IdOpComparison R₁ 1) cR UR ∧
          OpNormalizedCompIsoV2 R₂ R₂ (h4IdOpComparison R₂ 1) cS US ∧
          (∀ i j,
            let S := h4RoundtripPhaseSideV1 leg.srcObj leg.tgtObj leg.cTo.affHom leg.cFrom.affHom X i j
            let T := h4RoundtripPhaseSideV1 leg.tgtObj leg.srcObj leg.cFrom.affHom leg.cTo.affHom Z j i
            h4IsRoundtripUnitOnV1 (S ∩ opCompPhaseMap leg.tgtObj leg.cFrom.affHom j i ⁻¹' T)
              (leg.cFrom.kOp j i ∘ leg.cTo.kOp i j) (U₁ i j) ∧
            h4IsRoundtripUnitOnV1 (T ∩ opCompPhaseMap leg.srcObj leg.cTo.affHom i j ⁻¹' S)
              (leg.cTo.kOp i j ∘ leg.cFrom.kOp j i) (U₂ i j)) ∧
          ∀ a b z, ∃ (r t : Fin n) (u v : ℂ × ℂ),
            let i := outer r
            let j := mid t
            P1P1Same a b z (leg.srcObj.modPatch i).1 (leg.srcObj.modPatch i).2 u ∧
            h912ActualLabelV1 leg.srcObj R₁ outer i r u u ∧
            h912ActualLabelV1 leg.tgtObj R₂ mid j t v v ∧
            h912ActualPhasePairV1 leg.srcObj leg.tgtObj leg.cTo leg.cFrom X Z i j u v ∧
            h912ActualModuleArrowV1 leg.srcObj leg.tgtObj leg.cTo leg.N1 (h0.symm ▸ leg.N2) i j u v ∧
            h912ActualModuleArrowV1 leg.tgtObj leg.srcObj leg.cFrom leg.N2 (g0.symm ▸ leg.N1) j i v u ∧
            h912ActualIdentityV1 R₁ cR UR r u ∧ h912ActualIdentityV1 R₂ cS US t v ∧
            ∀ (c : α) (q : H3ModQ) (l : Fin (N c)),
              let w := W c l
              (s,q) ∈ thm912WindowDomainV1 w →
              P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) →
              let read := h912LegReadingV1 Q leg.srcObj leg.tgtObj leg.srcRef leg.cTo leg.cFrom
                leg.N1 (h0.symm ▸ leg.N2) X Z w.i i j (q 0,q 1) u v R₁ R₂ cR cS UR US r t
                (U₁ i j) (U₂ i j)
              point c q l ∧
              h912ActualLabelV1 Q leg.srcObj leg.srcRef w.i i (q 0,q 1) u ∧
              read w.rev w.inv (thm912WindowPhaseV1 w p) (thm912WindowPhaseInvV1 w p)
                (w.kQ p) (w.kInv p) ∧
              ((leg.cTo.kOp i j ∘ Q.phiOp (leg.srcRef i) w.i) ∘ w.kQ p) =
                ((leg.cTo.kOp i j ∘ A.phiOp (leg.srcRef i) w.i) ∘ w.kQ p) ∧
              leg.cTo.FMod i j ∘ Q.tauMod 0 (leg.srcRef i) w.i =
                leg.cTo.FMod i j ∘ A.tauMod s.2 (leg.srcRef i) w.i ∧
              h912RechartActV1 Q 0 w.i (w.kQ p) = h912RechartActV1 A s.2 w.i (w.kQ p)
      (∀ c, root.atlas.index c = F.base.rootAtlas.index c ∧
        (0 ∈ root.atlas.X c ↔ s ∈ F.base.rootAtlas.X c) ∧
        root.atlas.V c = F.base.rootAtlas.V c ∧
        root.atlas.standard c 0 = F.base.rootAtlas.standard c s) ∧
      (∀ a b z, ∃ (i : ι) (c : α) (q : H3ModQ) (j : Fin (N c)),
        let w := W c j
        F.base.rootAtlas.index c = i ∧ (s,q) ∈ F.base.labelledCore i ∧
        (s,q) ∈ F.base.rootCore c ∧ (s,q) ∈ thm912WindowDomainV1 w ∧ w.i = i ∧
        A.modPatch i = w.patch ∧ P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) ∧
        point c q j) ∧
      (∀ c q j, (s,q) ∈ thm912WindowDomainV1 (W c j) → point c q j) ∧
      (∀ {κ δ : Type} [Fintype δ] {I : IndependentOperatorTuple κ}
          {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
          {target : H4OriginalRootAtEndpointV1 (α := δ) I 0}
          (leg : J6eFixedMarkLegData Λ Q I),
        h912DirectedLegAtV1 Λ Q I h g root target leg → reads leg) ∧
      d.h_beta = h4CompAffHom (opToCalibratedAffine d.Q_FO) d.h_FO_to d.h_Qtheta ∧
      Thm912RealizedLegAtV1 Λ Q d.Q_FO d.h_FO_to d.h_FO_from root d.old_FO d.rhoLeg ∧
      reads d.rhoLeg ∧ reads d.betaLeg ∧ (0 : MPt) ∈ M.W_can ∧
      ∀ h0 : (0 : MPt) ∈ M.W_can,
        Thm912RealizedLegAtV1 Λ d.Q_FO M.Q_can d.h_Qtheta d.h_QthetaInv
          d.old_FO (M.oldQ_can 0 h0) d.QthetaLeg ∧
        Thm912RealizedLegAtV1 Λ Q M.Q_can d.h_beta d.h_betaInv
          root (M.oldQ_can 0 h0) d.betaLeg ∧
        J6eFixedMarkLegComp Λ Q d.Q_FO M.Q_can root (M.oldQ_can 0 h0)
          d.rhoLeg d.QthetaLeg d.betaLeg)

end ProjectiveTwistorEinsteinGerms.Cards
end
