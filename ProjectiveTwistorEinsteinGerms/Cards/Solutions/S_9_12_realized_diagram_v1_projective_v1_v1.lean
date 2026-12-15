module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_window_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_parent_physical_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_diagram_sky_refinement_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_realized_path_square_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

set_option maxHeartbeats 2400000 in
/-- H.4 and J.6. Use the same marked objects at every occurrence, with
their retained quantized windows, transported roots and chosen beta.
For any physical prefix fixing the new origin, realize all four arrows
over its full spin. Every lift has a finite marked cover with local
module inverses. On a common refinement of any two mixed lifts the
same normalized unit conjugates symbols and acts on sections of the
same paired cones. The lower route includes the original chart changes.
This assertion concerns the fixed fibres of the moving diagram. -/
private def T_9_12_realized_path_square_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
    ∀ (Λ : ℂ),
    let acts := fun {m n : ℕ} (A : IndependentOperatorTuple (Fin m))
        (B : IndependentOperatorTuple (Fin n)) (c : OpPhysicalComparison (Fin m) (Fin n))
        {α γ : Type} [Fintype α] [Fintype γ]
        {rs : MPt → Fin m → H3ModQ → Prop} {rt : MPt → Fin n → H3ModQ → Prop}
        (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => A) (fun _ => (0 : MPt)) rs)
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => B)
          (fun _ => c.affHom.base 0) rt) =>
      let x := c.affHom.base 0
      (∃ f : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ y in 𝓝 (0 : MPt),
        A.coneFrame y ≠ 0 ∧ B.coneFrame (c.affHom.base y) ≠ 0 ∧
        f1IsConeLocalSystemIso (B.coneLocSys (c.affHom.base y)) (A.coneLocSys y) (f y) ∧
        f y ((false,false),false) f1CalibratedConePt * A.coneFrame y =
          B.coneFrame (c.affHom.base y)) ∧
      (∀ i j,
        f1IsSheafLocalOpMap (A.UOp i) (opCompDtgt A B c.affHom i j)
          (c.kOp i j) (opCompPhaseMap A c.affHom i j) ∧
        ∀ U V X Y, OpCompModPair A B c.affHom i j X Y →
          OpModDomLiftsInto A 0 i U X → OpModDomLiftsInto B x j V Y →
          V ⊆ opCompDtgt A B c.affHom i j → MapsTo (opCompPhaseMap A c.affHom i j) V U →
          ∀ l d P v, f1ZIsAnalytic l U P → opModIsAnalytic d X v →
            f1ZIsAnalytic l V (c.kOp i j P) ∧ opModIsAnalytic d Y (c.FMod i j v) ∧
            opModEqOn Y (c.FMod i j (A.modAct 0 i P v))
              (B.modAct x j (c.kOp i j P) (c.FMod i j v))) ∧
      ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct),
        (∀ a b z, ∃ R ∈ cover, ∃ w : ℂ × ℂ,
          P1P1Same a b z (B.modPatch R.P.j).1 (B.modPatch R.P.j).2 w ∧
          (![w.1,w.2] : H3ModQ) ∈ R.window) ∧
        ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod ∧
          let i := R.P.i
          let j := R.P.j
          ∃ inv : OpModSec → OpModSec,
          ∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (U V : Set F1PhasePt),
            let X := h1SymbolCone Vs
            let Y := h1SymbolCone Vt
            IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
            Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
            MapsTo R.P.angle Vt Vs ∧ MapsTo R.P.angleInv Vs Vt ∧
            OpModDomLiftsInto A 0 i U X ∧ OpModDomLiftsInto B x j V Y ∧
            OpCompModBiPair A B c.affHom i j X Y ∧
            (∀ d v, opModIsAnalytic d X v → opModIsAnalytic d Y (c.FMod i j v) ∧
              opModEqOn X (inv (c.FMod i j v)) v) ∧
            ∀ d w, opModIsAnalytic d Y w → opModIsAnalytic d X (inv w) ∧
              opModEqOn Y (c.FMod i j (inv w)) w
    let lifted := fun {ι κ α γ : Type} [Fintype α] [Fintype γ]
        {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
        {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
        {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
        {W : Set MPt} {old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x}
        (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin)
        (d : J6eRootedOpRef Λ O Q ρ E φ ψ root W old) =>
      let A := d.1.2.2.1
      let B := d.1.2.2.2.1
      let r := d.1.2.2.2.2.1
      let t := d.1.2.2.2.2.2.1
      let c := d.1.2.2.2.2.2.2.2.2
      let x := c.affHom.base 0
      J6ePathLiftOf h s d ∧ c.affHom.base =ᶠ[𝓝 (0 : MPt)] h.base ∧ c.spin = s ∧ x = 0 ∧
      IsOpFiniteRefinementV2 O A r ∧ IsOpFiniteRefinementV2 Q B t ∧
      A.coneFrame = O.coneFrame ∧ B.coneFrame = Q.coneFrame ∧
      (∀ i, A.skyFrame 0 i = O.skyFrame 0 (r i)) ∧
      (∀ j, B.skyFrame x j = Q.skyFrame 0 (t j)) ∧
      ∃ (hx : x ∈ W) (σ τ : Type) (fs : Fintype σ) (ft : Fintype τ),
        letI := fs
        letI := ft
        ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := σ) (fun _ => A) (fun _ => (0 : MPt))
          (fun _ i q => ((q 0,q 1),1) ∈ A.modDom 0 i))
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := τ) (fun _ => B) (fun _ => x)
          (fun _ j q => ((q 0,q 1),1) ∈ B.modDom x j)),
        j6eRefRootSliceAnchoredTo r root Cs ∧ j6eRefRootSliceAnchoredTo t (old x hx) Ct ∧
        IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs Ct ∧ acts A B c Cs Ct
    let compared := fun {ι κ α γ : Type} [Fintype α] [Fintype γ]
        {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
        {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
        {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
        {W : Set MPt} {old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x}
        (d e : J6eRootedOpRef Λ O Q ρ E φ ψ root W old)
        (s : FullSpinGroup.Spin) (hz : (0 : MPt) ∈ W) =>
      let r := d.1.2.2.2.2.1
      let t := d.1.2.2.2.2.2.1
      let r' := e.1.2.2.2.2.1
      let t' := e.1.2.2.2.2.2.1
      let f := d.1.2.2.2.2.2.2.2.2
      let g := e.1.2.2.2.2.2.2.2.2
      J6ePathIso d e s 0 hz ∧
      ∃ (m n : ℕ) (A : IndependentOperatorTuple (Fin m)) (B : IndependentOperatorTuple (Fin n))
        (a : Fin m → Fin d.1.1) (b : Fin n → Fin d.1.2.1)
        (a' : Fin m → Fin e.1.1) (b' : Fin n → Fin e.1.2.1)
        (c l : OpPhysicalComparison (Fin m) (Fin n)) (ks kt : ℕ)
        (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin ks) (fun _ => A) (fun _ => (0 : MPt))
          (fun _ i q => ((q 0,q 1),1) ∈ A.modDom 0 i))
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kt) (fun _ => B) (fun _ => (0 : MPt))
          (fun _ j q => ((q 0,q 1),1) ∈ B.modDom 0 j))
        (hc : c.affHom.base 0 = 0) (hl : l.affHom.base 0 = 0),
        IsOpFiniteRefinementV2 O A (r ∘ a) ∧ IsOpFiniteRefinementV2 Q B (t ∘ b) ∧
        c.spin = s ∧ l.spin = s ∧ c.affHom.base = f.affHom.base ∧ l.affHom.base = g.affHom.base ∧
        (∀ i j, opCompDtgt A B c.affHom i j ⊆
          opCompDtgt d.1.2.2.1 d.1.2.2.2.1 f.affHom (a i) (b j)) ∧
        (∀ i j, c.kOp i j = f.kOp (a i) (b j)) ∧
        (∀ i j, c.FMod i j = f.FMod (a i) (b j)) ∧
        j6eChartChangeDomainGuard O Q e.1.2.2.1 e.1.2.2.2.1 g.affHom A B l.affHom
          (r ∘ a) (r' ∘ a') (t ∘ b) (t' ∘ b') a' b' ∧
        (∀ i j, l.kOp i j =
          Q.phiOp (t (b j)) (t' (b' j)) ∘ g.kOp (a' i) (b' j) ∘ O.phiOp (r' (a' i)) (r (a i))) ∧
        (∀ i j, l.FMod i j =
          Q.tauMod 0 (t (b j)) (t' (b' j)) ∘ g.FMod (a' i) (b' j) ∘ O.tauMod 0 (r' (a' i)) (r (a i))) ∧
        j6eRefRootSliceAnchoredTo (r ∘ a) root Cs ∧
        j6eRefRootSliceAnchoredTo (t ∘ b) (old 0 hz) Ct ∧
        IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs (hc.symm ▸ Ct) ∧
        IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ l Cs (hl.symm ▸ Ct) ∧
        acts A B c Cs (hc.symm ▸ Ct) ∧ acts A B l Cs (hl.symm ▸ Ct) ∧
        j6eUniqueCompIsoWithShadow A B c l ∧
        (∀ z : OpPhysicalComparison (Fin m) (Fin n), z.spin = FullSpinGroup.central * s →
          ¬ OpPhysicalHomEquivV2 A B c z ∧ ¬ OpPhysicalHomEquivV2 A B l z) ∧
        ∃ (P : Fin m → Fin n → F1ZSym) (V : Fin m → Fin n → Set F1PhasePt),
          OpNormalizedCompIsoV2 A B c l P ∧ j6eSkyCoversIso A B c l V ∧
          ∀ i j,
            let D := V i j
            g5IsNormalizedUnitary D (P i j) ∧
            (∀ U T, IsOpen U → f1IsConic U → U ⊆ A.UOp i →
              IsOpen T → f1IsConic T → T ⊆ D → MapsTo (opCompPhaseMap A c.affHom i j) T U →
              ∀ p H, f1ZIsAnalytic p U H → f1ZEqOn T (l.kOp i j H) (g5Ad (P i j) p (c.kOp i j H))) ∧
            ∀ X Y, OpCompModBiPair A B c.affHom i j X Y →
              OpCompModBiPair A B l.affHom i j X Y ∧
              OpModDomLiftsInto B (c.affHom.base 0) j D Y ∧
              (∀ p H, f1ZIsAnalytic p (A.UOp i) H →
                f1ZEqOn D (l.kOp i j H) (g5Ad (P i j) p (c.kOp i j H))) ∧
              ∀ p w, opModIsAnalytic p X w →
                opModEqOn Y (l.FMod i j w) (B.modAct (c.affHom.base 0) j (P i j) (c.FMod i j w))
    ∀ {k : ℕ} {V : Type} {ι α γ V₀ E₀ U₀ C₀ : V → Type}
      [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
      [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E₀ v)] [∀ v, Fintype (U₀ v)] [∀ v, Fintype (C₀ v)]
      {a : GenerationInput k} {Tin R : ℝ}
      {D₀ : ∀ v, ConditionedDiagramData k (V₀ v) (E₀ v) (U₀ v) (C₀ v)}
      {L : ∀ _ : V, GenerationParam k → ℂ → ℂ}
      {G : ∀ v, GenerationParam k → ℂ → IndependentOperatorTuple (ι v)}
      {sites : V → Set (H1PassivePointV1 k)}
      (F₀ : ∀ v, H1BoundedIndependentFamilyRelativeV2 (α := α v) (β := γ v)
        a Tin R (D₀ v) (L v) (G v) (sites v))
      (N₀ : ∀ v, α v → ℕ) (W₀ : ∀ v c, Fin (N₀ v c) → Thm912QuantizedWindowV1 k (ι v)),
    (∀ v, Thm912QuantizedBetaCoverV1Projective Can β (F₀ v) (N₀ v) (W₀ v)) →
    ∀ (σ : V → H1PassivePointV1 k) (Pin Pout : V → MPt → MPt),
    (∀ v, L v (σ v).1.1 (σ v).1.2 = Λ) →
    (∀ v, Pin v 0 = (σ v).2 ∧ Pout v (σ v).2 = 0 ∧ AnalyticAt ℂ (Pout v) (σ v).2 ∧
      ∀ᶠ y in 𝓝 (σ v).2, Pin v (Pout v y) = y) →
    let Orig := fun v => G v (σ v).1.1 (σ v).1.2
    let Obj := fun v => h4ReindexPointV1 (Orig v) (Pin v)
    ∀ (old : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (Orig v) (σ v).2)
      (roots : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (Obj v) 0)
      (ind : ∀ v, IsIndependentOperatorObjectV2 Λ (Obj v)),
    (∀ v, h4EndpointKeepsRootAtlasV1 (F₀ v).base.rootAtlas (σ v) (old v)) →
    (∀ v, ∃ o : H4OriginalRootAtEndpointV1 (α := α v) (Orig v) (Pin v 0),
      HEq (old v) o ∧ Thm912ReindexedRootV1 (Pin v) o (roots v)) →
    (∀ v, Thm912PhysicalSkyV1Projective Can β (F₀ v) (N₀ v) (W₀ v) (σ v) Λ (Pin v) (Pout v) (roots v) (ind v)) →
    let entries := fun v => β Λ (Obj v) (roots v) (ind v)
    (∀ v₀,
      let s := σ v₀
      let A := Orig v₀
      let Q := Obj v₀
      let P := Pin v₀
      let R' := Pout v₀
      let F := F₀ v₀
      let N := N₀ v₀
      let W := W₀ v₀
      let root := roots v₀
      let hQ := ind v₀
      Q.modAct 0 = A.modAct s.2 ∧ Q.tauMod 0 = A.tauMod s.2 ∧
      Q.coneFrame 0 = A.coneFrame s.2 ∧ Q.skyFrame 0 = A.skyFrame s.2 ∧
      Q.coneLocSys 0 = A.coneLocSys s.2 ∧
      -- The window conclusion is that of the one-vertex realization, with these data.
      let p := thm912PackPointV1 s
      let B := β Λ Q root hQ
      let M := Can Λ B.gE B.hgE
      let d := B.data
      let point := fun (c : α v₀) (q : H3ModQ) (j : Fin (N c)) =>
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
        Thm912QuantizedAtV1 Can β (L v₀) (G v₀) w s q ∧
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
            ∀ (c : α v₀) (q : H3ModQ) (l : Fin (N c)),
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
      (∀ a b z, ∃ (i : ι v₀) (c : α v₀) (q : H3ModQ) (j : Fin (N c)),
        let w := W c j
        F.base.rootAtlas.index c = i ∧ (s,q) ∈ F.base.labelledCore i ∧
        (s,q) ∈ F.base.rootCore c ∧ (s,q) ∈ thm912WindowDomainV1 w ∧ w.i = i ∧
        A.modPatch i = w.patch ∧ P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) ∧
        point c q j) ∧
      (∀ c q j, (s,q) ∈ thm912WindowDomainV1 (W c j) → point c q j) ∧
      (∀ {κ δ : Type} [Fintype δ] {I : IndependentOperatorTuple κ}
          {h : CalibratedAffineHom (ι v₀) κ} {g : CalibratedAffineHom κ (ι v₀)}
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
          d.rhoLeg d.QthetaLeg d.betaLeg) ∧
    ∀ (u v : V) (h : CalibratedAffineHom (ι u) (ι v)) (s : FullSpinGroup.Spin),
      h.base 0 = 0 → J6ePathSquare (entries u) (entries v) h s →
      let O := Obj u
      let I := Obj v
      let B := entries u
      let D := entries v
      let M := Can Λ B.gE B.hgE
      let N := Can Λ D.gE D.hgE
      let r := D.data.ρ_O
      let t := h4CompAffHom (opToCalibratedAffine I) h D.data.h_beta
      let q := h4CompAffHom (opToCalibratedAffine O) B.data.h_betaInv t
      let b := h4CompAffHom (opToCalibratedAffine M.Q_can) B.data.h_beta q
      let tgt : ∀ x, x ∈ ({0} : Set MPt) → H4OriginalRootAtEndpointV1 (α := α v) I x :=
        fun x hx => (show 0 = x from (mem_singleton_iff.mp hx).symm) ▸ roots v
      let R := J6eRootedOpRef Λ O N.Q_can r N.E_can N.φ_can N.ψ_can (roots u) N.W_can N.oldQ_can
      q.base = h.base ∧ t.base = h.base ∧ b.base = h.base ∧
      IsGeneralPhysicalSpinIsometry B.gE D.gE r N.E_can N.φ_can N.ψ_can h.base s ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O)
        (opToCalibratedAffine N.Q_can) (t,s) (b,s) ∧
      tgt 0 (mem_singleton _) = roots v ∧
      ∃ (hM : (0 : MPt) ∈ M.W_can) (hN : (0 : MPt) ∈ N.W_can),
        let H := J6eRootedOpRef Λ O I r N.E_can N.φ_can N.ψ_can (roots u) {0} tgt
        let C := J6eRootedOpRef Λ M.Q_can N.Q_can r N.E_can N.φ_can N.ψ_can
          (M.oldQ_can 0 hM) N.W_can N.oldQ_can
        (∃ (f : H) (g : C) (d e : R),
          lifted h s f ∧ lifted q s g ∧ lifted t s d ∧ lifted b s e ∧ compared d e s hN) ∧
        (∀ f : H, J6ePathLiftOf h s f → lifted h s f) ∧
        (∀ g : C, J6ePathLiftOf q s g → lifted q s g) ∧
        ∀ d e : R, J6ePathLiftOf t s d → J6ePathLiftOf b s e →
          lifted t s d ∧ lifted b s e ∧ compared d e s hN
end

-- Proof adapted from S_9_12_realized_path_square_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Atlas coordinate lemmas from the actual comparison pair proof. Only
-- the graph on the marked sky will be transferred between the two arrows.

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    ar_atlasSame_trans hAt1 (ar_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    ar_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (ar_atlasSame_symm hAt2 hsame2) hj

set_option maxHeartbeats 1600000 in
-- On the entire paired module cones of the top route, both charts are
-- still active for the lower route. At the source use the actual scaled
-- height of the lower comparison. The cover works at all nonzero heights.
private theorem transferPairedCones {ι κ α γ δ : Type}
    [Fintype α] [Fintype γ] [Fintype δ] {Λ : ℂ}
    {A : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c l : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt rv : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => A) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => B) (fun _ => c.affHom.base 0) rt}
    {Cv : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => B) (fun _ => l.affHom.base 0) rv}
    (ha : IsIndependentOperatorObjectV2 Λ A) (hb : IsIndependentOperatorObjectV2 Λ B)
    (ct : IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs Ct)
    (lt : IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ l Cs Cv)
    (germ : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine A)
      (opToCalibratedAffine B) (c.affHom,c.spin) (l.affHom,l.spin))
    {V : ι → κ → Set F1PhasePt} (cover : j6eSkyCoversIso A B c l V)
    (i : ι) (j : κ) (X Y : Set ((ℂ × ℂ) × ℂ))
    (pair : OpCompModBiPair A B c.affHom i j X Y) :
    OpCompModBiPair A B l.affHom i j X Y ∧
    OpModDomLiftsInto B (c.affHom.base 0) j (V i j) Y := by
  have hA : IsHoloAtlas 5 A.UY A.OY A.phiY := ha.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hB : IsHoloAtlas 5 B.UY B.OY B.phiY := hb.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨hbase,Z,hZ,_,graphs,_⟩ := germ.1
  have e : c.affHom.base 0 = l.affHom.base 0 := hbase.self_of_nhds
  obtain ⟨⟨oX,sX,mX,oY,sY,mY,back⟩,forth⟩ := pair
  let p := fun u => A.Q 0 (A.modPatch i).1 (A.modPatch i).2 u
  let q := fun v => B.Q (c.affHom.base 0) (B.modPatch j).1 (B.modPatch j).2 v
  let q' := fun v => B.Q (l.affHom.base 0) (B.modPatch j).1 (B.modPatch j).2 v
  have eq : q = q' := by unfold q q'; rw [e]
  have active (u v : ℂ × ℂ) (t : ℂ) (hu : (u,t) ∈ X) (hv : (v,t) ∈ Y)
      (h : AtlasMapsTo A.OY A.phiY B.OY B.phiY c.affHom.Vsrc c.affHom.f (p u) (q v)) :
      AtlasMapsTo A.OY A.phiY B.OY B.phiY l.affHom.Vsrc l.affHom.f (p u) (q' v) ∧
      (u,t) ∈ opCompModDsrc A B l.affHom i j ∧
      (v,t) ∈ opCompModDtgt A B l.affHom i j ∧
      h1SymbolSkyLift B (c.affHom.base 0) j (v,t) ∈ V i j := by
    have hi : AtlasInChart A.OY (p u) i := (mX hu).1.2.1
    have hj : AtlasInChart B.OY (q v) j := (mY hv).1.2.1
    have hs : atlasCoord A.phiY (p u) i ∈ l.affHom.Vsrc i := lt.2.2.1 _ _ _ i hi
    have ht : atlasCoord B.phiY (q v) j ∈ l.affHom.Vtgt j := by
      rw [eq] at hj ⊢
      exact (lt.2.2.2.1 _ _ _ j hj).1
    have hh : AtlasMapsTo A.OY A.phiY B.OY B.phiY l.affHom.Vsrc l.affHom.f (p u) (q v) :=
      (graphs (p u) (q v) (hZ.2 _ ⟨(A.modPatch i).1,(A.modPatch i).2,u,rfl⟩)).mp h
    have all (y : ℂ) (hy : y ≠ 0) :
        f1ContactToPhase (atlasCoord B.phiY (q v) j) y ∈ V i j :=
      cover.2 i j (A.modPatch i).1 (A.modPatch i).2 u (B.modPatch j).1 (B.modPatch j).2 v y hy hi hj (ct.2.2.1 _ _ _ i hi) hs
        (ct.2.2.2.1 _ _ _ j hj).1 ht h hh
    have sky := all t (sY _ hv).1
    refine ⟨eq ▸ hh, ?_, ?_, sky⟩
    · obtain ⟨hq,hcoord⟩ := h4c2_atlasMapsTo_coord hA hB lt.1.2.2.2.2.2.2.1 hi hs hj hh
      have nonzero := (lt.1.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hs hq).1
      refine ⟨(mX hu).1.1,hi,hs,hq,?_⟩
      change f1ContactToPhase (atlasCoord B.phiY (l.affHom.f (i,atlasCoord A.phiY (p u) i)) j)
        ((l.affHom.unit i j (atlasCoord A.phiY (p u) i))⁻¹ * t) ∈ _
      rw [hcoord]
      exact ((cover.1 i j).2.2 (all _ (mul_ne_zero (inv_ne_zero nonzero) (sX _ hu).1))).2
    · unfold opCompModDtgt
      rw [← e]
      exact ⟨(mY hv).1.1,hj,((cover.1 i j).2.2 sky).2⟩
  have src (p₀) (hp : p₀ ∈ X) :
      p₀ ∈ opCompModDsrcV2 A B l.affHom i j ∧
      ∃ v, (v,p₀.2) ∈ Y ∧
        AtlasMapsTo A.OY A.phiY B.OY B.phiY l.affHom.Vsrc l.affHom.f (p p₀.1) (q' v) := by
    obtain ⟨v,hv,h⟩ := forth p₀ hp
    obtain ⟨hl,hU,hV,_⟩ := active p₀.1 v p₀.2 hp hv h
    exact ⟨⟨hU,v,hV,hl⟩,v,hv,hl⟩
  have tgt (p₀) (hp : p₀ ∈ Y) :
      p₀ ∈ opCompModDtgtV2 A B l.affHom i j ∧
      h1SymbolSkyLift B (c.affHom.base 0) j p₀ ∈ V i j ∧
      ∃ u, (u,p₀.2) ∈ X ∧
        AtlasMapsTo A.OY A.phiY B.OY B.phiY l.affHom.Vsrc l.affHom.f (p u) (q' p₀.1) := by
    obtain ⟨u,hu,h⟩ := back p₀ hp
    obtain ⟨hl,hU,hV,hW⟩ := active u p₀.1 p₀.2 hu hp h
    exact ⟨⟨hV,u,hU,hl⟩,hW,u,hu,hl⟩
  exact ⟨⟨⟨oX,sX,fun _ hp => (src _ hp).1,oY,sY,fun _ hp => (tgt _ hp).1,
    fun _ hp => (tgt _ hp).2.2⟩,fun _ hp => (src _ hp).2⟩,
    (cover.1 i j).1,(cover.1 i j).2.1,fun _ h => ((cover.1 i j).2.2 h).1.1,
    oY,sY,fun _ hp => (mY hp).1.1,fun _ hp => ⟨(mY hp).1.2.1,(tgt _ hp).2.1⟩⟩
set_option maxHeartbeats 3600000 in
/-- Read the given endpoint data before taking any arrow. Transfer the
anchored comparisons to their actual finite covers and use uniqueness
for the top lift against an independently chosen bottom lift. -/
private theorem S_9_12_realized_path_square_v1_projective_v1_v1
    (windows : T_9_12_realized_window_v1_projective_v1)
    (physical : T_h_4c2c_rooted_parent_physical_windows_v1) :
    T_9_12_realized_path_square_v1_projective_v1 := by
  intro Can β shared Λ acts lifted compared
  have exposed {m n : ℕ} {A : IndependentOperatorTuple (Fin m)}
      {B : IndependentOperatorTuple (Fin n)} {c : OpPhysicalComparison (Fin m) (Fin n)}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {α γ : Type} [Fintype α] [Fintype γ]
      {rs : MPt → Fin m → H3ModQ → Prop} {rt : MPt → Fin n → H3ModQ → Prop}
      {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => A) (fun _ => (0 : MPt)) rs}
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => B)
        (fun _ => c.affHom.base 0) rt}
      (h : IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs Ct) : acts A B c Cs Ct := by
    obtain ⟨_,_,_,_,k,_,_,F,_,frame,Z,whole,marks⟩ := h
    refine ⟨frame,?_,Z,whole,?_⟩
    · intro i j
      refine ⟨k i j,?_⟩
      intro U V X Y pair hs ht sub hmap l d P v hP hv
      have op := k i j U V hs.1 hs.2.1 hs.2.2.1 ht.1 ht.2.1 sub hmap
      exact ⟨(op.2.2.2.2.1 l P hP).1, ((F i j).1 X Y pair).2.2.2 d v hv,
        (F i j).2.2 U V X Y pair hs ht sub hmap l d P v hP hv⟩
    · intro R hR
      have mark := marks R hR
      obtain ⟨inv,hInv⟩ := (F R.P.i R.P.j).2.1
      refine ⟨mark,inv,?_⟩
      intro q hq
      obtain ⟨Vs,Vt,U,V,os,ot,qs,qt,ss,st,f,g,hs,ht⟩ := mark.1 q hq
      have bi := (physical R Vs Vt U V ss st f g hs ht).1
      obtain ⟨_,_,_,rev,left,right⟩ := hInv _ _ bi
      have fwd := ((F R.P.i R.P.j).1 _ _ bi.1).2.2.2
      exact ⟨Vs,Vt,U,V,os,ot,qs,qt,ss,st,f,g,hs,ht,bi,
        fun d v hv => ⟨fwd d v hv,left d v hv⟩,fun d w hw => ⟨rev d w hw,right d w hw⟩⟩
  have readLift {ι κ α γ : Type} [Fintype α] [Fintype γ]
      {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
      {W : Set MPt} {old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x}
      {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
      (d : J6eRootedOpRef Λ O Q ρ E φ ψ root W old) (hz : h.base 0 = 0)
      (hd : J6ePathLiftOf h s d) : lifted h s d := by
    have eq := hd.1.self_of_nhds.trans hz
    obtain ⟨_,_,r,t,_,_,_,_,_,_,_,_,_,_,_,_,hx,σ,τ,fs,ft,As,At,Cs,Ct,os,ot,
      anchorS,anchorT,is,it,fls,flt,slst,sltt,ht⟩ := d.2
    have frameS := r.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2
    have frameT := t.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,coneS⟩ := r
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,coneT⟩ := t
    refine ⟨hd,hd.1,hd.2.1,eq,d.2.2.2.1,d.2.2.2.2.1,coneS,coneT,
      fun i => funext (frameS i),?_,hx,σ,τ,fs,ft,Cs,Ct,
      ⟨fun _ _ m => m,As,os,anchorS,is,fls,slst⟩,
      ⟨fun _ _ m => m,At,ot,anchorT,it,flt,sltt⟩,ht,exposed ht⟩
    intro j
    rw [eq]
    exact funext (frameT j)
  have compareLift {ι κ α γ : Type} [Fintype α] [Fintype γ]
      {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
      {W : Set MPt} {old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x}
      {d e : J6eRootedOpRef Λ O Q ρ E φ ψ root W old}
      {s : FullSpinGroup.Spin} {hz : (0 : MPt) ∈ W}
      (iso : J6ePathIso d e s 0 hz) : compared d e s hz := by
    refine ⟨iso,?_⟩
    obtain ⟨m,n,A,B,a,b,a',b',c,l,ks,kt,Cs,Ct,hc,hl,ha,hb,_,_,refA,refB,_,_,
      sc,sl,bc,bl,sub,kc,_,fc,guardK,kl,_,fl,anS,anT,ct,lt,shadow,central⟩ := iso
    refine ⟨m,n,A,B,a,b,a',b',c,l,ks,kt,Cs,Ct,hc,hl,refA,refB,sc,sl,bc,bl,sub,kc,fc,
      guardK,kl,fl,anS,anT,ct,lt,exposed ct,exposed lt,shadow,central,?_⟩
    obtain ⟨P,norm,_⟩ := shadow
    obtain ⟨V,ov,sky,action,_⟩ := norm.2
    have cover : j6eSkyCoversIso A B c l V :=
      ⟨fun i j => ⟨(ov i j).1,(ov i j).2.1,(ov i j).2.2.1⟩,sky⟩
    refine ⟨P,V,norm,cover,?_⟩
    intro i j
    obtain ⟨hp,hu,h1,h2,ops,mods⟩ := action i j
    refine ⟨⟨hp,hu,h1,h2⟩,?_,?_⟩
    · intro U T uo uc us to' tc ts maps
      apply ops U T uo uc us to' tc ts maps
      intro q hq
      rw [← (ov i j).2.2.2 q (ts hq)]
      exact maps hq
    · intro X Y pair
      obtain ⟨other,domain⟩ := transferPairedCones ha hb ct lt norm.1 cover i j X Y pair
      refine ⟨other,domain,?_,?_⟩
      · exact ops _ _ (ha.1.1 i).1 (ha.1.1 i).2 Subset.rfl
          (ov i j).1 (ov i j).2.1 Subset.rfl
          (fun _ h => ((ov i j).2.2.1 h).1.2.2.2)
          (fun _ h => ((ov i j).2.2.1 h).2.2.2.2)
      · exact mods X Y pair.1 other.1 (fun q hq =>
          ⟨⟨pair.1.2.2.2.2.2.1 hq,other.1.2.2.2.2.2.1 hq⟩, (domain.2.2.2.2.2.2 q hq).2⟩)
  intro k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G sites F₀ N₀ W₀ cover
    σ Pin Pout hL charts Orig Obj old roots ind keep reindex sky entries
  constructor
  · intro v s A Q P R' F N W root hQ
    obtain ⟨hp,hr,ha,right⟩ := charts v
    exact ⟨congrArg A.modAct hp,congrArg A.tauMod hp,congrArg A.coneFrame hp,
      congrArg A.skyFrame hp,congrArg A.coneLocSys hp,
      windows Can β shared (cover v) s Λ P R' (hL v) hp hr ha right
        (old v) root hQ (keep v) (reindex v) (sky v)⟩
  · intro u v h s h0 square O I B D M N r t q b tgt RM
    obtain ⟨eqQ,eqT,eqB,spin,germ,source,⟨hM,canon⟩,upper,lower⟩ := square
    have qt : q.base 0 = 0 := (congrFun eqQ 0).trans h0
    have tt : t.base 0 = 0 := (congrFun eqT 0).trans h0
    have bt : b.base 0 = 0 := (congrFun eqB 0).trans h0
    obtain ⟨_,_,⟨f,hf⟩,_⟩ := source {0} tgt (mem_singleton_iff.mpr h0)
    obtain ⟨_,_,⟨g,hg⟩,_⟩ := canon
    obtain ⟨_,ht,⟨d,hd⟩,unique⟩ := upper
    obtain ⟨aff,_,⟨e,he⟩,_⟩ := lower
    have hN : (0 : MPt) ∈ N.W_can := tt ▸ ht
    have both (d e : RM) (hd : J6ePathLiftOf t s d) (he : J6ePathLiftOf b s e) :
        lifted t s d ∧ lifted b s e ∧ compared d e s hN := by
      have same : t.base =ᶠ[𝓝 (0 : MPt)] b.base :=
        Filter.EventuallyEq.of_eq (eqT.trans eqB.symm)
      have iso := unique b d e aff same hd he
      have move (x : MPt) (hx : x ∈ N.W_can) (ex : x = 0)
          (z : J6ePathIso d e s x hx) : J6ePathIso d e s 0 hN := by
        subst x
        exact z
      exact ⟨readLift d tt hd,readLift e bt he,compareLift (move _ ht tt iso)⟩
    exact ⟨eqQ,eqT,eqB,spin,germ,rfl,hM,hN,
      ⟨f,g,d,e,readLift f h0 hf,readLift g qt hg,both d e hd he⟩,
      fun a => readLift a h0,fun a => readLift a qt,both⟩


end ProjectiveStep0
end

-- Proof adapted from S_9_12_realized_diagram_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

set_option maxHeartbeats 2400000 in
/-- Retain the cover before fixing the parameter. Pull it back to the
subtype of reached vertex-point pairs, so that coincident prefixes use
one transported root. Apply the comparison to the very map and spin
produced by the prefix construction, retaining the angular refinement. -/
private theorem S_9_12_realized_diagram_v1_projective_v1_v1
    (sky : T_9_12_diagram_sky_refinement_v1_projective_v1)
    (realize : T_9_12_realized_path_square_v1_projective_v1) : T_9_12_realized_diagram_v1_projective_v1 := by
  intro Can β shared k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G
    Z E U J I _ _ _ _ _ D hD ha Ω n v t K h A hK hadm hread X Y sites
  have diagram := sky Can β shared (V := V) (ι := ι) (α := α) (γ := γ)
    (V₀ := V₀) (E₀ := E₀) (U₀ := U₀) (C₀ := C₀) (R := R) (D₀ := D₀)
    (L := L) (G := G) D hD ha n v t K h A hK hadm hread
  refine ⟨diagram.1, ?_⟩
  intro F hsep
  obtain ⟨Nwin, W, covered⟩ := diagram.2 F hsep
  obtain ⟨b, common⟩ := covered.2.2.2
  refine ⟨Nwin, W, covered.1, covered.2.1, covered.2.2.1, b, common.1, common.2.1, ?_⟩
  intro op
  have joint := common.2.2 op
  refine ⟨?_, joint.2⟩
  intro p Λ Occ x O occ hL
  obtain ⟨g, original⟩ := joint.1 p Λ hL
  refine ⟨g, original.1, ?_⟩
  intro Z₀ e parent steps
  have opened := original.2 Z₀ e parent steps
  refine ⟨opened.1, ?_⟩
  intro P R' Q
  have readAt := opened.2.1
  obtain ⟨hQ, atRoot⟩ := opened.2.2
  refine ⟨readAt, hQ, ?_⟩
  intro old
  obtain ⟨root, marked⟩ := atRoot old
  refine ⟨root, marked.1, ?_⟩
  intro B N r C kept acts lifted compared vertex mixed
  have actual := marked.2
  -- The inverse and the root are those of the original reading.
  have charts : ∀ w : Occ, P w 0 = x w ∧ R' w (x w) = 0 ∧ AnalyticAt ℂ (R' w) (x w) ∧
      ∀ᶠ y in 𝓝 (x w), P w (R' w y) = y := by
    intro w
    have rd := (readAt w).2
    exact ⟨rd.1, rd.2.1, (rd.2.2.2.2.1 (x w)).2, Eventually.of_forall rd.2.2.2.1⟩
  have onOcc := fun (keep : kept) => realize Can β shared Λ
    (V := Occ) (ι := fun w => ι w.val.1) (α := fun w => α w.val.1)
    (γ := fun w => γ w.val.1) (V₀ := fun w => V₀ w.val.1) (E₀ := fun w => E₀ w.val.1)
    (U₀ := fun w => U₀ w.val.1) (C₀ := fun w => C₀ w.val.1)
    (D₀ := fun w => D₀ w.val.1) (L := fun w => L w.val.1) (G := fun w => G w.val.1)
    (sites := fun w => sites w.val.1)
    (fun w => F w.val.1) (fun w => Nwin w.val.1) (fun w => W w.val.1)
    (fun w => covered.1 w.val.1) (fun w => (p,x w)) P R' hL charts old root hQ
    keep (fun w => (marked.1 w).2) actual.2.1
  refine ⟨actual.1, actual.2.1, fun keep => (onOcc keep).1, ?_⟩
  intro j z hz u l T
  obtain ⟨H, S, path⟩ := actual.2.2 j z hz
  have tail := path.2.2.2.2
  refine ⟨H, S, path.1, path.2.1, path.2.2.1, path.2.2.2.1, tail.1, ?_, tail.2⟩
  intro keep i
  have edge := tail.1 i
  exact (onOcc keep).2 (u 0) (u i) (H i) (S i) edge.1 edge.2.2.2.2


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_realized_diagram_v1_projective_v1_v1
    (arg0 : T_9_12_realized_window_v1_projective_v1)
    (arg1 : T_h_4c2c_rooted_parent_physical_windows_v1)
    (arg2 : T_9_12_diagram_sky_refinement_v1_projective_v1) :
    T_9_12_realized_diagram_v1_projective_v1 := by
  have aux0 : T_9_12_realized_path_square_v1_projective_v1 := @ProjectiveStep0.S_9_12_realized_path_square_v1_projective_v1_v1 (@arg0) (@arg1)
  exact @ProjectiveStep1.S_9_12_realized_diagram_v1_projective_v1_v1 (@arg2) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
