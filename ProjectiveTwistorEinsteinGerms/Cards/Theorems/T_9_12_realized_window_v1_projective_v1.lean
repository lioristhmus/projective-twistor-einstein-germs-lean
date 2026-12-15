module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

set_option maxHeartbeats 1200000 in
/-- H.4 and J.6. At a reached point retain the chosen marking, the
transported endpoint root and the given finite family of quantizers.
Every direction has a retained window. All windows through the incidence,
even beyond the labelled core, read the same rooted coordinate ratios,
classical comparisons and the actual forward legs of rho and beta. The
refinements and units of each leg precede the direction and the window.
The assignment of legs itself is only evaluated fibrewise. -/
def T_9_12_realized_window_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
    ∀ {k : ℕ} {ι V E U C α γ : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
      {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ (s : H1PassivePointV1 k) (Λ : ℂ) (P R' : MPt → MPt),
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
        d.rhoLeg d.QthetaLeg d.betaLeg

end ProjectiveTwistorEinsteinGerms.Cards
end
