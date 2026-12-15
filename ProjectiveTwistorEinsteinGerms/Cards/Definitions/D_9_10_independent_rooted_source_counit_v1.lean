module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open ActualNonlinearMetricPullback (pullback)
open scoped BigOperators Matrix Topology

/-- Actual local straightening of every chosen old root chart meeting the mark. -/
def SameSourceOldStraightening {ι α : Type} {Q : IndependentOperatorTuple ι} {x : MPt → MPt}
    (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x) : Prop :=
  ∀ c, 0 ∈ R_old.X c →
    ∃ (q₀ : ℂ × ℂ) (V : Set H3ModQ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
      (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
      R_old.V c ⊆ V ∧
      H1ChosenStraighteningV1 Q 0 (R_old.index c) q₀ V rZ rTheta phase straight
        (R_old.standard c 0) inv

/-- The chosen old root charts cover the whole marked angular sky. -/
def SameSourceOldAngularCover {ι α : Type} {Q : IndependentOperatorTuple ι} {x : MPt → MPt}
    (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x) : Prop :=
  ∀ a b (q : ℂ × ℂ), ∃ c, 0 ∈ R_old.X c ∧
    let τ := Q.modPatch (R_old.index c)
    (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
    let w := p1p1Coord (a,b) τ q
    (![w.1,w.2] : H3ModQ) ∈ R_old.V c

/-- A single original input is an admissible zero-parameter generation family. -/
theorem sameRootedSingleInput (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a) :
    IsGenerationInput (singleGenerationInput Λ a) :=
  ⟨isOpen_univ, isCompact_singleton, singleton_nonempty 0, subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

/-- Decode an independent operator at its original marked root, then regenerate
using the specified choice. The unit is applied to that very decoded input. -/
def HasSameRootedIndependentCounitAt (P : GenerationPresentation)
    (pick : SameRootedSourceSelection P) (Λ : ℂ) {ι α : Type}
    (Q : IndependentOperatorTuple ι) (x : MPt → MPt)
    (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x) : Prop :=
  ∃ Froot : Finset α,
  let A_old := h1LocalSlitFiniteRestrictionV1 R_old Froot
  let C_old := opToCalibratedAffine Q
  (∀ l m (q : ℂ × ℂ), ∃ c, 0 ∈ A_old.X c ∧
    let τ := Q.modPatch (A_old.index c)
    (l ≠ τ.1 → q.1 ≠ 0) ∧ (m ≠ τ.2 → q.2 ≠ 0) ∧
    let w := p1p1Coord (l,m) τ q
    (![w.1,w.2] : H3ModQ) ∈ A_old.V c) ∧
  ∃ (g : MetricField) (δ ρ : ℝ),
    CalibratedAffineRecovers C_old g ∧ IsMarkedEinsteinGerm Λ g ∧
    normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
    let a_g := germInput Λ g δ ρ
    let a₀ := singleGenerationInput Λ a_g
    ∃ ha : IsOriginalInput a_g,
    let hInput := sameRootedSingleInput Λ a_g ha
    generationPlus a_g = germPlusRecord Λ g ∧ generationMinus a_g = germMinusRecord Λ g ∧
    HasSameRootedOriginalUnit P pick a₀ hInput ∧
    let E := (pick.finite a₀ hInput).1
    let F := (pick.finite a₀ hInput).2
    HasFixedRuleSec5Transcript P a₀ E ∧
    HasNonCircularSec5TrialStages P a₀ E ∧
    IsFullFiniteSourceNormalizationV2 P a₀ E F ∧
    HasFiniteSixComponentSectionProlongation P a₀ E F ∧
    (∀ N, HasH5ExecutedClockPreservationAt P a₀ E N 0 ∧ HasH5ActualOneWeightResponseAt P E N 0) ∧
    ∀ (Tc Tb Tin' : ℝ) (hTc : 1 < Tc) (hTb : Tc < Tb) (hTin : Tb < Tin'),
      let Analytic := fun (u : SameSourceAnalyticRequest P a₀) =>
        let W := u.W
        let B := pick.analytic a₀ hInput u
        ∃ (ℓ ℓMax K Cc : ℝ),
          B.Tc = u.Tc ∧ IsUniformAnalyticNormalization P a₀ W B ℓ ℓMax K Cc ∧
          FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧ StoredTupleAgreementStrictV2 a₀ F B ∧
          IsGeneratedRayAtOne a₀ W B 0 ∧
          (∀ N : ℕ,
            let M := N + 1
            let σB := fun ε => B.Y 0 ε (.density false)
            let χB := fun ε => storedEval (B.Y 0 ε) true
            let gB := fun ε => generationAuxMetric (B.Y 0 ε) (W.metric 0 ε)
            HasH5ExecutedClockPreservationAt P a₀ E N 0 ∧
            ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
              (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
              IsFiniteSixComponentProlongationWitness P a₀ E F M 0 L A S Y ∧
              IsFiniteRehitCauchyPushforward (E.stage M 0) L Y S ∧
              (∀ s x, x ∈ StoredSkyCore s →
                F.X M 0 s x = jetTrunc M (fun ε => Y ε s x) ∧
                F.X M 0 s x = jetTrunc M (fun ε => B.Y 0 ε s x)) ∧
              ∃ r : ℝ, 0 < r ∧ r ≤ (F.domain M 0).pointRadius ∧ r ≤ B.D.pointRadius ∧
                (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, σB ε 0 = 1) ∧
                ∀ x ∈ Metric.ball (0 : MPt) r,
                  let σF := fun ε => Y ε (.density false)
                  let gF := fun ε => generationAuxMetric (Y ε) (L.metric ε)
                  F.X M 0 (.density false) x = jetTrunc M (fun ε => σB ε x) ∧
                  jetTrunc M (fun ε => σF ε x) = jetTrunc M (fun ε => σB ε x) ∧
                  (∀ q : Fin 6,
                    jetTrunc M (fun ε => normalProlongationI (gF ε) (σF ε) x q) =
                      jetTrunc M (fun ε => normalProlongationI (gB ε) (σB ε) x q)) ∧
                  (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                    HasSameAuxiliaryWholeSectionAt (χB ε) (W.metric 0 ε) (σB ε) (ε * a₀.label 0) x ∧
                    normalProlongationLambda (gB ε) (σB ε) x = ε * a₀.label 0) ∧
                  ∀ q : Fin 6,
                    HasSum (ampTaylorCoeff (fun ε => normalProlongationI (gB ε) (σB ε) x q))
                      (normalProlongationI (gB 1) (σB 1) x q) ) ∧
          let Comparison := fun (v : SameSourceOverlapRequest u.Tc) =>
            let isFwd := v.isFwd
            let Eμ := ℂ × GenerationParam 0
            let A := fun i j (p : GenerationParam 0) (t : ℂ) =>
              f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
            let Φ := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
            let Ψ := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
            let H := fun i j (s : ℂ) (μ : Eμ) (q : F1PhasePt) => ∑ r : Fin 3,
              (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × Eμ × F1PhasePt =>
                Φ i j x.1 x.2.1 x.2.2) (s, μ, q) (1,0,0)).1 r
            let b := fun i j s μ => f1OfDrop 1 (f1SkewLift (H i j s μ))
            let μ : Eμ := (1,0)
            let φ := fun i j s => f4OrientedOverlapMap isFwd h5K5RefOp
              (fun u v t => b u v t μ) (fun u v t => Φ u v t μ) (fun u v t => Ψ u v t μ) i j s
            let G := fun i j s => f4OrientedGen isFwd h5K5RefOp
              (fun u v t => b u v t μ) (fun u v t => Φ u v t μ) (fun u v t => Ψ u v t μ) i j s
            let C_an := fun i j l => f4NegUnitZ (fun s =>
              f4TripleGen (φ i j s 1) (φ j l s 1) (φ l i s 1) (G i j s) (G j l s) (G i l s)) 1
            let U := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.D.chart i}
            ∃ hp : (0 : GenerationParam 0) ∈ pick.domain a₀ hInput u v,
            let out := pick.operator a₀ hInput u v 0 hp
            let n := out.n
            let O_new := out.tuple
            ∃ (ref : Fin n → K5Chart) (g_new : MetricField),
              let C_new := opToCalibratedAffine O_new
              let keep := sameSourceKeep O_new
              let A_new := out.root
              IsIndependentOperatorObjectV2 Λ O_new ∧
              (∀ i, A_new.index i = i ∧ A_new.X i = univ ∧ A_new.V i = {q | keep 0 i q}) ∧
              (∀ i s, A_new.standard i s = id) ∧
              (∀ i s q, (A_new.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
              (∀ s, A_new.flat s ((false,false),false) f1CalibratedConePt = O_new.coneFrame 0) ∧
              CalibratedAffineRecovers C_new g_new ∧
              RayRecoversT (B.ray 0 1) g_new ∧ IsMarkedEinsteinGerm Λ g_new ∧
              germPlusRecord Λ g_new = germPlusRecord Λ g ∧ germMinusRecord Λ g_new = germMinusRecord Λ g ∧
              C_new.e0 = 1 ∧ C_new.beta0 = 1 ∧
              (∀ i j x ab1 ab2 q, O_new.rootTrans i j x ab1 ab2 q =
                h4P1RootTrans (O_new.modPatch i) (O_new.modPatch j)
                  (p1p1Coord (ab1, ab2) (O_new.modPatch i) q)) ∧
              (∀ i j l, O_new.COp i j l = C_an (ref i) (ref j) (ref l)) ∧
              (∀ i j, ∀ q ∈ O_new.OOp i j,
                f1ContactSymplect (O_new.phiY i j) (O_new.cY i j) q = A (ref i) (ref j) 0 1 q ∧
                let Y := B.Y 0 1
                let b_clock := fun z => -Y (.multiplier (ref i) (ref j) false) z *
                  (storedAffine Y (ref i) (ref j) (z,0)).2
                f1UnitLog (O_new.u1Torsor i j) q = -f1InvHomLift b_clock q ∧
                ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
                  let z := f1PhaseToContact q
                  storedAffine Y (ref i) (ref j) (z,t) =
                    (O_new.phiY i j z, (O_new.cY i j z)⁻¹ * t + O_new.u1Shift i j z)) ∧
              (∀ i j (V : Set F1PhasePt), IsOpen V → f1IsConic V → V ⊆ U (ref j) →
                ∀ D : Set F1PhasePt, IsOpen D → f1IsConic D → D ⊆ O_new.OOp i j →
                MapsTo (A (ref i) (ref j) 0 1) D V →
                ∀ m Q, f1ZIsAnalytic m V Q →
                  f1ZEqOn D (O_new.phiOp i j Q) (φ (ref i) (ref j) 1 m Q)) ∧
              ∃ (C_parent : CalibratedAffineTuple K5Chart) (m : ℕ)
                (C_mid : CalibratedAffineTuple (Fin m)) (r₁ : Fin m → K5Chart)
                (r₂ : Fin n → Fin m),
                IsCalibratedAffineObject Λ C_parent ∧ CalibratedAffineRecovers C_parent g_new ∧
                HasH5StoredSkyRestriction C_parent (B.ray 0 1) ∧
                IsCalibratedAffineObject Λ C_mid ∧
                h4IsCalibratedAffineFiniteRefinement C_parent C_mid r₁ ∧
                h4IsCalibratedAffineFiniteRefinement C_mid C_new r₂ ∧
                ref = r₁ ∘ r₂ ∧
              ∃ (h : CalibratedAffineHom (Fin n) ι) (hInv : CalibratedAffineHom ι (Fin n))
                (hNewNew : CalibratedAffineHom (Fin n) (Fin n)) (hOldOld : CalibratedAffineHom ι ι),
                IsCalibratedAffineComparison C_new C_old h ∧
                IsCalibratedAffineComparison C_old C_new hInv ∧
                hInv.f = h.fInv ∧ hInv.fInv = h.f ∧
                hInv.Vsrc = h.Vtgt ∧ hInv.Vtgt = h.Vsrc ∧
                IsFixedMarkIsometryVia h.base g_new g ∧ IsFixedMarkIsometryVia hInv.base g g_new ∧
                h4FixedRootChartSelectedPhysicalCounitV1 Λ O_new Q 1 (fun _ => 1)
                  id id h hInv (fun _ => 0) x A_new A_old ∧
                hNewNew.base = hInv.base ∘ h.base ∧ hOldOld.base = h.base ∘ hInv.base ∧
                IsCalibratedAffineComparison C_new C_new hNewNew ∧
                IsCalibratedAffineComparison C_old C_old hOldOld ∧
                CalibratedAffineComparisonGermEq C_new C_new hNewNew (idCalibratedAffineHom C_new) ∧
                CalibratedAffineComparisonGermEq C_old C_old hOldOld (idCalibratedAffineHom C_old) ∧
                normalProlongationLambda g_new (fun _ => 1) 0 = Λ ∧
                (let m := C_old.e0 / C_new.e0
                 m * C_new.e0 = C_old.e0 ∧ C_old.beta0 * m ^ 2 = C_new.beta0 ∧
                   (C_new.e0 / C_old.e0) * m = 1) ∧
                HasH5MatchedRayClock C_new C_old h ∧ HasH5MatchedRayClock C_old C_new hInv ∧
                HasH5RootedCounitLifts Λ O_new Q h hInv ∧
                HasH5TransportedAuxiliaryRootGerm C_old h hInv (B.Y 0 1 (.density false)) ∧
                HasH5RootSquareOnActualIncidence C_new C_old g_new g h hInv
                  (B.Y 0 1 (.density false)) ∧
                HasH5ComparisonToGivenLocalRootFrame C_old g hInv
                  (B.Y 0 1 (.density false)) ∧
                HasH5ActualSelectedSectionBridge P (B.Y 0 1) (B.ray 0 1) C_new C_old ref g h hInv ∧
                (∀ i j y, y ∈ h.Vsrc i → AtlasInChart C_old.O (h.f (i,y)) j →
                  let y' := atlasCoord C_old.phi (h.f (i,y)) j
                  y' ∈ h.Vtgt j → AtlasSame C_new.O C_new.phi (hInv.f (j,y')) (i,y) ∧
                    hInv.unit j i y' * h.unit i j y = 1 ∧
                    (hInv.unit j i y')⁻¹ * h.shift i j y + hInv.shift j i y' = 0) ∧
                (let χB := storedEval (B.Y 0 1) true
                 let σB : MPt → ℂ := fun x => B.Y 0 1 (.density false) x
                 let gB := generationAuxMetric (B.Y 0 1) (W.metric 0 1)
                 ∀ (β' : MPt → ℂ) (e' : ℂ), AnalyticAt ℂ β' 0 → β' 0 * e' ^ 2 = 1 →
                   let ρ := fun y => C_old.e0 * σB (hInv.base y)
                   ∃ r : MPt → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = e' / C_old.e0 ∧
                     let σ' := fun y => r y * ρ y
                     let gaux := normalRescaledMetric g σ'
                     let ID := normalProlongationI gaux σ'
                     let IB := normalProlongationI gB σB
                     AnalyticAt ℂ σ' 0 ∧ σ' 0 = e' ∧
                     (∀ᶠ y in 𝓝 (0 : MPt), β' y * σ' y ^ 2 = 1) ∧
                     pullback χB (W.metric 0 1) =ᶠ[𝓝 (0 : MPt)] g_new ∧
                     gB =ᶠ[𝓝 (0 : MPt)] normalRescaledMetric g_new σB ∧
                     pullback h.base gaux =ᶠ[𝓝 (0 : MPt)]
                       normalRescaledMetric gB (fun x => σ' (h.base x) / σB x) ∧
                     (∀ᶠ x in 𝓝 (0 : MPt),
                       HasSameAuxiliaryWholeSectionAt (id : MPt → MPt) g σ' Λ (h.base x) ∧
                       HasSameAuxiliaryWholeSectionAt χB (W.metric 0 1) σB Λ x ∧
                       normalProlongationLambda gaux σ' (h.base x) = Λ ∧
                       normalProlongationLambda gB σB x = Λ ∧
                       normalTractorScaleChange gaux (fun y => (σ' y)⁻¹) (h.base x) (ID (h.base x)) =
                         trI Λ ∧
                       normalTractorScaleChange g_new σB x
                         (normalTractorCoordinatePullback h.base x
                           (normalTractorScaleChange gaux (fun y => (σ' y)⁻¹) (h.base x) (ID (h.base x)))) =
                         IB x))
          (∀ v : SameSourceOverlapRequest u.Tc, Comparison v) ∧
          ∃ v : SameSourceOverlapRequest u.Tc, Comparison v
      (∀ u : SameSourceAnalyticRequest P a₀, Analytic u) ∧
      ∃ W : CartanGenerationWitness 0, ∃ hW : IsProp61AnalyticWitness P a₀ Tb Tin' W,
        Analytic (SameSourceAnalyticRequest.mk Tc Tb Tin' hTc hTb hTin W hW)

/-- A fixed, independently admitted H.1 object with its specified local root. -/
def HasSameRootedIndependentCounit (P : GenerationPresentation)
    (pick : SameRootedSourceSelection P) : Prop :=
  ∀ (Λ : ℂ) (ι α : Type) (Q : IndependentOperatorTuple ι) (x : MPt → MPt)
    (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x),
    IsIndependentOperatorObjectV2 Λ Q → x 0 = 0 →
    SameSourceOldStraightening R_old → SameSourceOldAngularCover R_old →
    R_old.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0 →
    HasSameRootedIndependentCounitAt P pick Λ Q x R_old

/-- The same fixed-object comparison on every fibre of the retained parameter
set, retaining the root obtained by restricting the original family. -/
def HasSameRootedRetainedIndependentCounit (P : GenerationPresentation)
    (pick : SameRootedSourceSelection P) : Prop :=
    ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (B : H1BoundedIndependentFamilyV1 (α := α) (β := β) a Tin R D L O sites)
      (u : H1PassiveParameterV1 k), u ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
      let Q := O u.1 u.2
      let Λ := L u.1 u.2
      let s : H1PassivePointV1 k := (u,0)
      let x : MPt → MPt := fun _ => 0
      s ∈ B.pointCore ∧ IsIndependentOperatorObjectV2 Λ Q ∧ x 0 = 0 ∧
      ∃ K : H4OriginalRootAtEndpointV1 (α := α) Q 0,
        h4EndpointKeepsRootAtlasV1 B.rootAtlas s K ∧
        let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x :=
          { index := K.atlas.index
            X := K.atlas.X
            V := K.atlas.V
            open_base := K.atlas.open_base
            open_angle := K.atlas.open_angle
            standard := K.atlas.standard
            line := K.atlas.line
            lift := K.atlas.lift
            flat := K.atlas.flat
            flat_iso := K.atlas.flat_iso
            square := K.atlas.square
            angular := K.atlas.angular }
        SameSourceOldStraightening R_old ∧
        SameSourceOldAngularCover R_old ∧
        R_old.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0 ∧
        HasSameRootedIndependentCounitAt P pick Λ Q x R_old

end ProjectiveTwistorEinsteinGerms.Cards

end
