module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_raw_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_sky_module_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_designated_path_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

set_option maxHeartbeats 2400000 in
/-- H.1, H.4 and J.6. The incidence action of the given arrows on a
joint neighborhood of the retained points determines a single angular
map per edge, read analytically in every matching chart pair. Keep these
maps before choosing any further domains or tiles. On each original
parent a normalized frame exists. In any given admissible frames and
with the specified full spin lifts, the same cover realizes the marked
comparisons at all reached points and the mixed lifts at each prefix.
The closed stars of the initial skies follow these very angular maps
into the chosen vertex tiles, with all prescribed restrictions. -/
def T_9_12_designated_physical_diagram_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
  ∀ {k : ℕ} {V : Type} {ι α γ V₀ E₀ U₀ C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E₀ v)] [∀ v, Fintype (U₀ v)] [∀ v, Fintype (C₀ v)]
    {a : GenerationInput k} {Tin R : ℝ}
    {D₀ : ∀ v, ConditionedDiagramData k (V₀ v) (E₀ v) (U₀ v) (C₀ v)}
    {L : ∀ _ : V, GenerationParam k → ℂ → ℂ}
    {G : ∀ v, GenerationParam k → ℂ → IndependentOperatorTuple (ι v)}
    {Z E U J I : Type} [Fintype Z] [Fintype E] [Fintype U] [Fintype J] [Fintype I]
    (D : ConditionedDiagramData k Z E U J),
    IsConditionedFiniteDiagram a Tin D → IsOpen a.base →
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    ∀ (n : I → ℕ) (v : ∀ j, Fin (n j + 1) → V)
      (t : ∀ j, Thm912DiagramTraceV1 D (n j)) (K : I → Set (H1PassivePointV1 k))
      (h : ∀ j (i : Fin (n j)), H1PassiveParameterV1 k →
        CalibratedAffineHom (ι (v j i.castSucc)) (ι (v j i.succ)))
      (A : ∀ j, Fin (n j) → H1PassivePointV1 k → FullSpinGroup.Spin),
      (∀ j, IsCompact (K j)) →
      (∀ j, ∀ y ∈ K j, y.1 ∈ Ω ∧
        PathAdmissibleOn D y.1.1 y.1.2 ((t j).tail 0) (((t j).read 0).symm y.2)) →
      (∀ j (i : Fin (n j)), ∀ p ∈ Ω, ∀ x ∈ D.parent ((t j).u i.castSucc),
        (h j i p).base ((t j).read i.castSucc x) =
          (t j).read i.succ (stepEval D p.1 p.2 ((t j).step i) x)) →
      let X := fun j i (y : H1PassivePointV1 k) => j6ePathBase (fun l => (h j l y.1).base) i y.2
      let Y := fun j i (y : H1PassivePointV1 k) => (y.1, X j i y)
      let sites := fun w => ⋃ j, ⋃ i, ⋃ (_ : v j i = w), Y j i '' K j
      (∀ w, IsCompact (sites w)) ∧
      ∀ (F : ∀ w, H1BoundedIndependentFamilyRelativeV2 (α := α w) (β := γ w)
          a Tin R (D₀ w) (L w) (G w) (sites w)),
        (∀ w, IsH1SeparatedAtRetainedIncidenceV1Projective (F w)) →
        ∃ (Nwin : ∀ w, α w → ℕ)
          (W : ∀ w c, Fin (Nwin w c) → Thm912QuantizedWindowV1 k (ι w)),
        (∀ w, Thm912QuantizedBetaCoverV1Projective Can β (F w) (Nwin w) (W w)) ∧
        (∀ w, Thm912SuppliedSkyV1Projective (F w)) ∧
        (∀ j, ∀ y ∈ K j, ∀ i, Y j i y ∈ (F (v j i)).base.pointCore ∧
          X j i y = thm912GraphReadV1 (t j) i y) ∧
        ∃ b : ℝ, 0 < b ∧
        (∀ j, ∀ y ∈ K j, ∀ u ∈ Metric.ball y b, ∀ i,
          u.1 ∈ Ω ∧ Thm912GraphChartV1 (t j) i u ∧
          X j i u = thm912GraphReadV1 (t j) i u ∧
          (∀ N : ℕ, h5JetEq N u (X j i) (thm912GraphReadV1 (t j) i)) ∧
          ∀ z ∈ Metric.ball (X j i u) b, z ∈ (t j).read i '' D.parent ((t j).u i) ∧
            (u.1,z) ∈ (F (v j i)).skyParent) ∧
        let Parent := fun (u : V) (O : IndependentOperatorTuple (ι u)) (x : MPt) (Z : Set MPt) =>
          IsOpen Z ∧ 0 ∈ Z ∧ x ∈ Z ∧ IsPreconnected Z ∧
          (∀ a b, IsAtlasHolOn O.OY O.phiY (Z ×ˢ Set.univ)
            (fun q : MPt × (ℂ × ℂ) => O.Q q.1 a b q.2)) ∧
          (∀ y ∈ Z, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q y) ∧
          (∀ y ∈ Z, Thm912LiftAtV1 (opToCalibratedAffine O) y) ∧
          h1ProjectiveExtensionOn (opToCalibratedAffine O) Z
        (∀ u, ∀ s ∈ (F u).base.pointCore, ∀ Z, Parent u (G u s.1.1 s.1.2) s.2 Z →
          ∃ e : MPt ≃L[ℂ] MPt, Thm912RawParentV1 (G u s.1.1 s.1.2) s.2 Z e ∧
            (s.2 = 0 → e = ContinuousLinearEquiv.refl ℂ MPt)) ∧
        let edge := fun j (i : Fin (n j)) => Y j i.castSucc '' K j
        let nextPt := fun j (i : Fin (n j)) (s : H1PassivePointV1 k) => (s.1,(h j i s.1).base s.2)
        let pointObj := fun u (s : H1PassivePointV1 k) => G u s.1.1 s.1.2
        let graph := fun j (i : Fin (n j)) (s : H1PassivePointV1 k) a b z c d w =>
          let Q := pointObj (v j i.castSucc) s
          let Q' := pointObj (v j i.succ) s
          AtlasMapsTo Q.OY Q.phiY Q'.OY Q'.phiY (h j i s.1).Vsrc (h j i s.1).f
            (Q.Q s.2 a b z) (Q'.Q (nextPt j i s).2 c d w)
        -- Joint domains of the original representatives, without a chosen sky map.
        (∀ j i, ∀ s ∈ edge j i,
          let Q := pointObj (v j i.castSucc)
          let Q' := pointObj (v j i.succ)
          let f := h j i
          AnalyticAt ℂ (fun u : H1PassivePointV1 k => (f u.1).base u.2) s ∧
          (∀ᶠ u in 𝓝 s, IsAtlasMapOn (Q u).OY (Q u).phiY (Q' u).OY (Q' u).phiY
            (f u.1).Vsrc (f u.1).f ∧ ∀ a b z, ∃ c d w, graph j i u a b z c d w) ∧
          ∀ a b z l m,
            let y := atlasCoord (Q s).phiY ((Q s).Q s.2 a b z) l
            AtlasInChart (Q s).OY ((Q s).Q s.2 a b z) l → y ∈ (f s.1).Vsrc l →
            AtlasInChart (Q' s).OY ((f s.1).f (l,y)) m →
            (∀ᶠ t : H1PassiveParameterV1 k × P9Pt in 𝓝 (s.1,y),
              t.2 ∈ (f t.1).Vsrc l ∧
              AtlasInChart (G (v j i.succ) t.1.1 t.1.2).OY ((f t.1).f (l,t.2)) m) ∧
            AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × P9Pt =>
              atlasCoord (G (v j i.succ) t.1.1 t.1.2).phiY ((f t.1).f (l,t.2)) m) (s.1,y)) →
        ∃ χ : ∀ j, Fin (n j) → H1PassivePointV1 k × SkySpinPoint → SkySpinPoint,
        (∀ j i, edge j i ⊆ (F (v j i.castSucc)).base.pointCore ∧
          MapsTo (nextPt j i) (edge j i) (F (v j i.succ)).base.pointCore ∧
          (∀ s ∈ edge j i, ∀ θ : SkySpinPoint, ContinuousAt (χ j i) (s,θ) ∧
            ∀ᶠ q in 𝓝 (s,θ), ∃ a b z c d w,
              skySpinChart a b z = q.2 ∧ skySpinChart c d w = χ j i q ∧ graph j i q.1 a b z c d w) ∧
          (∀ s ∈ edge j i, ∀ᶠ u in 𝓝 s, ∀ a b z c d w,
            skySpinChart c d w = χ j i (u,skySpinChart a b z) ↔ graph j i u a b z c d w) ∧
          ∀ s ∈ edge j i, ∀ (a b c d : Bool) (q r : H3ModQ),
            skySpinChart c d (r 0,r 1) = χ j i (s,skySpinChart a b (q 0,q 1)) →
            ∃ (U : Set (H1PassivePointV1 k)) (V' : Set H3ModQ)
              (f : H1PassivePointV1 k → H3ModQ → H3ModQ),
              IsOpen U ∧ s ∈ U ∧ IsOpen V' ∧ q ∈ V' ∧ f s q = r ∧
              AnalyticOnNhd ℂ (fun u : H1PassivePointV1 k × H3ModQ => f u.1 u.2) (U ×ˢ V') ∧
              ∀ u ∈ U, ∀ z ∈ V',
                skySpinChart c d (f u z 0,f u z 1) = χ j i (u,skySpinChart a b (z 0,z 1)) ∧
                graph j i u a b (z 0,z 1) c d (f u z 0,f u z 1)) ∧
        -- Both conclusions use only pointwise availability of the original operator parent.
        ∀ (_ : ∀ u, ∀ s ∈ (F u).base.pointCore,
          ∃ Z, s.2 ∈ Z ∧ Thm912OperatorParentV1 (G u s.1.1 s.1.2) Z),
        (∀ (p : H1PassiveParameterV1 k) (Λ : ℂ),
          let Occ := {w : V × MPt // (p,w.2) ∈ sites w.1}
          let x := fun w : Occ => w.val.2
          let O := fun w : Occ => G w.val.1 p.1 p.2
          let occ := fun j z (hz : (p,z) ∈ K j) (i : Fin (n j+1)) =>
            (⟨(v j i, X j i (p,z)), mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,
              mem_iUnion.mpr ⟨rfl,⟨(p,z),hz,rfl⟩⟩⟩⟩⟩ : Occ)
          (∀ w : Occ, L w.val.1 p.1 p.2 = Λ) →
          ∃ g : V → MetricField,
          (∀ (w : Occ) (y : MPt) (Z' : Set MPt) (f : MPt ≃L[ℂ] MPt),
            Thm912RawParentV1 (O w) y Z' f →
            Thm912LocalParentV1 (O w) y Z' (g w.val.1) f ∧
            ∀ (Z'' : Set MPt) (g' : MetricField),
              (∀ r ∈ Z'', Thm912PairingInFrameV1 (opToCalibratedAffine (O w)) r 1 (g' r)) →
              EqOn (g w.val.1) g' (Z' ∩ Z'')) ∧
          ∀ (Z₀ : Occ → Set MPt) (e : Occ → MPt ≃L[ℂ] MPt),
            (∀ w, Thm912RawParentV1 (O w) (x w) (Z₀ w) (e w)) →
            (∀ j z (hz : (p,z) ∈ K j) (i : Fin (n j)),
              let u := occ j z hz
              Thm912LocalStepV1 (O (u i.castSucc)) (O (u i.succ))
                (x (u i.castSucc)) (x (u i.succ)) (e (u i.castSucc)) (e (u i.succ))
                (h j i p) (A j i (Y j i.castSucc (p,z)))) →
            (∃ old : ∀ w : Occ, H4OriginalRootAtEndpointV1 (α := α w.val.1) (O w) (x w),
              ∀ w, h4EndpointKeepsRootAtlasV1 (F w.val.1).base.rootAtlas (p,x w) (old w)) ∧
            let P := fun w => thm912MarkInV1 (x w) (e w)
            let R' := fun w => thm912MarkOutV1 (x w) (e w)
            let Q := fun w => h4ReindexPointV1 (O w) (P w)
            (∀ w, (∃ W₀, x w ∈ W₀ ∧ Thm912OperatorParentV1 (O w) W₀) ∧
              Thm912LocalReadingV1 Λ (O w) (x w) (Z₀ w) (g w.val.1) (e w)) ∧
            ∃ hQ : ∀ w, IsIndependentOperatorObjectV2 Λ (Q w),
            ∀ (old : ∀ w : Occ, H4OriginalRootAtEndpointV1 (α := α w.val.1) (O w) (x w)),
              ∃ root : ∀ w : Occ, H4OriginalRootAtEndpointV1 (α := α w.val.1) (Q w) 0,
                (∀ w, (P w = id → HEq (old w) (root w)) ∧
                  ∃ o : H4OriginalRootAtEndpointV1 (α := α w.val.1) (O w) (P w 0),
                    HEq (old w) o ∧ Thm912ReindexedRootV1 (P w) o (root w)) ∧
                let B := fun w => β Λ (Q w) (root w) (hQ w)
                let N := fun w => Can Λ (B w).gE (B w).hgE
                let r := fun w => (B w).data.ρ_O
                let C := fun w => opToCalibratedAffine (Q w)
                -- No compatibility is needed for the transport of an arbitrary root.
                -- Matching the original atlas also realizes the two mixed routes.
                let kept := ∀ w : Occ, h4EndpointKeepsRootAtlasV1
                  (F w.val.1).base.rootAtlas (p,x w) (old w)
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
                let vertex := fun (v₀ : Occ) =>
                  let s := (p,x v₀)
                  let A := O v₀
                  let Q := Q v₀
                  let P := P v₀
                  let R' := R' v₀
                  let F := F v₀.val.1
                  let N := Nwin v₀.val.1
                  let W := W v₀.val.1
                  let root := root v₀
                  let hQ := hQ v₀
                  Q.modAct 0 = A.modAct s.2 ∧ Q.tauMod 0 = A.tauMod s.2 ∧
                  Q.coneFrame 0 = A.coneFrame s.2 ∧ Q.skyFrame 0 = A.skyFrame s.2 ∧
                  Q.coneLocSys 0 = A.coneLocSys s.2 ∧
                  -- The window conclusion is that of the one-vertex realization, with these data.
                  let p := thm912PackPointV1 s
                  let B := β Λ Q root hQ
                  let M := Can Λ B.gE B.hgE
                  let d := B.data
                  let point := fun (c : α v₀.val.1) (q : H3ModQ) (j : Fin (N c)) =>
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
                    Thm912QuantizedAtV1 Can β (L v₀.val.1) (G v₀.val.1) w s q ∧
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
                        ∀ (c : α v₀.val.1) (q : H3ModQ) (l : Fin (N c)),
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
                  (∀ a b z, ∃ (i : ι v₀.val.1) (c : α v₀.val.1) (q : H3ModQ) (j : Fin (N c)),
                    let w := W c j
                    F.base.rootAtlas.index c = i ∧ (s,q) ∈ F.base.labelledCore i ∧
                    (s,q) ∈ F.base.rootCore c ∧ (s,q) ∈ thm912WindowDomainV1 w ∧ w.i = i ∧
                    A.modPatch i = w.patch ∧ P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) ∧
                    point c q j) ∧
                  (∀ c q j, (s,q) ∈ thm912WindowDomainV1 (W c j) → point c q j) ∧
                  (∀ {κ δ : Type} [Fintype δ] {I : IndependentOperatorTuple κ}
                      {h : CalibratedAffineHom (ι v₀.val.1) κ} {g : CalibratedAffineHom κ (ι v₀.val.1)}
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
                let mixed := fun (u v : Occ)
                    (h : CalibratedAffineHom (ι u.val.1) (ι v.val.1)) (s : FullSpinGroup.Spin) =>
                  let O := Q u
                  let I := Q v
                  let D := B v
                  let B := B u
                  let M := Can Λ B.gE B.hgE
                  let N := Can Λ D.gE D.hgE
                  let r := D.data.ρ_O
                  let t := h4CompAffHom (opToCalibratedAffine I) h D.data.h_beta
                  let q := h4CompAffHom (opToCalibratedAffine O) B.data.h_betaInv t
                  let b := h4CompAffHom (opToCalibratedAffine M.Q_can) B.data.h_beta q
                  let tgt : ∀ x, x ∈ ({0} : Set MPt) → H4OriginalRootAtEndpointV1 (α := α v.val.1) I x :=
                    fun x hx => (show 0 = x from (mem_singleton_iff.mp hx).symm) ▸ root v
                  let R := J6eRootedOpRef Λ O N.Q_can r N.E_can N.φ_can N.ψ_can (root u) N.W_can N.oldQ_can
                  q.base = h.base ∧ t.base = h.base ∧ b.base = h.base ∧
                  IsGeneralPhysicalSpinIsometry B.gE D.gE r N.E_can N.φ_can N.ψ_can h.base s ∧
                  CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O)
                    (opToCalibratedAffine N.Q_can) (t,s) (b,s) ∧
                  tgt 0 (mem_singleton _) = root v ∧
                  ∃ (hM : (0 : MPt) ∈ M.W_can) (hN : (0 : MPt) ∈ N.W_can),
                    let H := J6eRootedOpRef Λ O I r N.E_can N.φ_can N.ψ_can (root u) {0} tgt
                    let C := J6eRootedOpRef Λ M.Q_can N.Q_can r N.E_can N.φ_can N.ψ_can
                      (M.oldQ_can 0 hM) N.W_can N.oldQ_can
                    (∃ (f : H) (g : C) (d e : R),
                      lifted h s f ∧ lifted q s g ∧ lifted t s d ∧ lifted b s e ∧ compared d e s hN) ∧
                    (∀ f : H, J6ePathLiftOf h s f → lifted h s f) ∧
                    (∀ g : C, J6ePathLiftOf q s g → lifted q s g) ∧
                    ∀ d e : R, J6ePathLiftOf t s d → J6ePathLiftOf b s e →
                      lifted t s d ∧ lifted b s e ∧ compared d e s hN
                (∀ w, IsValidJ6eObjectBetaEntry Λ (Q w) (root w) Can (B w) ∧
                  ActualNonlinearMetricPullback.pullback (P w) (g w.val.1) =ᶠ[𝓝 (0 : MPt)] (B w).gE) ∧
                (∀ w, Thm912PhysicalSkyV1Projective Can β (F w.val.1) (Nwin w.val.1) (W w.val.1)
                  (p,x w) Λ (P w) (R' w) (root w) (hQ w)) ∧
                (kept → ∀ w, vertex w) ∧
                ∀ j z (hz : (p,z) ∈ K j),
                  let u := occ j z hz
                  let l := fun i : Fin (n j) => thm912MarkedHomV1
                    (x (u i.castSucc)) (x (u i.succ)) (e (u i.castSucc)) (e (u i.succ)) (h j i p)
                  let T := fun q : H1PassivePointV1 k =>
                    thm912SpinPrefixV1 (fun i : Fin (n j) => A j i (Y j i.castSucc q))
                  ∃ (H : ∀ i : Fin (n j+1), CalibratedAffineHom (ι (v j 0)) (ι (v j i)))
                    (S : Fin (n j+1) → FullSpinGroup.Spin),
                    J6ePathComposite (fun i => C (u i)) (fun i => N (u i)) (fun i => r (u i))
                      l (fun i => A j i (Y j i.castSucc (p,z))) H S ∧
                    (∀ i : Fin (n j), S i.succ = A j i (Y j i.castSucc (p,z)) * S i.castSucc ∧
                      HasFDerivAt (l i).base
                        (Matrix.toLin' (FullSpinGroup.vectorMatrix (A j i (Y j i.castSucc (p,z))))).toContinuousLinearMap 0) ∧
                    S = T (p,z) ∧
                    (∀ i, ((S i).1.val).det = 1 ∧ ((S i).2.val).det = 1 ∧
                      FullSpinGroup.central * S i ≠ S i ∧
                      FullSpinGroup.vectorMatrix (FullSpinGroup.central * S i) =
                        FullSpinGroup.vectorMatrix (S i)) ∧
                    (∀ i, (H i).base 0 = 0 ∧ P (u i) 0 = thm912GraphReadV1 (t j) i (p,z) ∧
                      (∀ q, P (u i) ((H i).base q) = X j i (p, P (u 0) q)) ∧
                      (∀ q, (p,P (u 0) q) ∈ Metric.ball (p,z) b →
                        P (u i) ((H i).base q) = thm912GraphReadV1 (t j) i (p,P (u 0) q)) ∧
                      J6ePathSquare (B (u 0)) (B (u i)) (H i) (S i)) ∧
                    (kept → ∀ i, mixed (u 0) (u i) (H i) (S i)) ∧
                    ∀ σ : H1PassivePointV1 k → Fin (n j+1) → FullSpinGroup.Spin,
                      σ =ᶠ[𝓝 (p,z)] T → σ (p,z) = S ∧
                      ((∀ i a b, AnalyticAt ℂ (fun q => (A j i q).1 a b) (Y j i.castSucc (p,z)) ∧
                        AnalyticAt ℂ (fun q => (A j i q).2 a b) (Y j i.castSucc (p,z))) →
                      ∀ i a b m,
                        h5JetEq m (p,z) (fun q => (σ q i).1 a b) (fun q => (T q i).1 a b) ∧
                        h5JetEq m (p,z) (fun q => (σ q i).2 a b) (fun q => (T q i).2 a b))) ∧
        -- The two subsequent refinements require only the original parents at each point.
        ∀ (_ : ∀ u, ∀ s ∈ (F u).base.pointCore, ∃ Z, Parent u (G u s.1.1 s.1.2) s.2 Z),
        let S := H1PassivePointV1 k × SkySpinPoint
        let A := fun j => K j ×ˢ (univ : Set SkySpinPoint)
        let B := fun w => (F w).base.pointCore ×ˢ (univ : Set SkySpinPoint)
        let Y₀ := H1PassivePointV1 k × H3ModQ
        ∃ (N : ∀ u, α u → ℕ) (idx : ∀ u c, Fin (N u c) → Fin (Nwin u c)),
        let Tag := fun u => Σ c, Fin (N u c)
        let win := fun u (d : Tag u) => W u d.1 (idx u d.1 d.2)
        let e := fun u (d : Tag u) (y : Y₀) =>
          (y.1, skySpinChart (win u d).patch.1 (win u d).patch.2 (y.2 0, y.2 1))
        ∃ (z : ∀ u, Tag u → Y₀) (Gv Hv : ∀ u, Tag u → Set Y₀)
          (Bi : ∀ u, Tag u → Set (H1PassivePointV1 k))
          (Iv : ∀ u (d : Tag u), Thm912MovingModuleChartV1Projective (F u) d.1
            (z u d).1 (z u d).2 (Bi u d) (win u d).tgt)
          (Ωv : ∀ u, ↥(B u) → Tag u → Tag u → Set (H1PassivePointV1 k))
          (St Ss : ∀ u, ↥(B u) → Tag u → Tag u → Set H3ModQ)
          (Rv : ∀ u, ↥(B u) → Tag u → Tag u → H1PassivePointV1 k → OpModSec → OpModSec),
        let C := fun u d => e u d '' Hv u d
        (∀ u, T2Space SkySpinPoint ∧ IsCompact (B u) ∧
          (∀ d, z u d ∈ Hv u d ∧ IsCompact (Hv u d) ∧ Hv u d ⊆ (F u).base.rootCore d.1 ∧
            Hv u d ⊆ Gv u d ∧ IsOpen (Gv u d) ∧
            Gv u d ⊆ thm912WindowDomainV1 (win u d) ∩
              ((Iv u d).Ω ×ˢ Metric.ball (z u d).2 (Iv u d).rV) ∧
            IsOpen (Bi u d) ∧ (z u d).1 ∈ Bi u d ∧ Bi u d ⊆ (F u).skyParent ∧
            Bi u d ×ˢ Metric.ball (z u d).2 (Iv u d).rV ⊆ thm912WindowDomainV1 (win u d) ∧
            IsOpenEmbedding (e u d) ∧ IsClosedEmbedding (fun y : ↥(Hv u d) => e u d y.val) ∧
            IsCompact (C u d) ∧ IsClosed (C u d) ∧
            ∀ y ∈ Gv u d, Thm912QuantizedAtV1 Can β (L u) (G u) (win u d) y.1 y.2) ∧
          (∀ c, ∀ y ∈ (F u).base.rootCore c, ∃ l, y ∈ Hv u ⟨c,l⟩) ∧
          (∀ d f y r, e u d y = e u f r ↔ y.1 = r.1 ∧
            P1P1Same (win u d).patch.1 (win u d).patch.2 (y.2 0, y.2 1)
              (win u f).patch.1 (win u f).patch.2 (r.2 0, r.2 1)) ∧
          (⋃ d, C u d) = B u ∧
          (∀ s ∈ (F u).base.pointCore, ∀ a b r, ∃ (d : Tag u) (q : H3ModQ),
            (s,q) ∈ Hv u d ∧ (win u d).i = (F u).base.rootAtlas.index d.1 ∧
            (s,q) ∈ (F u).base.labelledCore (win u d).i ∧
            P1P1Same a b r (win u d).patch.1 (win u d).patch.2 (q 0,q 1) ∧
            e u d (s,q) = (s,skySpinChart a b r)) ∧
          ∀ (x : ↥(B u)) d f y r,
            y ∈ Hv u d → r ∈ Hv u f → e u d y = x.val → e u f r = x.val →
            Thm912SkyModuleTransportV1Projective (F u) (win u d) (win u f) (Iv u d) (Iv u f)
              y.1 y.2 r.2 (Ωv u x d f) (St u x d f) (Ss u x d f) (Rv u x d f)) ∧
        -- Prescribe the additional domains after seeing all the transports.
        ∀ (Pv : ∀ u, ↥(B u) → Set S) (Qv : ∀ u, ↥(B u) → Tag u → Set Y₀)
          (R₀ : ∀ u, ↥(B u) → ∀ l : Fin 3, (Fin (l.val + 2) → Tag u) → Fin (l.val + 2) → Set Y₀),
          (∀ u x, Pv u x ∈ 𝓝 x.val) →
          (∀ u x d, ∀ y ∈ Hv u d, e u d y = x.val → Qv u x d ∈ 𝓝 y) →
          (∀ u (x : ↥(B u)) (l : Fin 3) (f : Fin (l.val + 2) → Tag u) (i : Fin (l.val + 2)),
            (∀ a, x.val ∈ C u (f a)) → ∀ y ∈ Hv u (f i), e u (f i) y = x.val → R₀ u x l f i ∈ 𝓝 y) →
          ∃ (m : V → ℕ) (tiles : ∀ u, Fin (m u) → Set S)
            (tag : ∀ u, Fin (m u) → Tag u) (pt₀ center₀ : ∀ u, Fin (m u) → ↥(B u)),
          (∀ u, B u ⊆ ⋃ d, tiles u d ∧
            ∀ d, let star := h4ClosedStar (tiles u) d
                 let x := center₀ u d
                 IsOpen (tiles u d) ∧ (pt₀ u d).val ∈ tiles u d ∩ C u (tag u d) ∧
                 IsCompact star ∧ star ⊆ Pv u x ∧
                 (∀ t, (star ∩ C u t).Nonempty → x.val ∈ C u t) ∧
                 (∀ t, x.val ∈ C u t → star ⊆ e u t '' (Gv u t ∩ Qv u x t)) ∧
                 (∀ t f, x.val ∈ C u t → x.val ∈ C u f →
                   star ⊆ e u t '' (Gv u t ∩ (Ωv u x t f ×ˢ St u x t f)) ∧
                   star ⊆ e u f '' (Gv u f ∩ (Ωv u x t f ×ˢ Ss u x t f))) ∧
                 (∀ (l : Fin 3) (f : Fin (l.val + 2) → Tag u) (i : Fin (l.val + 2)),
                   (∀ a, x.val ∈ C u (f a)) →
                   star ⊆ e u (f i) '' (Gv u (f i) ∩ R₀ u x l f i)) ∧
                 ∀ b, (closure (tiles u d) ∩ closure (tiles u b)).Nonempty →
                   x.val ∈ C u (tag u b) ∧ closure (tiles u b) ⊆ star) ∧
          -- The path refinement lands in these very tiles.
          ∃ pick : ∀ w, ↥(B w) → Fin (m w),
          (∀ w x, x.val ∈ tiles w (pick w x)) ∧
          let arrow := fun j (i : Fin (n j)) (p : H1PassiveParameterV1 k) x x' c d z c' d' z' =>
            let O := G (v j i.castSucc) p.1 p.2
            let O' := G (v j i.succ) p.1 p.2
            AtlasMapsTo O.OY O.phiY O'.OY O'.phiY (h j i p).Vsrc (h j i p).f
              (O.Q x c d z) (O'.Q x' c' d' z')
          let angle := fun j (q : S) =>
            Fin.induction (motive := fun _ => SkySpinPoint) q.2
              (fun (i : Fin (n j)) r => χ j i (Y j i.castSucc q.1,r))
          let H := fun j i (q : S) => (Y j i q.1,angle j q i)
          (∀ j, H j 0 = id ∧ ∀ i : Fin (n j), ∀ q : S,
            H j i.succ q =
              ((q.1.1,(h j i q.1.1).base (X j i.castSucc q.1)),χ j i (H j i.castSucc q))) ∧
          ∃ keep : ∀ j i, MapsTo (H j i) (A j) (B (v j i)),
          (∀ j i, ∀ q ∈ A j, ContinuousAt (H j i) q) ∧
          ∀ (P : ∀ j, ↥(A j) → Set S) (Q : ∀ j, ↥(A j) → Fin (n j + 1) → Set S),
            (∀ j x, P j x ∈ 𝓝 x.val) → (∀ j x i, Q j x i ∈ 𝓝 (H j i x.val)) →
            ∃ (l : I → ℕ) (T : ∀ j, Fin (l j) → Set S) (pt center : ∀ j, Fin (l j) → ↥(A j)),
              ∀ j, A j ⊆ ⋃ a, T j a ∧
              ∀ a, let x := center j a
                   let C := h4ClosedStar (T j) a
                   IsOpen (T j a) ∧ (pt j a).val ∈ T j a ∧ IsCompact C ∧ C ⊆ P j x ∧
                   (∀ q ∈ C, q.1 ∈ Metric.ball x.val.1 b) ∧
                   (∀ i, let w := v j i
                         let d := pick w ⟨H j i x.val, keep j i x.property⟩
                         MapsTo (H j i) C (tiles w d) ∧ MapsTo (H j i) C (h4ClosedStar (tiles w) d) ∧
                         MapsTo (H j i) C (Q j x i) ∧
                         ∀ q ∈ C, X j i q.1 = thm912GraphReadV1 (t j) i q.1 ∧
                           Y j i q.1 ∈ (F w).skyParent) ∧
                   ∀ (i : Fin (n j)) (q : S), q ∈ C → ∀ c d z c' d' z',
                     skySpinChart c d z = angle j q i.castSucc →
                     skySpinChart c' d' z' = angle j q i.succ →
                     arrow j i q.1.1 (X j i.castSucc q.1) (X j i.succ q.1) c d z c' d' z'

end ProjectiveTwistorEinsteinGerms.Cards
end
