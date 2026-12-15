module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

/-- H.1, H.5 and J.6, original side at the marked sky. One strict
contact change takes the standard axis to the stored central sky in
each compact chart. Its local quantizations are fixed throughout the
amplitude and input domain. The standard generator and the signed
half-form changes have joint analytic representatives. At amplitude
one each actual module point has a two-sided straightening with its
own nonvanishing generator coefficient in the selected root. The
actual descent reads the same signed change on local sections.
The chosen straightening need not literally be the fixed quantization. -/
def T_9_12_generated_module_charts_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := ℂ × GenerationParam k
    let M := Metric.ball (0 : ℂ) v.Re ×ˢ Ω
    let J := fun z : P9Pt => ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
    let L := fun y : P9Pt => ![y 0 + y 1 * y 2, y 2, -y 1, y 3, y 4]
    let Y := fun w : ℂ × ℂ => (![0, 0, w.1, 0, w.2] : P9Pt)
    let χ := fun σ τ (q : H3ModQ) => p1p1Coord σ τ (q 0,q 1)
    let H := fun σ τ (q : H3ModQ) => h4P1RootTrans σ τ (q 0,q 1)
    IsOpen Ω ∧ a.retained ⊆ Ω ∧ (∀ p ∈ Ω, ((1 : ℂ),p) ∈ M) ∧
    (∀ z, L (J z) = z ∧ J (L z) = z ∧
      ∀ w, p81ContactForm (J z) (fderiv ℂ J z w) = p81ContactForm z w) ∧
    (∀ V, IsOpen V → h4JointModuleFamilyV1 M V 0 (fun _ => opModGen0)) ∧
    (∀ σ τ : P1P1Chart, ∀ q : H3ModQ,
      (σ.1 ≠ τ.1 → q 0 ≠ 0) → (σ.2 ≠ τ.2 → q 1 ≠ 0) →
      H σ τ q ≠ 0 ∧
      (∀ μ : E, AnalyticAt ℂ (fun x : E × H3ModQ => H σ τ x.2) (μ,q)) ∧
      H σ τ q ^ 2 =
        fderiv ℂ (fun x => (χ σ τ x).1) q ![1,0] * fderiv ℂ (fun x => (χ σ τ x).2) q ![0,1] -
        fderiv ℂ (fun x => (χ σ τ x).1) q ![0,1] * fderiv ℂ (fun x => (χ σ τ x).2) q ![1,0]) ∧
    (∀ (I : K5Chart) (w : ℂ × ℂ), ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
      (∀ μ ∈ M, let S := B.ray μ.2 μ.1
        AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 0 I.2 I.1 w) (I,Y w)) ∧
      ∀ ρ : ℝ, 0 < ρ →
      ∃ (U T V W : Set F1PhasePt) (A R : F1ZSym → F1ZSym),
        U ⊆ h2ConicTube (p9ToH2Pt (Y w)) ρ ∧
        T ⊆ h2ConicTube (p9ToH2Pt (L (Y w))) ρ ∧
        h912InverseEdgeV1 M U T V W (fun _ => f1ContactSymplect J (fun _ => 1))
          (fun _ => f1ContactSymplect L (fun _ => 1)) (fun _ => A) (fun _ => R) ∧
        ∀ t : ℂ, t ≠ 0 →
          let x := h1ChosenStraighteningAxisV1 ![w.1,w.2] t
          let y := f1ContactToPhase (Y w) t
          x ∈ W ∧ y ∈ V ∧ y ∈ D.O I I ∧
          f1ContactSymplect J (fun _ => 1) x = y ∧ f1ContactSymplect L (fun _ => 1) y = x) ∧
    ∀ p, ∀ hp : p ∈ Ω,
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let R := out.root
      let S := B.ray p 1
      ∃ r : Fin out.n → K5Chart,
        IsIndependentOperatorObjectV2 (a.label p) O ∧ OpIsLocallyStandardModuleAtV2 O 0 ∧
        h4HasOrder0SymbolLawAt O 0 ∧
        (∀ i j, O.phiOp i j = D.op (r i) (r j) (1,p) ∧ O.OOp i j ⊆ D.O (r i) (r j)) ∧
        (∀ i, R.index i = i ∧ R.X i = univ ∧ h1SymbolCone (R.V i) = O.modDom 0 i) ∧
        (∀ i s, R.standard i s = id ∧ ∀ q, (R.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
        (∀ i s (hs : s ∈ R.X i) pt (ht : pt ∈ h1SymbolCone (R.V i))
            (b : H1RootGermRepV1 O 0 (R.index i) pt),
          h1GermAngularReadV1 (R.line i) s hs pt ht (Quot.mk _ b) =
            opModPrincipal 0 b.rep.val pt.1 pt.2) ∧
        (∀ (a b : Bool) (z : ℂ × ℂ), ∃ i w,
          P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 w ∧
          (w,(1 : ℂ)) ∈ O.modDom 0 i) ∧
        (∀ i (w : ℂ × ℂ), (w,(1 : ℂ)) ∈ O.modDom 0 i →
          let σ := O.modPatch i
          let y := atlasCoord O.phiY (O.Q 0 σ.1 σ.2 w) i
          (∃ (I : K5Chart) (z : ℂ × ℂ), P1P1Same σ.1 σ.2 w I.2 I.1 z ∧
            ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ AtlasSame S.2.1 S.2.2.1 (r i,y) (I,Y z)) ∧
          ∃ (V : Set H3ModQ) (a b : ℝ) (φ : F1PhasePt → F1PhasePt)
            (A : F1ZSym → F1ZSym) (F G : OpModSec → OpModSec)
            (K : H1ChosenStraighteningPhaseInverseV1 V a b φ),
            let g := G opModGen0
            let h := fun q : H3ModQ => opModPrincipal 0 g (q 0,q 1) 1
            H1ChosenStraighteningV1 O 0 i w V a b φ A F G ∧
            Nonempty (H1ChosenStraighteningOperatorInverseV1 K A) ∧
            OpModDomLiftsInto O 0 i K.U (h1SymbolCone V) ∧ V ⊆ R.V i ∧
            opModIsAnalytic 0 (h1SymbolCone V) g ∧ opModEqOn (h1SymbolCone V) (F g) opModGen0 ∧
            AnalyticOnNhd ℂ h V ∧ (∀ q ∈ V, h q ≠ 0) ∧
            (∀ pt ∈ h1SymbolCone V, ∀ b : H1RootGermRepV1 O 0 i pt,
              opModPrincipal 0 b.rep.val pt.1 pt.2 =
                h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 (F b.rep.val) pt.1 pt.2) ∧
            (∀ pt ∈ h1SymbolCone V, ∀ c : ℂ,
              h (h1ProjectiveAngleV1 pt) *
                opModPrincipal 0 (F (opModSmul c opModGen0)) pt.1 pt.2 = c) ∧
            (∀ m d P f, f1ZIsAnalytic m K.U P → opModIsAnalytic d (h1SymbolCone V) f →
              opModEqOn (h1SymbolCone V) (F (O.modAct 0 i P f)) (opStdModAct m d (A P) (F f)) ∧
              opModEqOn (h1SymbolCone V) (G (opStdModAct m d (A P) (F f))) (O.modAct 0 i P f)) ∧
            (∀ (V' : Set H3ModQ) (a' b' : ℝ) (ψ : F1PhasePt → F1PhasePt)
              (A' : F1ZSym → F1ZSym) (K' : H1ChosenStraighteningPhaseInverseV1 V' a' b' ψ),
              IsOpen V' → IsPreconnected V' → (![w.1,w.2] : H3ModQ) ∈ V' → V' ⊆ V →
              0 < a' → 0 < b' → K'.U ⊆ O.UOp i →
              AnalyticOnNhd ℂ ψ (h3Tube V' a' b') →
              (∀ q ∈ h3Tube V' a' b', ∀ c : ℂ, c ≠ 0 →
                ψ (q.1,c • q.2) = ((ψ q).1,c • (ψ q).2)) →
              h1ChosenStraighteningLiouvilleV1 ψ (h3Tube V' a' b') →
              (∀ q ∈ h3Tube V' a' b' ∩ h3Lambda0Set, ∃ t : ℂ, t ≠ 0 ∧
                ψ q = f1ContactToPhase
                  (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (h3BaseQ q 0,h3BaseQ q 1)) i) t) →
              f1IsSheafLocalOpMap (O.UOp i) (h3Tube V' a' b') A' ψ →
              H1ChosenStraighteningOperatorInverseV1 K' A' →
              ∃ F' G', H1ChosenStraighteningV1 O 0 i w V' a' b' ψ A' F' G' ∧
                ∀ Z, IsOpen Z → Z ⊆ V' → ∀ f, opModIsAnalytic 0 (h1SymbolCone Z) f →
                  ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (F' f) pt.1 pt.2 =
                    opModPrincipal 0 (F f) pt.1 pt.2)) ∧
        (∀ i j x a b z, O.rootTrans i j x a b z =
          h4P1RootTrans (O.modPatch i) (O.modPatch j) (p1p1Coord (a,b) (O.modPatch i) z)) ∧
        ∀ i j X Y, OpModOvPair O 0 i j X Y →
          ∀ f, opModIsAnalytic 0 X f → ∀ pt ∈ Y,
            opModPrincipal 0 (O.tauMod 0 i j f) pt.1 pt.2 =
              h4P1RootTrans (O.modPatch i) (O.modPatch j) pt.1 *
                opModPrincipal 0 f (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1) pt.2

end ProjectiveTwistorEinsteinGerms.Cards
end
