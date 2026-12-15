module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1 and H.4. On the original paired angular charts, recover the
standard symbol of the original transition and its sheaf inverse. The
symbol is fixed by the original relative root and the two actual frames.
All nonzero scales are retained. Reference-normalized slit gauges and
the calibrated vector are read in the original whole family. -/
def T_9_12_original_module_symbol_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c d : α) (b : β) (σ τ : P1P1Chart)
    (Ω : Set (H1PassivePointV1 k)) (W Z : Set H3ModQ)
    (H : H912OldModuleOverlapV1Projective F c d b σ τ Ω W Z),
    let B := H1PassivePointV1 k
    let A := F.base.rootAtlas
    let i := A.index c
    let j := A.index d
    let Q := fun s : B => O s.1.1 s.1.2
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    let Y := fun p : B × H3ModQ =>
      atlasCoord (Q p.1).phiY ((Q p.1).Q p.1.2 ((Q p.1).modPatch i).1
        ((Q p.1).modPatch i).2 (p.2 0,p.2 1)) i
    let U := Ω ×ˢ W
    let S := Ω ×ˢ Z
    let r := h912OldRootV1Projective F c d
    let m := h912OldMarkV1Projective F c d σ τ
    let n := fun p : B × H3ModQ => (m (p.1,χ' p.2))⁻¹
    let T := fun s : B => (Q s).tauMod s.2 i j
    let u := fun (a' : α) (v : B → OpModSec) (t : ℂ) (p : B × H3ModQ) =>
      opModPrincipal 0 (A.standard a' p.1 (v p.1)) (p.2 0,p.2 1) t
    AnalyticOnNhd ℂ χ W → AnalyticOnNhd ℂ χ' Z →
    MapsTo χ W Z → MapsTo χ' Z W → LeftInvOn χ χ' Z →
    AnalyticOnNhd ℂ Y U →
    AnalyticOnNhd ℂ r U ∧ AnalyticOnNhd ℂ m U ∧ AnalyticOnNhd ℂ n S ∧
    (∀ p ∈ U, r p ≠ 0 ∧ m p ≠ 0 ∧
      r p ^ 2 = (Q p.1).rootSquareId i j p.1.2 σ.1 σ.2 (p.2 0,p.2 1) ∧
      (Q p.1).baseCanonFactor i j p.1.2 * (A.line c).frame.baseFrame p.1 =
        (A.line d).frame.baseFrame p.1) ∧
    (∀ p ∈ S, n p ≠ 0) ∧
    (∀ I (z : B → F1QuadricPt), (∀ s ∈ Ω, z s ∈ f1SkyConeSlitDom I) →
      let g := fun s => h1ProjectiveFlatReadV1 (A.flat s) I (z s)
      AnalyticOnNhd ℂ g Ω ∧ AnalyticOnNhd ℂ (fun s => (Q s).coneFrame s.2 * g s) Ω ∧
      ∀ s ∈ Ω, g s ≠ 0 ∧ g s = (Q s).coneLocSys s.2 I ((false,false),false) (g4ConeBridgePt I)) ∧
    ∃ Rv : B → OpModSec → OpModSec,
      (∀ s (hs : s ∈ Ω),
        h4OriginalSlitImageOnV1 A c s (H.root_i hs) Z W H.angles_i (T s) (A.standard c s ∘ T s) ∧
        h4OriginalSlitImageOnV1 A d s (H.root_j hs) W Z H.angles_j (Rv s) (A.standard d s ∘ Rv s) ∧
        (∀ l v, opModIsAnalytic l (h1SymbolCone Z) v →
          opModIsAnalytic l (h1SymbolCone W) (T s v) ∧ opModEqOn (h1SymbolCone Z) (Rv s (T s v)) v) ∧
        (∀ l w, opModIsAnalytic l (h1SymbolCone W) w →
          opModIsAnalytic l (h1SymbolCone Z) (Rv s w) ∧ opModEqOn (h1SymbolCone W) (T s (Rv s w)) w)) ∧
      (∀ v : B → OpModSec, (∀ s ∈ Ω, opModIsAnalytic 0 (h1SymbolCone Z) (v s)) →
        ∀ t a' : ℂ, t ≠ 0 → a' ≠ 0 →
        let f := u c (fun s => T s (v s)) t
        let g := fun p : B × H3ModQ => m p * u d v a' (p.1,χ p.2)
        EqOn f g U ∧ (AnalyticOnNhd ℂ (u d v a') S → ∀ p ∈ U, ∀ k, h5JetEq k p f g)) ∧
      (∀ w : B → OpModSec, (∀ s ∈ Ω, opModIsAnalytic 0 (h1SymbolCone W) (w s)) →
        ∀ t a' : ℂ, t ≠ 0 → a' ≠ 0 →
        let f := u d (fun s => Rv s (w s)) t
        let g := fun p : B × H3ModQ => n p * u c w a' (p.1,χ' p.2)
        EqOn f g S ∧ (AnalyticOnNhd ℂ (u c w a') U → ∀ p ∈ S, ∀ k, h5JetEq k p f g))

end ProjectiveTwistorEinsteinGerms.Cards
end

