module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- For the actual holomorphic presentation of H.1, use the coordinate
of the old frame in the *same* straightening as the transition. The new
root line is measured at the same cone mark. The transport of the flat
line, both corrected module maps and their jets use the same scalar.
The last conclusion tracks arbitrary changes of the common local units. -/
def T_h_3_calibrated_anchor_v5 : Prop :=
  ∀ {E D ι α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (S : Set E) (O : D → IndependentOperatorTuple ι) (p : E → D × MPt)
    (o : α) (Z : α → Set F1QuadricPt) (q : α → F1QuadricPt → H3ModQ)
    (lab : α → ι) (N : α → H3JointVertexV5 (D × MPt)) (A : E → α → H3FibreWindowV5)
    (Q : E → α → α → F1QuadricPt → OpModSec → OpModSec) (J : E → α → α → H3ModQ → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let Y := fun s => O (p s).1
    let x := fun s => (p s).2
    let rep := fun s i j => (A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back opModGen0))
    let sym := fun s i j z => opModPrincipal 0 (rep s i j) (q i z 0,q i z 1) 1
    let c := fun s i j z => h3FibreRatioV5 (Y s) (x s) (lab i) (lab j) (A s i) (A s j)
      (J s i j) (q i z)
    let solves := fun s (b : α → ℂ) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, b i * c s i j z = b j
    IsOpen S →
    (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ i, ContinuousOn (q i) (U i)) →
    (∀ s ∈ S, let Y := Y s
      IsHoloAtlas 5 Y.UY Y.OY Y.phiY ∧
      IsSkyChartCompatible Y.OY Y.phiY (Y.Q (x s)) ∧
      f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
        (opClassicalSymbolMap Y.phiY Y.cY) ∧
      (∀ m n, f1IsSheafLocalOpMap (Y.UOp n) (Y.OOp m n) (Y.phiOp m n)
        (f1ContactSymplect (Y.phiY m n) (Y.cY m n))) ∧
      (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
        AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) ∧
      (∀ m n l (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
        AtlasInChart Y.OY d n → AtlasInChart Y.OY d l →
        f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.O3Op m n l) ∧
      OpIsLocallyStandardModuleAtV2 Y (x s) ∧
      (∀ i, H3FibreWindowFitsV5 O (p s) (lab i) (N i) (A s i) ∧ ∀ z ∈ U i, q i z ∈ (A s i).V) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j,
        h3FibreMoveV5 Y (lab i) (lab j) (q i z) = q j z ∧
        H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) (Q s i j z) (J s i j)) ∧
      ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
        opModPrincipal 0 (Q s i j z (Q s j k z opModGen0)) (q i z 0,q i z 1) 1 = J s i k (q i z)) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S) →
    let Loc := fun i (B : Set E) V =>
      ∀ d v, h4JointModuleFamilyV1 B V d v →
        h4JointModuleFamilyV1 B V d (fun s => (A s i).read (v s)) ∧
        h4JointModuleFamilyV1 B V d (fun s => (A s i).back (v s))
    (∀ i j, ∀ z ∈ U i ∩ U j, ∀ s ∈ S,
      ∃ (B : Set E) (X W : Set H3ModQ), s ∈ B ∧ q i z ∈ X ∧ Loc i B X ∧
        h4JointModuleFamilyV1 B W 0 (fun t => (A t j).back opModGen0) ∧
        ∀ d v, h4JointModuleFamilyV1 B W d v →
          h4JointModuleFamilyV1 B X d (fun t => (Y t).tauMod (x t) (lab i) (lab j) (v t))) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => sym s i j z) S) ∧
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
    let I : F1ConeCoverIdx := ((false,false),false)
    let z₀ := f1CalibratedConePt
    let pt := h1RootOpMarkV1 I z₀
    let q₀ := h1ProjectiveAngleV1 pt
    let g₁ := fun s => (Y s).coneLocSys (x s)
    let X₁ := fun s => (Y s).coneFrame (x s)
    ∀ (V : Set H3ModQ)
      (C : H1SlitProjectiveGermLineV1 Y x (lab o) S V (fun s => (A s o).read))
      (C' : H1RelativeProjectiveFrameV1 S V)
      (g₂ : E → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) (X₂ : E → ℂ),
      z₀ ∈ U o → q o z₀ = q₀ → pt ∈ h1SymbolCone V → q₀ ∈ V →
      g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
      AnalyticOnNhd ℂ X₁ S → AnalyticOnNhd ℂ X₂ S →
      (∀ s ∈ S, X₁ s ≠ 0 ∧ X₂ s ≠ 0) →
      let u := fun s => C.frame.line (s,q₀) 1
      let v := fun s => C'.line (s,q₀) 1
      let f := fun s => X₁ s / u s
      let g := fun s => X₂ s / v s
      AnalyticOnNhd ℂ f S ∧ AnalyticOnNhd ℂ g S ∧
      ∃ (b : E → α → ℂ) (H : E → F1ConeCoverIdx → F1QuadricPt → ℂ),
        let R := fun s i w => opModSmul (b s i) ((A s i).read w)
        let R' := fun s i w => opModSmul (b s i)⁻¹ ((A s i).back w)
        g4IsRelConeLocalSystemIso S g₂ g₁ H ∧
        g4PreservesWholeFrame S (fun _ => I) (fun _ => z₀) X₂ X₁ H ∧
        (∀ H', g4IsRelConeLocalSystemIso S g₂ g₁ H' →
          g4PreservesWholeFrame S (fun _ => I) (fun _ => z₀) X₂ X₁ H' →
          ∀ s ∈ S, ∀ k, ∀ z ∈ f1SkyConeSlitDom k, H' s k z = H s k z) ∧
        (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
        (∀ s (hs : s ∈ S), b s o * f s = g s ∧
          b s o * v s = H s I z₀ * u s ∧
          (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
          (∀ t, solves s t → t o * f s = g s → t = b s) ∧
          (∀ hp : pt ∈ h1SymbolCone V,
            (∃! ξ, h1GermAngularReadV1 C s hs pt hp ξ = X₁ s) ∧
            ∀ ξ : H1RootGermRepV1 (Y s) (x s) (lab o) pt, ξ.W ⊆ h1SymbolCone V →
              C'.line (s,q₀) (opModPrincipal 0 (R s o ξ.rep.val) pt.1 pt.2) =
                H s I z₀ * h1GermAngularReadV1 C s hs pt hp (Quot.mk _ ξ) ∧
              (h1GermAngularReadV1 C s hs pt hp (Quot.mk _ ξ) = X₁ s →
                C'.line (s,q₀) (opModPrincipal 0 (R s o ξ.rep.val) pt.1 pt.2) = X₂ s)) ∧
          (∀ a t : α → ℂ, (∀ i, a i ≠ 0) →
            (∀ i j, ∀ z ∈ U i ∩ U j, t i * (a i * c s i j z / a j) = t j) →
            t o * (a o * f s) = g s →
            ∀ i w, opModSmul (t i) (opModSmul (a i) ((A s i).read w)) = R s i w) ∧
          ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
            H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
            let u := q i z
            let w := h3FibreMoveV5 (Y s) (lab i) (lab j) u
            ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
              ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                let Wi := h1SymbolCone X
                let Wj := h1SymbolCone W
                OpModOvPair (Y s) (x s) (lab i) (lab j) Wj Wi ∧
                OpModOvPair (Y s) (x s) (lab j) (lab i) Wi Wj ∧
                (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                ∀ d v, opModIsAnalytic d Wj v →
                  opModEqOn Wi
                    (opModSmul (b s i) ((A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back v))))
                    (Q' (opModSmul (b s j) v))) ∧
        ∀ i (B : Set E) W, IsOpen B → B ⊆ S → IsOpen W →
          (∀ s ∈ B, W ⊆ (A s i).V) →
          (∀ s ∈ B, ∀ d w, opModIsAnalytic d (h1SymbolCone W) w →
            opModIsAnalytic d (h1SymbolCone W) (R s i w) ∧
            opModIsAnalytic d (h1SymbolCone W) (R' s i w) ∧
            opModEqOn (h1SymbolCone W) (R' s i (R s i w)) w ∧
            opModEqOn (h1SymbolCone W) (R s i (R' s i w)) w) ∧
          (Loc i B W → ∀ d w, h4JointModuleFamilyV1 B W d w →
            let coeff := fun (v : E → OpModSec) r (z : E × H3ModPt) =>
              opModToH3Form d (v z.1) r z.2.1 z.2.2
            let X := fun s => R s i (w s)
            let Y' := fun s => R' s i (w s)
            h4JointModuleFamilyV1 B W d X ∧ h4JointModuleFamilyV1 B W d Y' ∧
            ∀ r n, ∀ z ∈ B ×ˢ h3ConeDom W,
              h5JetEq n z (coeff (fun s => R' s i (X s)) r) (coeff w r) ∧
              h5JetEq n z (coeff (fun s => R s i (Y' s)) r) (coeff w r))

end ProjectiveTwistorEinsteinGerms.Cards
end
