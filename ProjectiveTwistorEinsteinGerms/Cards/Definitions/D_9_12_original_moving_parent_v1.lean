module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_graph_path_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The phase and relative root clauses of the supplied H.1 presentation
on an actual open point parent. These are imposed on the original
operators and actual chart intersections. No phase, root chart or
module of a new comparison occurs. In particular the retained root
atlas need not cover each old module domain label by label. -/
def Thm912OperatorParentV1 {ι : Type} (O : IndependentOperatorTuple ι) (W : Set MPt) : Prop :=
  IsOpen W ∧
  (∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
      (∀ i, ∀ x ∈ W, ∀ pt ∈ O.modDom x i,
        AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
        O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
        (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
        O.totalCanonCocycle i j x ab1 ab2 p =
          O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
        O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
      (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
        O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
        O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
          O.rootSquareId i k x ab1 ab2 p) ∧
      (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ W →
        (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
        AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
        O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
        O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
      (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) W ∧
        ∀ x ∈ W, O.baseCanonFactor i j x ≠ 0) ∧
      (∀ i, ∀ x ∈ W, O.baseCanonFactor i i x = 1) ∧
      (∀ i j k, ∀ x ∈ W,
        O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
  ∃ rLo rHi : ℝ, 0 < rLo ∧ rLo ≤ rHi ∧
    ∀ i j (a b : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
      AtlasInChart O.OY (O.Q x a b p) i → AtlasInChart O.OY (O.Q x a b p) j →
      rLo ≤ ‖O.rootTrans i j x a b p‖ ∧ ‖O.rootTrans i j x a b p‖ ≤ rHi

/-- An original short normal presentation as in Section 8.3, with
its own domain for the calibrated affine operations. It is independent
of later choices of canonical models and comparison refinements. -/
structure Thm912OriginalMarkV1 {ι : Type} (Λ : ℂ) (O : IndependentOperatorTuple ι) (x : MPt) where
  g : MetricField
  hN : MetricField
  r : ℝ
  E : Point → Matrix Index Index ℂ
  phi : Point → Point
  psi : Point → Point
  calibrated : j6eCalPullbackAdm Λ (opToCalibratedAffine O) g hN r E phi psi
  inside : psi x ∈ Metric.ball (0 : Point) r
  inverse : phi (psi x) = x

/-- Tangent frame in the original coordinates, before any spin change. -/
def thm912OriginalFrameV1 {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (M : Thm912OriginalMarkV1 Λ O x) : Matrix Index Index ℂ :=
  ActualNonlinearMetricPullback.jacobian M.phi (M.psi x) * M.E (M.psi x)

/-- A genuine coordinate change and its inverse at the indicated point. -/
def thm912MarkInV1 (x : MPt) (e : MPt ≃L[ℂ] MPt) (z : MPt) : MPt := x + e z

def thm912MarkOutV1 (x : MPt) (e : MPt ≃L[ℂ] MPt) (y : MPt) : MPt := e.symm (y - x)

/-- Read the very same original slit germ after reindexing the base.
All auxiliary indices, sections, angular and flat frames are retained. -/
def Thm912ReindexedRootV1 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (F : MPt → MPt) (old : H4OriginalRootAtEndpointV1 (α := α) O (F 0))
    (new : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O F) 0) : Prop :=
  let C := old.atlas
  let R := new.atlas
  new.keep = old.keep ∧ R.index = C.index ∧ R.X = C.X ∧ R.V = C.V ∧
    R.standard = C.standard ∧ R.flat = C.flat ∧
    (∀ a, (R.line a).frame.line = (C.line a).frame.line ∧
      (R.line a).frame.relativeSquare = (C.line a).frame.relativeSquare ∧
      (R.line a).frame.baseFrame = (C.line a).frame.baseFrame) ∧
    ∀ (a : α) (hx : (0 : MPt) ∈ R.X a) (hy : (0 : MPt) ∈ C.X a)
      (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
      (Lp : OpModDomLiftsInto O (F 0) (R.index a) U W)
      (L : OpModDomLiftsInto O (F 0) (C.index a) U W)
      (I : F1ConeCoverIdx) (z : F1QuadricPt)
      (hW : h1RootOpMarkV1 I z ∈ W)
      (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone (R.V a))
      (hq : h1RootOpMarkV1 I z ∈ h1SymbolCone (C.V a))
      (v : H1SymbolSection W),
      h1GermSlitReadV1 (R.line a)
        0 hx (R.flat 0) I z hp (Quot.mk _ ⟨U,W,Lp,hW,v⟩) =
      h1GermSlitReadV1 (C.line a)
        0 hy (C.flat 0) I z hq (Quot.mk _ ⟨U,W,L,hW,v⟩)

end ProjectiveTwistorEinsteinGerms.Cards
end
