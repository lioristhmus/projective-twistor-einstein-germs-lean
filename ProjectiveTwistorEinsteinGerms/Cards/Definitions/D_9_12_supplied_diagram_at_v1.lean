module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_spin_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- All original directions, their root labels, and a joint contact parent
for every closed star of one finite cover of this same separated incidence. -/
def Thm912SuppliedSkyV1
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites) : Prop :=
    let P := H1PassiveParameterV1 k
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
      (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2
        (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
      (w : ↥S → Z),
      F.base.pointCore ⊆ H.P_sky ∧ IsCompact (Set.range w) ∧
          (∀ (u : ↥S) (i : ι) (y : P9Pt),
            let B := O u.val.1.1.1 u.val.1.1.2
            AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
            ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y)) ∧
          (∀ u : ↥S,
            let B := O u.val.1.1.1 u.val.1.1.2
            ∃ (i : ι) (v : H3ModQ) (c : α),
              let σ := B.modPatch i
              P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) ∧
              (u.val.1,v) ∈ F.base.labelledCore i ∧ F.base.rootAtlas.index c = i ∧
              (u.val.1,v) ∈ F.base.rootCore c ∧
              ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val =
                (u.val.1.1,atlasCoord B.phiY (B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)) ∧
      ∃ (n : ℕ) (T : Fin n → Set Z) (tag : Fin n → ι),
        Set.range w ⊆ ⋃ a, T a ∧
        ∀ a, IsOpen (T a) ∧ IsCompact (h4ClosedStar T a) ∧
          h4ClosedStar T a ⊆ H.chart (tag a) ∧
          ∃ (i : ι) (G : Set (P × P9Pt)) (ref : P → P9Pt → Z),
            IsOpen G ∧
            (∀ y ∈ h4ClosedStar T a, ∃ hy : y ∈ H.chart i,
              (H.coord i ⟨y,hy⟩).val.val ∈ G) ∧
            (∀ z : ↥(H.cap i), ref z.val.val.1 z.val.val.2 = ((H.coord i).symm z).val) ∧
            ∀ b, (closure (T a) ∩ closure (T b)).Nonempty →
              ∃ (U : Set (P × P9Pt)) (native : P → P9Pt → Z)
                (B : H4S3OriginalReadOnRelativeOpenV1 G ref U native),
                IsOpen U ∧
                (∀ y ∈ h4ClosedStar T a, ∃ hy : y ∈ H.chart (tag b),
                  (H.coord (tag b) ⟨y,hy⟩).val.val ∈ U) ∧
                (∀ z : ↥(H.chart (tag b)),
                  let c := (H.coord (tag b) z).val.val
                  native c.1 c.2 = z.val) ∧
                B.toRef = (fun p v => (O p.1 p.2).phiY (tag b) i v) ∧
                B.fromRef = (fun p v => (O p.1 p.2).phiY i (tag b) v) ∧
                B.toFactor = (fun p v => (O p.1 p.2).cY (tag b) i v)

/-- H.4 for a prescribed finite diagram. The supplied original
point cores are indexed by the *actual* joint images of the given
compact sets of starts. The occurrence type at a parameter p is
the set of all vertex-point pairs reached there. Repeated visits to
the same pair use the same rooted comparison. The radius below only
controls perturbations of the coordinate graphs. No comparison
depends on the image lying in an auxiliary ball about zero.

The original operator-parent laws and both sky actions are read
in the original charts. Two further inputs are explicit here. The
field M.calibrated supplies admissible pullbacks in those charts.
The last clause of Thm912OriginalStepV1 supplies initialized spin
transport along the actual image segment. Neither is inferred here
from the coordinate diagram or the bounded H.1 record alone. -/
def Thm912SuppliedDiagramAtV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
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
      (A : ∀ j, Fin (n j) → H1PassiveParameterV1 k → FullSpinGroup.Spin),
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
      ∀ (F : ∀ w, H1BoundedIndependentFamilyRelativeV1 (α := α w) (β := γ w)
          a Tin R (D₀ w) (L w) (G w) (sites w)),
        (∀ w, IsH1SeparatedAtRetainedIncidenceV1 (F w)) →
        (∀ w, Thm912SuppliedSkyV1 (F w)) ∧
        (∀ j, ∀ y ∈ K j, ∀ i, Y j i y ∈ (F (v j i)).base.pointCore ∧
          X j i y = thm912GraphReadV1 (t j) i y) ∧
        ∃ b : ℝ, 0 < b ∧
        (∀ j, ∀ y ∈ K j, ∀ u ∈ Metric.ball y b, ∀ i,
          u.1 ∈ Ω ∧ Thm912GraphChartV1 (t j) i u ∧
          X j i u = thm912GraphReadV1 (t j) i u ∧
          (∀ N : ℕ, h5JetEq N u (X j i) (thm912GraphReadV1 (t j) i)) ∧
          ∀ z ∈ Metric.ball (X j i u) b, z ∈ (t j).read i '' D.parent ((t j).u i) ∧
            (u.1,z) ∈ (F (v j i)).skyParent) ∧
        ∀ (p : H1PassiveParameterV1 k) (Λ : ℂ),
          let Occ := {w : V × MPt // (p,w.2) ∈ sites w.1}
          let x := fun w : Occ => w.val.2
          let O := fun w : Occ => G w.val.1 p.1 p.2
          let occ := fun j z (hz : (p,z) ∈ K j) (i : Fin (n j+1)) =>
            (⟨(v j i, X j i (p,z)), mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,
              mem_iUnion.mpr ⟨rfl,⟨(p,z),hz,rfl⟩⟩⟩⟩⟩ : Occ)
          (∀ w : Occ, L w.val.1 p.1 p.2 = Λ) →
          (∀ w, ∃ W, Thm912OperatorParentV1 (O w) W ∧ x w ∈ W) →
          ∀ (M : ∀ w, Thm912OriginalMarkV1 Λ (O w) (x w)),
            (∀ j z (hz : (p,z) ∈ K j) (i : Fin (n j)),
              Thm912OriginalStepV1 (M (occ j z hz i.castSucc)) (M (occ j z hz i.succ))
                (h j i p) (A j i p)) →
            (∃ old : ∀ v : Occ, H4OriginalRootAtEndpointV1 (α := α v.val.1) (O v) (x v),
              ∀ v : Occ, h4EndpointKeepsRootAtlasV1 (F v.val.1).base.rootAtlas (p,x v) (old v)) ∧
            ∃ e : Occ → MPt ≃L[ℂ] MPt,
              let P := fun v => thm912MarkInV1 (x v) (e v)
              let Q := fun v => h4ReindexPointV1 (O v) (P v)
              (∀ v, (e v : MPt →L[ℂ] MPt) =
                  (Matrix.toLin' (thm912OriginalFrameV1 (M v))).toContinuousLinearMap ∧
                P v 0 = x v ∧ (x v = 0 → P v = id) ∧
                CalibratedAffineRecovers (opToCalibratedAffine (Q v))
                  (ActualNonlinearMetricPullback.pullback (P v) (M v).g)) ∧
              ∃ hQ : ∀ v, IsIndependentOperatorObjectV2 Λ (Q v),
              ∀ (old : ∀ v : Occ, H4OriginalRootAtEndpointV1 (α := α v.val.1) (O v) (x v)),
                ∃ root : ∀ v : Occ, H4OriginalRootAtEndpointV1 (α := α v.val.1) (Q v) 0,
                  (∀ v, (x v = 0 → HEq (old v) (root v)) ∧
                    ∃ o : H4OriginalRootAtEndpointV1 (α := α v.val.1) (O v) (P v 0),
                      HEq (old v) o ∧ Thm912ReindexedRootV1 (P v) o (root v)) ∧
                  let B := fun v => β Λ (Q v) (root v) (hQ v)
                  let N := fun v => Can Λ (B v).gE (B v).hgE
                  let r := fun v => (B v).data.ρ_O
                  let C := fun v => opToCalibratedAffine (Q v)
                  (∀ v, IsValidJ6eObjectBetaEntry Λ (Q v) (root v) Can (B v) ∧
                    ActualNonlinearMetricPullback.pullback (P v) (M v).g =ᶠ[𝓝 (0 : MPt)] (B v).gE) ∧
                  ∀ j z (hz : (p,z) ∈ K j),
                    let u := occ j z hz
                    let l := fun i : Fin (n j) => thm912MarkedHomV1
                      (x (u i.castSucc)) (x (u i.succ)) (e (u i.castSucc)) (e (u i.succ)) (h j i p)
                    ∃ (R : Fin (n j) → FullSpinGroup.Spin)
                      (H : ∀ i : Fin (n j+1), CalibratedAffineHom (ι (v j 0)) (ι (v j i)))
                      (S : Fin (n j+1) → FullSpinGroup.Spin),
                      J6ePathComposite (fun i => C (u i)) (fun i => N (u i)) (fun i => r (u i))
                        l (fun i => R i * A j i p) H S ∧
                      (∀ i : Fin (n j),
                        let T := M (u i.succ)
                        let d := (M (u i.castSucc)).psi (x (u i.castSucc))
                        let a := T.psi ((h j i p).base 0)
                        let c := T.psi (x (u i.succ))
                        IsDoubleShift T.hN T.r T.E a (FullSpinGroup.vectorAction (A j i p) d) c (R i) ∧
                        S i.succ = R i * A j i p * S i.castSucc ∧
                        IsArrowComposite T.hN T.r T.E a (A j i p) d (S i.castSucc) c (S i.succ)) ∧
                      ∀ i, (H i).base 0 = 0 ∧ P (u i) 0 = thm912GraphReadV1 (t j) i (p,z) ∧
                        (∀ q, P (u i) ((H i).base q) = X j i (p, P (u 0) q)) ∧
                        (∀ q, (p,P (u 0) q) ∈ Metric.ball (p,z) b →
                          P (u i) ((H i).base q) = thm912GraphReadV1 (t j) i (p,P (u 0) q)) ∧
                        J6ePathSquare (B (u 0)) (B (u i)) (H i) (S i)

end ProjectiveTwistorEinsteinGerms.Cards
end
