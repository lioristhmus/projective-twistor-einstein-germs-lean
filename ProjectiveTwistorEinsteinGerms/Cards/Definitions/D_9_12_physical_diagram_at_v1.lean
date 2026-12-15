module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_supplied_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_short_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- A physical step on the given short representatives. Its radial image
stays in the target chart. No transport along this image is supplied. -/
def Thm912PhysicalStepV1 {ι κ : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} (x y : MPt)
    (M : Thm912ShortChartV1 Λ O) (N : Thm912ShortChartV1 Λ Q)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) : Prop :=
  let C := opToCalibratedAffine O
  let D := opToCalibratedAffine Q
  let G := fun z => N.psi (h.base (M.phi z))
  let b := M.psi x
  h.base x = y ∧
  IsCalibratedAffinePhysicalArrow C D N.r N.E N.phi N.psi h A ∧
  IsPhysicalSpinIsometry M.hN N.hN N.r N.E G A ∧
  (∃ W : Set MPt, IsOpen W ∧ x ∈ W ∧ ∀ u ∈ W,
    AnalyticAt ℂ h.base u ∧ N.phi (N.psi (h.base u)) = h.base u ∧
    h4c2c_affineSkyMapAt C D h u ∧
    ∀ a b z, ∃ a' b' z', AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv
      (D.Q (h.base u) a b z) (C.Q u a' b' z')) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ G ((t : ℂ) • b) ∧
    G ((t : ℂ) • b) ∈ Metric.ball (0 : Point) N.r)

/-- At each angle choose a retained old label and a window of the
fixed finite family. The actual three comparisons are read in this
window at the very root and marking used by the paths. -/
def Thm912PhysicalSkyV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ) a Tin R D L O sites)
    (N : α → ℕ) (W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι)
    (s : H1PassivePointV1 k) (Λ : ℂ) (P R' : MPt → MPt)
    (root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 (O s.1.1 s.1.2) P) 0)
    (hQ : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 (O s.1.1 s.1.2) P)) : Prop :=
  s ∈ F.base.pointCore ∧
  ∀ a b z, ∃ (i : ι) (c : α) (q : H3ModQ) (j : Fin (N c)),
    let w := W c j
    let p := thm912PackPointV1 s
    let J := fun y => w.S (p,y)
    let τ := fun y => w.T w.patch.1 w.patch.2 w.i ((s.1,(J y).1),(J y).2)
    F.base.rootAtlas.index c = i ∧ (s,q) ∈ F.base.labelledCore i ∧
    (s,q) ∈ F.base.rootCore c ∧ (s,q) ∈ thm912WindowDomainV1 w ∧ w.i = i ∧
    (O s.1.1 s.1.2).modPatch i = w.patch ∧ P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) ∧
    Thm912QuantizedAtV1 Can β L O w s q ∧
    Thm912BetaInWindowV1 Can β Λ (O s.1.1 s.1.2) P R' root hQ w.patch w.i w.e J
      (w.phi p) (fun y => w.m (p,y)) τ (thm912WindowRayV1 w s q)

/-- The given physical diagram on its original short charts. The
finite quantized covers precede the choices of parameter, root and
path. Each reached vertex-point pair uses one marking with a specified
analytic inverse. The physical input concerns the original operator
parent, chart, arrow and sky only. The common radius controls the
original graph images. The path squares and the transverse readings
use the same chosen comparison. Gluing the operator and module
comparisons over overlaps is a separate assertion. -/
def Thm912PhysicalDiagramAtV1 (Can : J6eCanonicalModelAssignment)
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
        ∃ (Nwin : ∀ w, α w → ℕ)
          (W : ∀ w c, Fin (Nwin w c) → Thm912QuantizedWindowV1 k (ι w)),
        (∀ w, Thm912QuantizedBetaCoverV1 Can β (F w) (Nwin w) (W w)) ∧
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
          ∀ (M : ∀ w, Thm912ShortChartV1 Λ (O w)),
            (∀ w, x w ∈ (M w).phi '' Metric.ball (0 : MPt) (M w).r) →
            (∀ j z (hz : (p,z) ∈ K j) (i : Fin (n j)),
              Thm912PhysicalStepV1 (x (occ j z hz i.castSucc)) (x (occ j z hz i.succ))
                (M (occ j z hz i.castSucc)) (M (occ j z hz i.succ))
                (h j i p) (A j i p)) →
            (∃ old : ∀ v : Occ, H4OriginalRootAtEndpointV1 (α := α v.val.1) (O v) (x v),
              ∀ v : Occ, h4EndpointKeepsRootAtlasV1 (F v.val.1).base.rootAtlas (p,x v) (old v)) ∧
            ∃ e : Occ → MPt ≃L[ℂ] MPt,
              let P := fun v => thm912MarkInV1 (x v) (e v)
              let R' := fun v => thm912MarkOutV1 (x v) (e v)
              let Q := fun v => h4ReindexPointV1 (O v) (P v)
              (∀ v, (e v : MPt →L[ℂ] MPt) =
                  (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian (M v).phi ((M v).psi (x v)) *
                    (M v).E ((M v).psi (x v)))).toContinuousLinearMap ∧
                P v 0 = x v ∧ R' v (x v) = 0 ∧
                Function.LeftInverse (R' v) (P v) ∧ Function.RightInverse (R' v) (P v) ∧
                (∀ z, AnalyticAt ℂ (P v) z ∧ AnalyticAt ℂ (R' v) z) ∧
                (x v = 0 → P v = id ∧ R' v = id) ∧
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
                  (∀ v, Thm912PhysicalSkyV1 Can β (F v.val.1) (Nwin v.val.1) (W v.val.1)
                    (p,x v) Λ (P v) (R' v) (root v) (hQ v)) ∧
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
