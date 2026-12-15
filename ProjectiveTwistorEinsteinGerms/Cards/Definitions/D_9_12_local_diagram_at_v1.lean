module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators Matrix

/-- The original point parent contains the old and the reached marks.
The metric is read from the lifted incidence. The frame at the reached
mark is prescribed. There is no radial or Einstein hypothesis. -/
structure Thm912LocalParentV1 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (Z : Set MPt) (g : MetricField) (e : MPt ≃L[ℂ] MPt) : Prop where
  isOpen : IsOpen Z
  zero : 0 ∈ Z
  point : x ∈ Z
  connected : IsPreconnected Z
  hol : ∀ a b, IsAtlasHolOn O.OY O.phiY (Z ×ˢ Set.univ)
    (fun q : MPt × (ℂ × ℂ) => O.Q q.1 a b q.2)
  sky : ∀ y ∈ Z, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q y
  lift : ∀ y ∈ Z, Thm912LiftAndPairingAtV1 (opToCalibratedAffine O) g y
  extension : h1ProjectiveExtensionOn (opToCalibratedAffine O) Z
  analytic : ∀ y ∈ Z, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y
  symmetric : ∀ y ∈ Z, ∀ i j, g y i j = g y j i
  nondegenerate : ∀ y ∈ Z, (g y).det ≠ 0
  orthogonal :
    let J := LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap
    Jᵀ * g x * J = FixedTangent.metric
  rulings : Thm912RulingsAtV1 (opToCalibratedAffine O) x
    (LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap)

/-- Conclusions at a reached mark, including the original metric equation,
the actual inverse and the literal readings of the old module and frames. -/
def Thm912LocalReadingV1 {ι : Type} (Λ : ℂ) (O : IndependentOperatorTuple ι) (x : MPt)
    (Z : Set MPt) (g : MetricField) (e : MPt ≃L[ℂ] MPt) : Prop :=
  let P := thm912MarkInV1 x e
  let R' := thm912MarkOutV1 x e
  let Q := h4ReindexPointV1 O P
  P 0 = x ∧ R' x = 0 ∧ Function.LeftInverse R' P ∧ Function.RightInverse R' P ∧
  (∀ z, AnalyticAt ℂ P z ∧ AnalyticAt ℂ R' z) ∧
  (∀ z, HasFDerivAt P (e : MPt →L[ℂ] MPt) z) ∧
  (x = 0 → e = ContinuousLinearEquiv.refl ℂ MPt → P = id ∧ R' = id) ∧
  CalibratedAffineRecovers (opToCalibratedAffine Q) (ActualNonlinearMetricPullback.pullback P g) ∧
  (∀ y ∈ Z, ∀ i j, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y i j = Λ * g y i j) ∧
  IsIndependentOperatorObjectV2 Λ O ∧ h4HasLocalSkyModuleDataV1 O x ∧
  h4EndpointCanonicalRootFactorsV1 O x ∧ h4HasLocalSkyModuleDataV1 Q 0 ∧
  IsMarkedEinsteinGerm Λ (ActualNonlinearMetricPullback.pullback P g) ∧
  (∀ᶠ u in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 Q u) ∧
  Q.Q 0 = O.Q x ∧ Q.tau 0 = O.tau x ∧ Q.modDom 0 = O.modDom x ∧
  Q.modAct 0 = O.modAct x ∧ Q.tauMod 0 = O.tauMod x ∧ Q.coneFrame 0 = O.coneFrame x ∧
  Q.skyFrame 0 = O.skyFrame x ∧ Q.coneLocSys 0 = O.coneLocSys x

/-- All prescribed prefixes are retained on one common graph margin.
The original operator parents hold near the retained cores. At each
parameter the same vertex and reached point use a single frame. Every
choice of old roots is transported once, before reading any angle or
path. Each signed spin label is the differential in the given frames.
Analytic edge labels give jets of the actual prefix products. -/
def Thm912LocalDiagramAtV1 (Can : J6eCanonicalModelAssignment)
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
        ∀ (_ : ∀ w, ∀ s ∈ (F w).base.pointCore, ∀ᶠ r in 𝓝 s,
          ∃ W₀, r.2 ∈ W₀ ∧ Thm912OperatorParentV1 (G w r.1.1 r.1.2) W₀),
        ∀ (p : H1PassiveParameterV1 k) (Λ : ℂ),
          let Occ := {w : V × MPt // (p,w.2) ∈ sites w.1}
          let x := fun w : Occ => w.val.2
          let O := fun w : Occ => G w.val.1 p.1 p.2
          let occ := fun j z (hz : (p,z) ∈ K j) (i : Fin (n j+1)) =>
            (⟨(v j i, X j i (p,z)), mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,
              mem_iUnion.mpr ⟨rfl,⟨(p,z),hz,rfl⟩⟩⟩⟩⟩ : Occ)
          (∀ w : Occ, L w.val.1 p.1 p.2 = Λ) →
          ∀ (Z₀ : Occ → Set MPt) (g : Occ → MetricField) (e : Occ → MPt ≃L[ℂ] MPt),
            (∀ w, Thm912LocalParentV1 (O w) (x w) (Z₀ w) (g w) (e w)) →
            (∀ j z (hz : (p,z) ∈ K j) (i : Fin (n j)),
              let u := occ j z hz
              Thm912LocalStepV1 (O (u i.castSucc)) (O (u i.succ))
                (x (u i.castSucc)) (x (u i.succ)) (e (u i.castSucc)) (e (u i.succ))
                (h j i p) (A j i p)) →
            (∃ old : ∀ w : Occ, H4OriginalRootAtEndpointV1 (α := α w.val.1) (O w) (x w),
              ∀ w, h4EndpointKeepsRootAtlasV1 (F w.val.1).base.rootAtlas (p,x w) (old w)) ∧
            let P := fun w => thm912MarkInV1 (x w) (e w)
            let R' := fun w => thm912MarkOutV1 (x w) (e w)
            let Q := fun w => h4ReindexPointV1 (O w) (P w)
            (∀ w, (∃ W₀, x w ∈ W₀ ∧ Thm912OperatorParentV1 (O w) W₀) ∧
              Thm912LocalReadingV1 Λ (O w) (x w) (Z₀ w) (g w) (e w)) ∧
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
                (∀ w, IsValidJ6eObjectBetaEntry Λ (Q w) (root w) Can (B w) ∧
                  ActualNonlinearMetricPullback.pullback (P w) (g w) =ᶠ[𝓝 (0 : MPt)] (B w).gE) ∧
                (∀ w, Thm912PhysicalSkyV1 Can β (F w.val.1) (Nwin w.val.1) (W w.val.1)
                  (p,x w) Λ (P w) (R' w) (root w) (hQ w)) ∧
                ∀ j z (hz : (p,z) ∈ K j),
                  let u := occ j z hz
                  let l := fun i : Fin (n j) => thm912MarkedHomV1
                    (x (u i.castSucc)) (x (u i.succ)) (e (u i.castSucc)) (e (u i.succ)) (h j i p)
                  let T := fun q => thm912SpinPrefixV1 (fun i => A j i q)
                  ∃ (H : ∀ i : Fin (n j+1), CalibratedAffineHom (ι (v j 0)) (ι (v j i)))
                    (S : Fin (n j+1) → FullSpinGroup.Spin),
                    J6ePathComposite (fun i => C (u i)) (fun i => N (u i)) (fun i => r (u i))
                      l (fun i => A j i p) H S ∧
                    (∀ i : Fin (n j), S i.succ = A j i p * S i.castSucc ∧
                      HasFDerivAt (l i).base
                        (Matrix.toLin' (FullSpinGroup.vectorMatrix (A j i p))).toContinuousLinearMap 0) ∧
                    S = T p ∧
                    (∀ i, ((S i).1.val).det = 1 ∧ ((S i).2.val).det = 1 ∧
                      FullSpinGroup.central * S i ≠ S i ∧
                      FullSpinGroup.vectorMatrix (FullSpinGroup.central * S i) =
                        FullSpinGroup.vectorMatrix (S i)) ∧
                    (∀ i, (H i).base 0 = 0 ∧ P (u i) 0 = thm912GraphReadV1 (t j) i (p,z) ∧
                      (∀ q, P (u i) ((H i).base q) = X j i (p, P (u 0) q)) ∧
                      (∀ q, (p,P (u 0) q) ∈ Metric.ball (p,z) b →
                        P (u i) ((H i).base q) = thm912GraphReadV1 (t j) i (p,P (u 0) q)) ∧
                      J6ePathSquare (B (u 0)) (B (u i)) (H i) (S i)) ∧
                    ∀ σ : H1PassiveParameterV1 k → Fin (n j+1) → FullSpinGroup.Spin,
                      σ =ᶠ[𝓝 p] T → σ p = S ∧
                      ((∀ i a b, AnalyticAt ℂ (fun q => (A j i q).1 a b) p ∧
                        AnalyticAt ℂ (fun q => (A j i q).2 a b) p) →
                      ∀ i a b m,
                        h5JetEq m p (fun q => (σ q i).1 a b) (fun q => (T q i).1 a b) ∧
                        h5JetEq m p (fun q => (σ q i).2 a b) (fun q => (T q i).2 a b))

end ProjectiveTwistorEinsteinGerms.Cards
end
