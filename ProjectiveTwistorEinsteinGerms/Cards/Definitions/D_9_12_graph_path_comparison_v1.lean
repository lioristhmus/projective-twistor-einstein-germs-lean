module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_conditioned_retained_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Append one oriented step to the given path. -/
def thm912GraphSnocV1 {Z E : Type} {src tgt : E → Z} {v w : Z}
    {u : Z} : DiagramPath src tgt u v → DiagramStep src tgt v w → DiagramPath src tgt u w
  | .nil _, e => .cons e (.nil _)
  | .cons s tail, e => .cons s (thm912GraphSnocV1 tail e)

variable {k : ℕ} {Z E U J : Type} {D : ConditionedDiagramData k Z E U J} {n : ℕ}

/-- The literal first i oriented steps, including the empty prefix.
The trace can end before the end of its supplied admissible path. -/
def thm912GraphPrefixV1 (t : Thm912DiagramTraceV1 D n) :
    ∀ i, DiagramPath D.src D.tgt (t.u 0) (t.u i) :=
  Fin.induction (motive := fun i => DiagramPath D.src D.tgt (t.u 0) (t.u i))
    (.nil _) (fun i path => thm912GraphSnocV1 path (t.step i))

/-- Evaluate that prefix in the actual parameter, amplitude and point
coordinates of the supplied diagram and read the result in MPt. -/
def thm912GraphReadV1 (t : Thm912DiagramTraceV1 D n) (i : Fin (n+1))
    (y : H1PassivePointV1 k) : MPt :=
  t.read i (pathEval D y.1.1 y.1.2 (thm912GraphPrefixV1 t i) ((t.read 0).symm y.2))

/-- The readout is jointly analytic. Any representatives agreeing with
the oriented steps as joint germs at the successive actual points give
all the same finite Taylor restrictions, including mixed derivatives. -/
def Thm912GraphChartV1 (t : Thm912DiagramTraceV1 D n) (i : Fin (n+1))
    (y : H1PassivePointV1 k) : Prop :=
  AnalyticAt ℂ (thm912GraphReadV1 t i) y ∧
  ∀ (f : Fin n → H1PassivePointV1 k → MPt),
    (∀ l : Fin n, ∀ᶠ u in 𝓝 (y.1, thm912GraphReadV1 t l.castSucc y),
      f l u = t.read l.succ (stepEval D u.1.1 u.1.2 (t.step l) ((t.read l.castSucc).symm u.2))) →
    ∀ N : ℕ, h5JetEq N y (fun u => j6ePathBase (fun l x => f l (u.1,x)) i u.2)
      (thm912GraphReadV1 t i)

/-- The actual base on an entire source ball, with every finite point
jet at each point of that ball. -/
def Thm912GraphAgreesV1 (t : Thm912DiagramTraceV1 D n) (i : Fin (n+1))
    (p : H1PassiveParameterV1 k) (b : ℝ) (f : MPt → MPt) : Prop :=
  ∀ z ∈ Metric.ball (0 : MPt) b, f z = thm912GraphReadV1 t i (p,z) ∧
    ∀ N : ℕ, h5JetEq N z f (fun x => thm912GraphReadV1 t i (p,x))

/-- For each fixed finite physical diagram on the entire retained H.1
chart, the actual prefix graphs have a common neighbourhood in the
supplied point parents. The arrow, outgoing neighbourhood, retained
root and normal tests concern only the successive marked points. The
normal thresholds are chosen pointwise before the diagram. No lower
bound on those thresholds or on the operator domains is asserted.
The normalized lifts include a representative with literally the same
base map as the physical composite. -/
def Thm912GraphPathComparisonAtV1
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {V : Type} [Fintype V] {ι α γ V₀ E₀ U₀ C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E₀ v)] [∀ v, Fintype (U₀ v)] [∀ v, Fintype (C₀ v)]
    {a : GenerationInput k} {Tin R : ℝ}
    {D₀ : ∀ v, ConditionedDiagramData k (V₀ v) (E₀ v) (U₀ v) (C₀ v)}
    {L : ∀ _ : V, GenerationParam k → ℂ → ℂ}
    {G : ∀ v, GenerationParam k → ℂ → IndependentOperatorTuple (ι v)}
    {sites : ∀ _ : V, Set (H1PassivePointV1 k)}
    (F : ∀ v, H1BoundedIndependentFamilyV1 (α := α v) (β := γ v)
      a Tin R (D₀ v) (L v) (G v) (sites v)),
    let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) R
    ∀ (Λ : K → ℂ), (∀ (p : K) v, L v p.1.1 p.1.2 = Λ p) →
    let O := fun (p : K) v => G v p.1.1 p.1.2
    let C := fun (p : K) v => opToCalibratedAffine (O p v)
    ∃ (hO : ∀ (p : K) v, IsIndependentOperatorObjectV2 (Λ p) (O p v))
      (W : K → V → Set MPt),
      (∀ p v, IsOpen (W p v) ∧ 0 ∈ W p v) ∧
      (∃ root : ∀ (p : K) v, H4OriginalRootAtEndpointV1 (α := α v) (O p v) 0,
        ∀ p v, h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p.1,0) (root p v)) ∧
      ∀ (root : ∀ (p : K) v, H4OriginalRootAtEndpointV1 (α := α v) (O p v) 0),
        (∀ p v, h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p.1,0) (root p v)) →
        let B := fun p v => β (Λ p) (O p v) (root p v) (hO p v)
        let M := fun p v => Can (Λ p) (B p v).gE (B p v).hgE
        let r := fun p v => (B p v).data.ρ_O
        let Y := fun p v => W p v ∪
          {x | x ∈ (B p v).data.W_beta ∧ thm912RetainedSiteV2 (F v) p.1 x}
        let edge := fun p u v (h : CalibratedAffineHom (ι u) (ι v)) (A : FullSpinGroup.Spin) =>
          {x | j6ePathParent (C p u) (C p v) (M p u) (M p v) (r p u) (r p v) h A x}
        ∃ (δ : K → V → ℝ)
          (old : ∀ p v x, x ∈ Y p v → H4OriginalRootAtEndpointV1 (α := α v) (O p v) x),
          (∀ p v, 0 < δ p v ∧ δ p v ≤ r p v ∧
            (∀ h0 : (0 : MPt) ∈ Y p v, old p v 0 h0 = root p v) ∧
            (∀ x (hx : x ∈ Y p v), (p.1,x) ∈ (F v).pointParent ∧
              h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p.1,x) (old p v x hx)) ∧
            ∃ b > 0, Metric.ball (0 : MPt) b ⊆ W p v ∧
              MapsTo (M p v).ψ_can (Metric.ball (0 : MPt) b) (Metric.ball (0 : Point) (δ p v))) ∧
          ∀ {Z E U J : Type} [Fintype Z] [Fintype E] [Fintype U] [Fintype J]
            (D : ConditionedDiagramData k Z E U J), IsConditionedFiniteDiagram a Tin D →
          ∀ {I : Type} [Fintype I] (n : I → ℕ) (v : ∀ j, Fin (n j + 1) → V)
            (t : ∀ j, Thm912DiagramTraceV1 D (n j))
            (h : ∀ (_ : K) j (i : Fin (n j)),
              CalibratedAffineHom (ι (v j i.castSucc)) (ι (v j i.succ)))
            (A : ∀ (_ : K) j, Fin (n j) → FullSpinGroup.Spin),
            let X := fun p j => j6ePathBase (fun i => (h p j i).base)
            let Q := fun j i => (t j).read i '' D.parent ((t j).u i)
            let P := fun p j (i : Fin (n j)) =>
              edge p (v j i.castSucc) (v j i.succ) (h p j i) (A p j i)
            (∀ j, Thm912DiagramOriginV1 D K ((t j).tail 0)) →
            (∀ p j (i : Fin (n j)), IsCalibratedAffinePhysicalArrow
              (C p (v j i.castSucc)) (C p (v j i.succ)) (r p (v j i.succ))
              (M p (v j i.succ)).E_can (M p (v j i.succ)).φ_can (M p (v j i.succ)).ψ_can
              (h p j i) (A p j i)) →
            (∀ (p : K) j (i : Fin (n j)), ∀ y ∈ D.parent ((t j).u i.castSucc),
              (h p j i).base ((t j).read i.castSucc y) =
                (t j).read i.succ (stepEval D p.1.1 p.1.2 ((t j).step i) y)) →
            (∀ p j (i : Fin (n j)), P p j i ∈ 𝓝 (X p j i.castSucc 0)) →
            (∀ p j i, (X p j i 0 ∈ W p (v j i) ∨
              thm912RetainedSiteV2 (F (v j i)) p.1 (X p j i 0)) ∧
              (M p (v j i)).ψ_can (X p j i 0) ∈ Metric.ball (0 : Point) (δ p (v j i))) →
            ∃ b > 0, ∀ (p : K) j,
              (∀ q ∈ Metric.ball p.1 b, ∀ z ∈ Metric.ball (0 : MPt) b, ∀ i,
                Thm912GraphChartV1 (t j) i (q,z) ∧
                ∀ x ∈ Metric.ball (thm912GraphReadV1 (t j) i (q,z)) b,
                  x ∈ Q j i ∧ (q,x) ∈ (F (v j i)).pointParent) ∧
              (∀ i, Thm912GraphAgreesV1 (t j) i p.1 b (X p j i)) ∧
              ∃ (H : ∀ i, CalibratedAffineHom (ι (v j 0)) (ι (v j i)))
                (S : Fin (n j + 1) → FullSpinGroup.Spin),
                J6ePathComposite (fun i => C p (v j i)) (fun i => M p (v j i))
                  (fun i => r p (v j i)) (h p j) (A p j) H S ∧
                ∀ i,
                  let u := v j 0
                  let w := v j i
                  let N := M p w
                  J6ePathSquare (B p u) (B p w) (H i) (S i) ∧
                  J6eNormalizedPathLift (Λ p) (O p u) (O p w) (r p w)
                    N.E_can N.φ_can N.ψ_can (root p u) (Y p w) (old p w) (H i) (S i) ∧
                  Thm912GraphAgreesV1 (t j) i p.1 b (H i).base ∧
                  ∃ d : J6eRootedOpRef (Λ p) (O p u) (O p w) (r p w)
                      N.E_can N.φ_can N.ψ_can (root p u) (Y p w) (old p w),
                    let c := d.1.2.2.2.2.2.2.2.2
                    J6ePathLiftOf (H i) (S i) d ∧ c.affHom.base = (H i).base ∧
                    Thm912GraphAgreesV1 (t j) i p.1 b c.affHom.base

end ProjectiveTwistorEinsteinGerms.Cards
end
