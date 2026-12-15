module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_retained_paths_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- An oriented coordinate path, indexed at its successive vertices.
At each step the unused tail loses precisely that step. One can thus
also represent a prefix of a longer specified path. The identifications
with the physical point spaces preserve the zero and the metric. -/
structure Thm912DiagramTraceV1 {k : ℕ} {Z E U C : Type}
    (D : ConditionedDiagramData k Z E U C) (n : ℕ) where
  u : Fin (n+1) → Z
  w : Z
  step : ∀ i : Fin n, DiagramStep D.src D.tgt (u i.castSucc) (u i.succ)
  tail : ∀ i, DiagramPath D.src D.tgt (u i) w
  peel : ∀ i : Fin n, tail i.castSucc = .cons (step i) (tail i.succ)
  read : ∀ i, (Fin (D.dim (u i)) → ℂ) ≃ₗᵢ[ℂ] MPt

/-- At the mark one may either test the actual path directly, or give
its entry in the conditioned list and membership in the starting domain.
Neither test asks for a neighbourhood or a radius. -/
inductive Thm912DiagramOriginV1 {k : ℕ} {Z E U C : Type}
    (D : ConditionedDiagramData k Z E U C) (K : Set (H1PassiveParameterV1 k)) :
    {u w : Z} → DiagramPath D.src D.tgt u w → Prop where
  | direct {u w : Z} {path : DiagramPath D.src D.tgt u w}
      (h : ∀ p ∈ K, PathAdmissibleOn D p.1 p.2 path 0) : Thm912DiagramOriginV1 D K path
  | specified (c : C) (h : 0 ∈ D.compDomain c) : Thm912DiagramOriginV1 D K (D.compPath c)

/-- The independent side of Theorem 9.12 on conditioned physical diagrams.
First, for all specified composites of a conditioned diagram, allow
arbitrary compact sets of starting points in their prescribed domains
and a simultaneous perturbation of parameter and starting point.

For the physical comparison take the starting point to be the mark.
Keep the entire compact chart and closed amplitude disk. Choose the
original roots and the comparison data before specifying the paths.
The supplied coordinate parents must represent the physical arrows and
lie in the actual point, normal and outgoing edge domains. The mark must
be a designated site or in the central neighbourhood. One positive
radius then works for the source and every physical prefix ball across
all parameters and all paths in the finite list. The normal test is on
the images under psi of these balls. The squares and normalized lifts
use the given beta and the same original roots at each occurrence. -/
def Thm912ConditionedRetainedPathsAtV1
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  (∀ {k : ℕ} {V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C),
    IsConditionedFiniteDiagram a Tin D →
    ∀ K : Set (GenerationParam k × ℂ), IsCompact K →
      K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin →
      ∀ Z : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℂ),
        (∀ c, IsCompact (Z c) ∧ Z c ⊆ D.compDomain c) →
        ∃ b : ℝ, 0 < b ∧ ∀ c, ∀ p ∈ K, ∀ z ∈ Z c,
          ∀ q ∈ Metric.ball p b, ∀ x ∈ Metric.ball z b,
            PathAdmissibleOn { D with parent := fun v => {y | Metric.ball y b ⊆ D.parent v} }
              q.1 q.2 (D.compPath c) x ∧
            Metric.ball (pathEval D q.1 q.2 (D.compPath c) x) b ⊆ D.parent (D.compEnd c)) ∧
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
            (∀ (p : K) j i, ∀ x ∈ Q j i, (p.1,x) ∈ (F (v j i)).pointParent ∧
              (M p (v j i)).ψ_can x ∈ Metric.ball (0 : Point) (δ p (v j i))) →
            (∀ p j (i : Fin (n j)), Q j i.castSucc ⊆ P p j i) →
            (∀ p j i, X p j i 0 ∈ W p (v j i) ∨
              thm912RetainedSiteV2 (F (v j i)) p.1 (X p j i 0)) →
            ∃ b > 0, ∀ p j,
              (∀ z ∈ Metric.ball (0 : MPt) b,
                (∀ i, ∀ x ∈ Metric.ball (X p j i z) b, x ∈ Q j i ∧
                  (p.1,x) ∈ (F (v j i)).pointParent ∧
                  (M p (v j i)).ψ_can x ∈ Metric.ball (0 : Point) (δ p (v j i))) ∧
                (∀ i : Fin (n j), Metric.ball (X p j i.castSucc z) b ⊆ P p j i)) ∧
              ∃ (H : ∀ i, CalibratedAffineHom (ι (v j 0)) (ι (v j i)))
                (S : Fin (n j + 1) → FullSpinGroup.Spin),
                J6ePathComposite (fun i => C p (v j i)) (fun i => M p (v j i))
                  (fun i => r p (v j i)) (h p j) (A p j) H S ∧
                ∀ i, J6ePathSquare (B p (v j 0)) (B p (v j i)) (H i) (S i) ∧
                  J6eNormalizedPathLift (Λ p) (O p (v j 0)) (O p (v j i)) (r p (v j i))
                    (M p (v j i)).E_can (M p (v j i)).φ_can (M p (v j i)).ψ_can
                    (root p (v j 0)) (Y p (v j i)) (old p (v j i)) (H i) (S i)

end ProjectiveTwistorEinsteinGerms.Cards
end
