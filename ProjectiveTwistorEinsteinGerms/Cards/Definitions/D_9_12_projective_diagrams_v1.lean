module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_conditioned_retained_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_graph_path_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_raw_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_retained_paths_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_supplied_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

/-! Family predicates on actual projective intersections. The fields and
quantifier order are carried over without adding generation assumptions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section

-- Source declarations from D_9_12_retained_paths_v2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

def thm912RetainedSiteV2Projective
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {G : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyV2 (α := α) (β := γ) a Tin R D L G sites)
    (p : H1PassiveParameterV1 k) (x : MPt) : Prop :=
  let Q := G p.1 p.2
  (p,x) ∈ F.pointCore ∧
    (h4EndpointCanonicalRootFactorsV1 Q x ∨
      ∀ i (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ Q.modDom x i →
        ∃ u, F.rootAtlas.index u = i ∧ (p,x) ∈ F.rootAtlas.X u ∧ q ∈ F.rootAtlas.V u)

def Thm912RetainedPathsAtV2Projective
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ (Λ : ℂ) {V : Type} [Fintype V]
    {k : V → ℕ} {ι α γ V₀ E U C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E v)] [∀ v, Fintype (U v)] [∀ v, Fintype (C₀ v)]
    {a : ∀ v, GenerationInput (k v)} {Tin R : V → ℝ}
    {D : ∀ v, ConditionedDiagramData (k v) (V₀ v) (E v) (U v) (C₀ v)}
    {L : ∀ v, GenerationParam (k v) → ℂ → ℂ}
    {G : ∀ v, GenerationParam (k v) → ℂ → IndependentOperatorTuple (ι v)}
    {sites : ∀ v, Set (H1PassivePointV1 (k v))}
    (F : ∀ v, H1BoundedIndependentFamilyV2 (α := α v) (β := γ v)
      (a v) (Tin v) (R v) (D v) (L v) (G v) (sites v))
    (p : ∀ v, H1PassiveParameterV1 (k v)),
    (∀ v, p v ∈ (a v).retained ×ˢ Metric.closedBall (0 : ℂ) (R v)) →
    (∀ v, L v (p v).1 (p v).2 = Λ) →
    let O := fun v => G v (p v).1 (p v).2
    let C := fun v => opToCalibratedAffine (O v)
    ∃ (hO : ∀ v, IsIndependentOperatorObjectV2 Λ (O v)) (W : V → Set MPt),
      (∀ v, IsOpen (W v) ∧ 0 ∈ W v) ∧
      (∃ root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) 0,
        ∀ v, h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,0) (root v)) ∧
      ∀ (root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) 0),
        (∀ v, h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,0) (root v)) →
        let B := fun v => β Λ (O v) (root v) (hO v)
        let M := fun v => Can Λ (B v).gE (B v).hgE
        let r := fun v => (B v).data.ρ_O
        let Y := fun v => W v ∪ {x | x ∈ (B v).data.W_beta ∧ thm912RetainedSiteV2Projective (F v) (p v) x}
        let edge := fun u v (h : CalibratedAffineHom (ι u) (ι v)) (A : FullSpinGroup.Spin) =>
          {x | j6ePathParent (C u) (C v) (M u) (M v) (r u) (r v) h A x}
        ∃ (δ : V → ℝ)
          (old : ∀ v x, x ∈ Y v → H4OriginalRootAtEndpointV1 (α := α v) (O v) x),
          (∀ v, 0 < δ v ∧ δ v ≤ r v ∧
            (∀ h0 : (0 : MPt) ∈ Y v, old v 0 h0 = root v) ∧
            (∀ x (hx : x ∈ Y v), (p v,x) ∈ (F v).pointParent ∧
              h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,x) (old v x hx)) ∧
            ∃ b > 0, Metric.ball (0 : MPt) b ⊆ W v ∧
              MapsTo (M v).ψ_can (Metric.ball (0 : MPt) b) (Metric.ball (0 : Point) (δ v))) ∧
          (∀ u v (h : CalibratedAffineHom (ι u) (ι v)) (A : FullSpinGroup.Spin),
            IsCalibratedAffinePhysicalArrow (C u) (C v) (r v) (M v).E_can (M v).φ_can (M v).ψ_can h A →
            ∃ b > 0, Metric.ball (0 : MPt) b ⊆ edge u v h A) ∧
          ∀ (n : ℕ) (v : Fin (n+1) → V)
            (h : ∀ i : Fin n, CalibratedAffineHom (ι (v i.castSucc)) (ι (v i.succ)))
            (A : Fin n → FullSpinGroup.Spin),
            let X := j6ePathBase (fun i => (h i).base)
            let P := fun i : Fin n => edge (v i.castSucc) (v i.succ) (h i) (A i)
            (∀ i : Fin n, IsCalibratedAffinePhysicalArrow (C (v i.castSucc)) (C (v i.succ))
              (r (v i.succ)) (M (v i.succ)).E_can (M (v i.succ)).φ_can (M (v i.succ)).ψ_can
              (h i) (A i)) →
            (∀ i : Fin n, ∃ b > 0, Metric.ball (X i.castSucc 0) b ⊆ P i) →
            (∀ i, (X i 0 ∈ W (v i) ∨ thm912RetainedSiteV2Projective (F (v i)) (p (v i)) (X i 0)) ∧
              (M (v i)).ψ_can (X i 0) ∈ Metric.ball (0 : Point) (δ (v i))) →
            ∃ (H : ∀ i : Fin (n+1), CalibratedAffineHom (ι (v 0)) (ι (v i)))
              (S : Fin (n+1) → FullSpinGroup.Spin),
              J6ePathComposite (fun i => C (v i)) (fun i => M (v i)) (fun i => r (v i)) h A H S ∧
              (∀ i, J6ePathSquare (B (v 0)) (B (v i)) (H i) (S i) ∧
                J6eNormalizedPathLift Λ (O (v 0)) (O (v i)) (r (v i))
                  (M (v i)).E_can (M (v i)).φ_can (M (v i)).ψ_can
                  (root (v 0)) (Y (v i)) (old (v i)) (H i) (S i)) ∧
              ∃ b > 0, ∀ z ∈ Metric.ball (0 : MPt) b,
                (∀ i, (∀ x ∈ Metric.ball (X i z) b, (p (v i),x) ∈ (F (v i)).pointParent) ∧
                  Metric.ball ((M (v i)).ψ_can (X i z)) b ⊆ Metric.ball (0 : Point) (δ (v i))) ∧
                (∀ i : Fin n, Metric.ball (X i.castSucc z) b ⊆ P i)

end

section

-- Source declarations from D_9_12_conditioned_retained_paths_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

def Thm912ConditionedRetainedPathsAtV1Projective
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
    (F : ∀ v, H1BoundedIndependentFamilyV2 (α := α v) (β := γ v)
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
          {x | x ∈ (B p v).data.W_beta ∧ thm912RetainedSiteV2Projective (F v) p.1 x}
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
              thm912RetainedSiteV2Projective (F (v j i)) p.1 (X p j i 0)) →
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

end

section

-- Source declarations from D_9_12_graph_path_comparison_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

variable {k : ℕ} {Z E U J : Type} {D : ConditionedDiagramData k Z E U J} {n : ℕ}

def Thm912GraphPathComparisonAtV1Projective
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {V : Type} [Fintype V] {ι α γ V₀ E₀ U₀ C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E₀ v)] [∀ v, Fintype (U₀ v)] [∀ v, Fintype (C₀ v)]
    {a : GenerationInput k} {Tin R : ℝ}
    {D₀ : ∀ v, ConditionedDiagramData k (V₀ v) (E₀ v) (U₀ v) (C₀ v)}
    {L : ∀ _ : V, GenerationParam k → ℂ → ℂ}
    {G : ∀ v, GenerationParam k → ℂ → IndependentOperatorTuple (ι v)}
    {sites : ∀ _ : V, Set (H1PassivePointV1 k)}
    (F : ∀ v, H1BoundedIndependentFamilyV2 (α := α v) (β := γ v)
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
          {x | x ∈ (B p v).data.W_beta ∧ thm912RetainedSiteV2Projective (F v) p.1 x}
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
              thm912RetainedSiteV2Projective (F (v j i)) p.1 (X p j i 0)) ∧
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

end

section

-- Source declarations from D_9_12_supplied_diagram_at_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

open scoped BigOperators Matrix

def Thm912SuppliedSkyV1Projective
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites) : Prop :=
    let P := H1PassiveParameterV1 k
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
      (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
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

def Thm912SuppliedDiagramAtV1Projective (Can : J6eCanonicalModelAssignment)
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
      ∀ (F : ∀ w, H1BoundedIndependentFamilyRelativeV2 (α := α w) (β := γ w)
          a Tin R (D₀ w) (L w) (G w) (sites w)),
        (∀ w, IsH1SeparatedAtRetainedIncidenceV1Projective (F w)) →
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

end

section

-- Source declarations from D_9_12_physical_diagram_at_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

open scoped BigOperators Matrix

def Thm912PhysicalSkyV1Projective (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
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

def Thm912PhysicalDiagramAtV1Projective (Can : J6eCanonicalModelAssignment)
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
                  (∀ v, Thm912PhysicalSkyV1Projective Can β (F v.val.1) (Nwin v.val.1) (W v.val.1)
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

end

section

-- Source declarations from D_9_12_local_diagram_at_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)

open scoped BigOperators Matrix

def Thm912LocalDiagramAtV1Projective (Can : J6eCanonicalModelAssignment)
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
                (∀ w, Thm912PhysicalSkyV1Projective Can β (F w.val.1) (Nwin w.val.1) (W w.val.1)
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

end

section

-- Source declarations from D_9_12_raw_diagram_at_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

open scoped BigOperators Matrix

def Thm912RawDiagramAtV1Projective (Can : J6eCanonicalModelAssignment)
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
                (∀ w, IsValidJ6eObjectBetaEntry Λ (Q w) (root w) Can (B w) ∧
                  ActualNonlinearMetricPullback.pullback (P w) (g w.val.1) =ᶠ[𝓝 (0 : MPt)] (B w).gE) ∧
                (∀ w, Thm912PhysicalSkyV1Projective Can β (F w.val.1) (Nwin w.val.1) (W w.val.1)
                  (p,x w) Λ (P w) (R' w) (root w) (hQ w)) ∧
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
                    ∀ σ : H1PassivePointV1 k → Fin (n j+1) → FullSpinGroup.Spin,
                      σ =ᶠ[𝓝 (p,z)] T → σ (p,z) = S ∧
                      ((∀ i a b, AnalyticAt ℂ (fun q => (A j i q).1 a b) (Y j i.castSucc (p,z)) ∧
                        AnalyticAt ℂ (fun q => (A j i q).2 a b) (Y j i.castSucc (p,z))) →
                      ∀ i a b m,
                        h5JetEq m (p,z) (fun q => (σ q i).1 a b) (fun q => (T q i).1 a b) ∧
                        h5JetEq m (p,z) (fun q => (σ q i).2 a b) (fun q => (T q i).2 a b))

end

end ProjectiveTwistorEinsteinGerms.Cards
end
