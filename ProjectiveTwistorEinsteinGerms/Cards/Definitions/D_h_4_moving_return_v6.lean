module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

/-- The contact representative of the prescribed affine comparison in
one retained pair of charts. The target vertex is already pulled back by
the physical map f. The two intertwiners use the same operators, angular
root and frame values on every smaller test. -/
def H4MovingReturnSystemV6 {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (p₀ : D) (v u : H3ModQ) (ct cs : (D × MPt) → ℂ)
    (request : H3ModQ → (Set ((D × MPt) × H3ModQ) → Set ((D × MPt) × H3ModQ) →
      Set (D × MPt) → Set H3ModQ → Prop) → Prop) : Prop :=
    let p := (p₀,(0 : MPt))
    let O' := fun t => h4ReindexPointV1 (Z t) (fun x => f (t,x))
    H3VertexRealizesV5 O i a ∧ H3VertexRealizesV5 O' j b ∧
    p ∈ a.W ∧ p ∈ b.W ∧ v ∈ a.V ∧ u ∈ b.V ∧
    AnalyticAt ℂ ct p ∧ AnalyticAt ℂ cs p ∧ ct p ≠ 0 ∧ cs p ≠ 0 ∧
    ∃ (χ χInv : (D × MPt) → H3ModQ → H3ModQ) (J : (D × MPt) → H3ModQ → ℂ)
      (Φ Ψ : D → P9Pt → P9Pt) (c : D → P9Pt → ℂ),
    let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
    let w := χ p v
    let ya := fun (μ : D × MPt) (q : H3ModQ) =>
      let X := O μ.1
      let σ := X.modPatch i
      atlasCoord X.phiY (X.Q μ.2 σ.1 σ.2 (q 0,q 1)) i
    let yb := fun (μ : D × MPt) (q : H3ModQ) =>
      let X := O' μ.1
      let σ := X.modPatch j
      atlasCoord X.phiY (X.Q μ.2 σ.1 σ.2 (q 0,q 1)) j
    let y := ya p v
    let g := fun d => f1ContactSymplect (Φ d) (c d)
    let s := fun d => f1ContactSymplect (Ψ d) (fun u => (c d (Ψ d u))⁻¹)
    χ p v = u ∧
    AnalyticAt ℂ (fun x : D × P9Pt => Φ x.1 x.2) (p.1,y) ∧
    AnalyticAt ℂ (fun x : D × P9Pt => Ψ x.1 x.2) (p.1,Φ p.1 y) ∧
    AnalyticAt ℂ (fun x : D × P9Pt => c x.1 x.2) (p.1,y) ∧ c p.1 y ≠ 0 ∧
    (∀ᶠ x : D × P9Pt in 𝓝 (p.1,y), ∀ t,
      p81ContactForm (Φ x.1 x.2) (fderiv ℂ (Φ x.1) x.2 t) = c x.1 x.2 * p81ContactForm x.2 t) ∧
    (∀ᶠ x : D × P9Pt in 𝓝 (p.1,y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
    (∀ᶠ x : D × P9Pt in 𝓝 (p.1,Φ p.1 y), Φ x.1 (Ψ x.1 x.2) = x.2) ∧
    (∀ᶠ q in 𝓝 p₀, ∀ᶠ x in 𝓝 (ya (q,0) v),
      AtlasMapsTo (O q).OY (O q).phiY (Z q).OY (Z q).phiY (h q).Vsrc (h q).f
        (i,x) (j,Φ q x)) ∧
    (∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v),
      Φ r.1.1 (ya r.1 r.2) = yb r.1 (χ r.1 r.2)) ∧
    ∃ (Δ : Set D) (S₀ U₀ B A : Set F1PhasePt) (k back : D → F1ZSym → F1ZSym),
      p.1 ∈ Δ ∧ a.f p (ax v) ∈ A ∧ g p.1 (a.f p (ax v)) ∈ B ∧
      S₀ ⊆ f1ConicSector ∧ U₀ ⊆ f1ConicSector ∧
      h912InverseEdgeV1 Δ S₀ U₀ B A g s k back ∧
      H3ConicPairV5 Δ A B g s k back ∧
      (∀ d ∈ Δ, ∀ x ∈ B, g d (s d x) = x) ∧
      (∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v),
        let z := b.f r.1 (ax (χ r.1 r.2))
        ∃ l : ℂ, l ≠ 0 ∧ g r.1.1 (a.f r.1 (ax r.2)) = (z.1,l • z.2)) ∧
      request w (fun L M Ω St =>
      let φ := fun μ z => b.r μ (g μ.1 (a.f μ z))
      let ψ := fun μ z => a.r μ (s μ.1 (b.f μ z))
      let K := fun μ P => a.up μ (k μ.1 (b.down μ P))
      let H := fun μ P => b.up μ (back μ.1 (a.down μ P))
      let lam := fun μ q => (φ μ (ax q)).2 0
      let gain := fun μ q => (ct μ / cs μ / J μ v) * J μ q
      let read := fun (u : OpModSec) (q : H3ModQ) t => opModPrincipal 0 u (q 0,q 1) t
      let std := fun X Y z t ψ T => h4IsOpModSemiOn (h3Tube X z t)
        (h1SymbolCone X) (h1SymbolCone Y) h4GermStdModAct h4GermStdModAct ψ T
      ∃ (R Ss : Set H3ModQ) (z t r : ℝ)
        (F G : (D × MPt) → OpModSec → OpModSec),
        let U := h3Tube St z t
        let S := h3Tube R r r
        let left := fun μ X Y h l d e =>
          H3OriginSemilinearV6 a μ b μ Y X h l d e (g μ.1) (k μ.1) (F μ)
        let right := fun μ X Y h l d e =>
          H3OriginSemilinearV6 b μ a μ X Y d e h l (s μ.1) (back μ.1) (G μ)
        IsOpen Ω ∧ p ∈ Ω ∧ IsOpen St ∧ IsPreconnected St ∧ v ∈ St ∧
        IsOpen R ∧ IsPreconnected R ∧ IsOpen Ss ∧ w ∈ Ss ∧
        Ω ×ˢ St ⊆ L ∧ Ω ×ˢ R ⊆ M ∧
        0 < z ∧ 0 < t ∧ 0 < r ∧ U ⊆ h3Tube a.V a.z a.θ ∧ S ⊆ h3Tube b.V b.z b.θ ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × F1PhasePt => φ y.1 y.2) (Ω ×ˢ U) ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × F1PhasePt => ψ y.1 y.2) (Ω ×ˢ S) ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => χ y.1 y.2) (Ω ×ˢ St) ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (Ω ×ˢ R) ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => lam y.1 y.2) (Ω ×ˢ St) ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => J y.1 y.2) (Ω ×ˢ St) ∧
        AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => gain y.1 y.2) (Ω ×ˢ St) ∧
        h4JointModuleFamilyV1 Ω St 0 (fun μ => F μ opModGen0) ∧
        h4JointModuleFamilyV1 Ω Ss 0 (fun μ => G μ opModGen0) ∧
        (∀ C, IsOpen C → C ⊆ Ω →
          (∀ X Y, IsOpen X → X ⊆ R → IsOpen Y → Y ⊆ St →
            ((∀ μ ∈ C, MapsTo (χ μ) Y X) → ∀ d u, h4JointModuleFamilyV1 C X d u →
              h4JointModuleFamilyV1 C Y d (fun μ => F μ (u μ))) ∧
            ((∀ μ ∈ C, X ⊆ χ μ '' Y) → ∀ d u, h4JointModuleFamilyV1 C Y d u →
              h4JointModuleFamilyV1 C X d (fun μ => G μ (u μ)))) ∧
          ∀ X Y, IsOpen X → f1IsConic X → X ⊆ S → IsOpen Y → f1IsConic Y → Y ⊆ U →
            ((∀ μ ∈ C, MapsTo (φ μ) Y X) → ∀ m P, h2FamilyIsAnalytic m C X P →
              h2FamilyIsAnalytic m C Y (fun μ => K μ (P μ))) ∧
            ((∀ μ ∈ C, MapsTo (ψ μ) X Y) → ∀ m P, h2FamilyIsAnalytic m C Y P →
              h2FamilyIsAnalytic m C X (fun μ => H μ (P μ)))) ∧
        ∀ μ ∈ Ω,
          let I := χ μ '' St
          μ ∈ a.W ∧ μ ∈ b.W ∧ μ.1 ∈ Δ ∧ ct μ ≠ 0 ∧ cs μ ≠ 0 ∧
          IsOpen I ∧ IsPreconnected I ∧ χ μ v ∈ Ss ∧ Ss ⊆ I ∧ I ⊆ R ∧
          MapsTo (χInv μ) I St ∧
          (∀ x ∈ U, a.f μ x ∈ A ∧ g μ.1 (a.f μ x) = b.f μ (φ μ x)) ∧
          (∀ x ∈ S, b.f μ x ∈ B ∧ (ψ μ x ∈ U → s μ.1 (b.f μ x) = a.f μ (ψ μ x))) ∧
          f1IsSheafLocalOpMap S U (K μ) (φ μ) ∧ f1IsSheafLocalOpMap U S (H μ) (ψ μ) ∧
          (∀ X Y, IsOpen X → f1IsConic X → X ⊆ S → IsOpen Y → f1IsConic Y → Y ⊆ U →
            MapsTo (φ μ) Y X → MapsTo (ψ μ) X Y →
            (∀ m P, f1ZIsAnalytic m X P → f1ZEqOn X (H μ (K μ P)) P) ∧
            (∀ m Q, f1ZIsAnalytic m Y Q → f1ZEqOn Y (K μ (H μ Q)) Q)) ∧
          std I St r r (K μ) (F μ) ∧ std St I z t (H μ) (G μ) ∧
          (∀ d u, opModIsAnalytic d (h1SymbolCone I) u → opModEqOn (h1SymbolCone I) (G μ (F μ u)) u) ∧
          (∀ d u, opModIsAnalytic d (h1SymbolCone St) u → opModEqOn (h1SymbolCone St) (F μ (G μ u)) u) ∧
          read (F μ (opModSmul (cs μ) opModGen0)) v 1 = ct μ ∧
          read (G μ (opModSmul (ct μ) opModGen0)) (χ μ v) 1 = cs μ ∧
          (∀ q ∈ St,
            let d := gain μ q
            lam μ q ≠ 0 ∧ χInv μ (χ μ q) = q ∧ J μ q ≠ 0 ∧
            J μ q ^ 2 =
              (fderiv ℂ (fun u => χ μ u 0) q ![1,0] * fderiv ℂ (fun u => χ μ u 1) q ![0,1] -
               fderiv ℂ (fun u => χ μ u 0) q ![0,1] * fderiv ℂ (fun u => χ μ u 1) q ![1,0]) ∧
            d ≠ 0 ∧ (∀ c, ct μ = J μ v * c → d = J μ q * (c / cs μ)) ∧
            ∀ h : ℂ, h ≠ 0 →
              φ μ (![0,q 0,q 1], ![h,0,0]) = (![0,χ μ q 0,χ μ q 1], ![lam μ q * h,0,0]) ∧
              ψ μ (![0,χ μ q 0,χ μ q 1], ![lam μ q * h,0,0]) = (![0,q 0,q 1], ![h,0,0]) ∧
              read (F μ opModGen0) q h = d ∧ read (G μ opModGen0) (χ μ q) h = d⁻¹ ∧
              (∀ u, opModIsAnalytic 0 (h1SymbolCone I) u →
                read (F μ u) q h = read u (χ μ q) 1 * d) ∧
              ∀ u, opModIsAnalytic 0 (h1SymbolCone St) u →
                read (G μ u) (χ μ q) h = read u q 1 / d) ∧
          (∀ X Y, IsOpen X → X ⊆ R → IsOpen Y → Y ⊆ St →
            (χ μ '' Y = X →
              (∀ d u, opModIsAnalytic d (h1SymbolCone X) u →
                opModEqOn (h1SymbolCone X) (G μ (F μ u)) u) ∧
              ∀ d u, opModIsAnalytic d (h1SymbolCone Y) u →
                opModEqOn (h1SymbolCone Y) (F μ (G μ u)) u) ∧
            ∀ h l d e, 0 < h → h ≤ z → 0 < l → l ≤ t → 0 < d → d ≤ r → 0 < e → e ≤ r →
              (MapsTo (χ μ) Y X → std X Y d e (K μ) (F μ) ∧
                (MapsTo (φ μ) (h3Tube Y h l) (h3Tube X d e) → left μ X Y h l d e)) ∧
              (X ⊆ χ μ '' Y → std Y X h l (H μ) (G μ) ∧
                (MapsTo (ψ μ) (h3Tube X d e) (h3Tube Y h l) → right μ X Y h l d e))) ∧
          ∀ q ∈ St, ∀ X Y, IsOpen X → χ μ q ∈ X → X ⊆ R → IsOpen Y → q ∈ Y → Y ⊆ St →
            ∃ (C : Set (D × MPt)) (N P : Set H3ModQ) (u d : ℝ),
              IsOpen C ∧ μ ∈ C ∧ C ⊆ Ω ∧ IsOpen N ∧ q ∈ N ∧ N ⊆ Y ∧
              IsOpen P ∧ χ μ q ∈ P ∧ P ⊆ X ∧ 0 < u ∧ u ≤ z ∧ u ≤ t ∧ 0 < d ∧ d ≤ r ∧
              ∀ ν ∈ C, χ ν q ∈ P ∧ MapsTo (χ ν) N X ∧ P ⊆ χ ν '' Y ∧
                MapsTo (φ ν) (h3Tube N u u) (h3Tube X r r) ∧
                MapsTo (ψ ν) (h3Tube P d d) (h3Tube Y z t) ∧
                left ν X N u u r r ∧ right ν P Y z t d d)

/-- The angular and conic maps are fixed before shrinking the
two parents. The resulting chart comparison works on every test. -/
def H4MovingReturnAtV6 {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (p₀ : D) (v u : H3ModQ) (ct cs : (D × MPt) → ℂ) : Prop :=
  H4MovingReturnSystemV6 O Z f h i j a b p₀ v u ct cs (fun w works =>
    ∀ L M : Set ((D × MPt) × H3ModQ), L ∈ 𝓝 ((p₀,(0 : MPt)),v) →
      M ∈ 𝓝 ((p₀,(0 : MPt)),w) → ∃ Ω St, works L M Ω St)

/-- Record one actual open testing region, while retaining comparison
on all further tests with these very same angular and conic maps. -/
def H4MovingReturnBoxV6 {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (p₀ : D) (v u : H3ModQ) (ct cs : (D × MPt) → ℂ)
    (box : Set ((D × MPt) × H3ModQ)) : Prop :=
  H4MovingReturnSystemV6 O Z f h i j a b p₀ v u ct cs (fun w works =>
    (∀ L M : Set ((D × MPt) × H3ModQ), L ∈ 𝓝 ((p₀,(0 : MPt)),v) →
      M ∈ 𝓝 ((p₀,(0 : MPt)),w) → ∃ Ω St, works L M Ω St) ∧
    ∃ Ω St, box = Ω ×ˢ St ∧ works univ univ Ω St)

end ProjectiveTwistorEinsteinGerms.Cards

end
