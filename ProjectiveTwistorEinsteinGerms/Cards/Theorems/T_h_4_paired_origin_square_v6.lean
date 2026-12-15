module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Paired complex form of the normalized Real squares, in actual
moving frames, including two successive shrinks. Use the same forward
map and the opposite inverse corrected by the paired square unit.
No module action, inverse or Real map on the moved sky is an input.
The equation relating the two chosen square units is on the original
operator parents. Conjugating the second frame gives literal antilinear
maps in the last two equalities. -/
def T_h_4_paired_origin_square_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (O' : D → IndependentOperatorTuple κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (Δ : Set D) (A B : Set F1PhasePt) (g s : D → F1PhasePt → F1PhasePt)
    (k back : D → F1ZSym → F1ZSym) (p : D × MPt) (v : H3ModQ)
    (χ χInv : (D × MPt) → H3ModQ → H3ModQ) (J : (D × MPt) → H3ModQ → ℂ)
    (ct cs : (D × MPt) → ℂ) (L M : Set ((D × MPt) × H3ModQ)),
    let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
    let w := χ p v
    let Φ := fun μ z => b.r μ (g μ.1 (a.f μ z))
    let Ψ := fun μ z => a.r μ (s μ.1 (b.f μ z))
    let K := fun μ P => a.up μ (k μ.1 (b.down μ P))
    let H := fun μ P => b.up μ (back μ.1 (a.down μ P))
    let lam := fun μ q => (Φ μ (ax q)).2 0
    let gain := fun μ q => (ct μ / cs μ / J μ v) * J μ q
    let read := fun (u : OpModSec) (q : H3ModQ) t => opModPrincipal 0 u (q 0,q 1) t
    let std := fun X Y z t ψ T => h4IsOpModSemiOn (h3Tube X z t)
      (h1SymbolCone X) (h1SymbolCone Y) h4GermStdModAct h4GermStdModAct ψ T
    H3VertexRealizesV5 O i a → H3VertexRealizesV5 O' j b →
    H3ConicPairV5 Δ A B g s k back →
    p ∈ a.W → p ∈ b.W → p.1 ∈ Δ → v ∈ a.V → w ∈ b.V →
    a.f p (ax v) ∈ A → g p.1 (a.f p (ax v)) ∈ B →
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χ y.1 y.2) (p,v) →
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (p,w) →
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => J y.1 y.2) (p,v) →
    AnalyticAt ℂ ct p → AnalyticAt ℂ cs p → ct p ≠ 0 → cs p ≠ 0 →
    L ∈ 𝓝 (p,v) → M ∈ 𝓝 (p,w) →
    (∀ᶠ y : (D × MPt) × H3ModQ in 𝓝 (p,v),
      let μ := y.1
      let q := y.2
      let z := b.f μ (ax (χ μ q))
      χInv μ (χ μ q) = q ∧ J μ q ≠ 0 ∧
      J μ q ^ 2 =
        (fderiv ℂ (fun u => χ μ u 0) q ![1,0] * fderiv ℂ (fun u => χ μ u 1) q ![0,1] -
         fderiv ℂ (fun u => χ μ u 0) q ![0,1] * fderiv ℂ (fun u => χ μ u 1) q ![1,0]) ∧
      ∃ l : ℂ, l ≠ 0 ∧ g μ.1 (a.f μ (ax q)) = (z.1,l • z.2)) →
    ∃ (Ω : Set (D × MPt)) (St R Ss : Set H3ModQ) (z t r : ℝ)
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
      AnalyticOnNhd ℂ (fun y : (D × MPt) × F1PhasePt => Φ y.1 y.2) (Ω ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun y : (D × MPt) × F1PhasePt => Ψ y.1 y.2) (Ω ×ˢ S) ∧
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
          ((∀ μ ∈ C, MapsTo (Φ μ) Y X) → ∀ m P, h2FamilyIsAnalytic m C X P →
            h2FamilyIsAnalytic m C Y (fun μ => K μ (P μ))) ∧
          ((∀ μ ∈ C, MapsTo (Ψ μ) X Y) → ∀ m P, h2FamilyIsAnalytic m C Y P →
            h2FamilyIsAnalytic m C X (fun μ => H μ (P μ)))) ∧

      (∀ μ ∈ Ω, ∀ q ∈ St,
        ∃ (C : Set (D × MPt)) (N P : Set H3ModQ) (u d : ℝ),
          IsOpen C ∧ μ ∈ C ∧ C ⊆ Ω ∧ IsOpen N ∧ q ∈ N ∧ N ⊆ St ∧
          IsOpen P ∧ χ μ q ∈ P ∧ P ⊆ R ∧ 0 < u ∧ u ≤ z ∧ u ≤ t ∧ 0 < d ∧ d ≤ r ∧
          (∀ ν ∈ C, MapsTo (χ ν) N P ∧ P ⊆ χ ν '' St ∧
            left ν P N u u r r ∧ right ν P St z t d d) ∧
          ∀ (Za Zb : D → F1ZSym),
            f4FamilyIsAnalytic 0 Δ A Za → f4FamilyIsAnalytic 0 Δ B Zb →
            (∀ l ∈ Δ, g5IsNormalizedUnitary A (Za l) ∧ g5IsNormalizedUnitary B (Zb l) ∧
              ∀ w ∈ A, g l w ∈ B → ∀ m, k l (Zb l) m w.1 w.2 = Za l m w.1 w.2) →
            let ra := fun ν => h3OriginActionV6 a ν (Za ν.1)
            let rb := fun ν => h3OriginActionV6 b ν (Zb ν.1)
            let Jf := fun ν v => F ν (opModSecConj v)
            let Jr := fun ν v => opModSecConj (rb ν (G ν v))
            (∀ l v, h4JointModuleFamilyV1 C St l v →
              h4JointModuleFamilyV1 C P l (fun ν => rb ν (G ν (v ν))) ∧
              H4OriginModuleEquationV6 C N l (fun ν => Jf ν (Jr ν (v ν)))
                (fun ν => ra ν (v ν))) ∧
            (∀ l v, h4JointModuleFamilyV1 C R l v →
              H4OriginModuleEquationV6 C P l (fun ν => rb ν (G ν (F ν (v ν))))
                (fun ν => rb ν (v ν))) ∧
            ∀ ν ∈ C,
              (∀ l v, opModIsAnalytic l (h1SymbolCone St) v →
                opModEqOn (h1SymbolCone N) (Jf ν (Jr ν v)) (ra ν v)) ∧
              (∀ l v, opModIsAnalytic l (h1SymbolCone R) (opModSecConj v) →
                opModEqOn (opConjModDom (h1SymbolCone P))
                  (Jr ν (Jf ν v)) (opModSecConj (rb ν (opModSecConj v)))) ∧
              (∀ v, opModIsAnalytic 0 (h1SymbolCone St) v → ∀ y ∈ h1SymbolCone P,
                opModPrincipal 0 (rb ν (G ν v)) y.1 y.2 = opModPrincipal 0 (G ν v) y.1 y.2)) ∧
      ∀ μ ∈ Ω,
        let I := χ μ '' St
        μ ∈ a.W ∧ μ ∈ b.W ∧ μ.1 ∈ Δ ∧ ct μ ≠ 0 ∧ cs μ ≠ 0 ∧
        IsOpen I ∧ IsPreconnected I ∧ χ μ v ∈ Ss ∧ Ss ⊆ I ∧ I ⊆ R ∧
        MapsTo (χInv μ) I St ∧
        (∀ x ∈ U, a.f μ x ∈ A ∧ g μ.1 (a.f μ x) = b.f μ (Φ μ x)) ∧
        (∀ x ∈ S, b.f μ x ∈ B ∧ (Ψ μ x ∈ U → s μ.1 (b.f μ x) = a.f μ (Ψ μ x))) ∧
        f1IsSheafLocalOpMap S U (K μ) (Φ μ) ∧ f1IsSheafLocalOpMap U S (H μ) (Ψ μ) ∧
        (∀ X Y, IsOpen X → f1IsConic X → X ⊆ S → IsOpen Y → f1IsConic Y → Y ⊆ U →
          MapsTo (Φ μ) Y X → MapsTo (Ψ μ) X Y →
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
            Φ μ (![0,q 0,q 1], ![h,0,0]) = (![0,χ μ q 0,χ μ q 1], ![lam μ q * h,0,0]) ∧
            Ψ μ (![0,χ μ q 0,χ μ q 1], ![lam μ q * h,0,0]) = (![0,q 0,q 1], ![h,0,0]) ∧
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
              (MapsTo (Φ μ) (h3Tube Y h l) (h3Tube X d e) → left μ X Y h l d e)) ∧
            (X ⊆ χ μ '' Y → std Y X h l (H μ) (G μ) ∧
              (MapsTo (Ψ μ) (h3Tube X d e) (h3Tube Y h l) → right μ X Y h l d e))) ∧
        ∀ q ∈ St, ∀ X Y, IsOpen X → χ μ q ∈ X → X ⊆ R → IsOpen Y → q ∈ Y → Y ⊆ St →
          ∃ (C : Set (D × MPt)) (N P : Set H3ModQ) (u d : ℝ),
            IsOpen C ∧ μ ∈ C ∧ C ⊆ Ω ∧ IsOpen N ∧ q ∈ N ∧ N ⊆ Y ∧
            IsOpen P ∧ χ μ q ∈ P ∧ P ⊆ X ∧ 0 < u ∧ u ≤ z ∧ u ≤ t ∧ 0 < d ∧ d ≤ r ∧
            ∀ ν ∈ C, χ ν q ∈ P ∧ MapsTo (χ ν) N X ∧ P ⊆ χ ν '' Y ∧
              MapsTo (Φ ν) (h3Tube N u u) (h3Tube X r r) ∧
              MapsTo (Ψ ν) (h3Tube P d d) (h3Tube Y z t) ∧
              left ν X N u u r r ∧ right ν P Y z t d d

end ProjectiveTwistorEinsteinGerms.Cards

end
