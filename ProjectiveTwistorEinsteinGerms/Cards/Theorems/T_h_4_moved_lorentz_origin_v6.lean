module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- H.4 and G.5. On the entire point parent use the jointly analytic
base of the original comparison. On each parameter fibre this is the
germ of the fine base map at zero and has the reflected inverse germ.
The two H.3 vertices lie at the point and its image. The square units
act in those original vertices. The phase pair, angular incidence,
local Jacobian root and frame coordinates are the local inputs. -/
def T_h_4_moved_lorentz_origin_v6 : Prop :=
  ∀ {h : ℕ} {ι V E U₀ C₀ α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U₀] [Fintype C₀] [Fintype α] [Fintype β]
    {a₀ : GenerationInput h} {Tin Rrad : ℝ} {D₀ : ConditionedDiagramData h V E U₀ C₀}
    {L₀ : GenerationParam h → ℂ → ℂ} {O₀ : GenerationParam h → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 h)}
    (H₀ : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a₀ Tin Rrad D₀ L₀ O₀ sites)
    (f₁ : H1PassivePointV1 h → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (K₀ Ω₀ : Set (H1PassiveParameterV1 h)) (ε : ℝ)
    {n : ℕ} (C₁ C₂ : H4FineRealChartV1 (k := h) (ι := ι) n),
    IsH4FineRealSideV1Projective H₀ f₁ K₀ H₀.param ε Ω₀ C₁ C₂ →
    IsH4FineRealSideV1Projective H₀ f₁ K₀ H₀.param ε (h4ConjParamV1 ⁻¹' Ω₀) C₂ C₁ →
    ∀ i : Fin n,
    let D := H1PassiveParameterV1 h
    let j := C₁.chartSwap i
    let O' := fun p : D => conjOpTuple (C₂.R (h4ConjParamV1 p))
    let g := fun p : D => opCompPhaseMap (O' p)
      (conjCalibratedAffineHom (C₂.J_aff (h4ConjParamV1 p))) i j
    let s := fun (p : D) (x : F1PhasePt) => g5ConjPhasePt (opCompPhaseMap
      (conjOpTuple (C₁.R p)) (conjCalibratedAffineHom (C₁.J_aff p)) j i (g5ConjPhasePt x))
    let k := fun p : D => C₁.JOp p i
    let k' := fun (p : D) (Q : F1ZSym) => f1ZConj (C₂.JOp (h4ConjParamV1 p) j (f1ZConj Q))
    let Za := fun p : D => C₁.ZOp p j
    let Zb := fun p : D => f1ZConj (C₂.ZOp (h4ConjParamV1 p) i)
    let Λ := Ω₀ ×ˢ ball (0 : MPt) C₁.ρ_base
    let f := fun μ : D × MPt => (C₁.J_aff_orig μ.1).base μ.2
    let σ := fun μ : D × MPt => (μ.1,f μ)
    let ψ := fun p : D => (conjCalibratedAffineHom (C₂.J_aff_orig (h4ConjParamV1 p))).base
    0 < C₁.ρ_base ∧ AnalyticOnNhd ℂ f Λ ∧
    (∀ p ∈ Ω₀,
      (C₁.J_aff p).base =ᶠ[𝓝 (0 : MPt)] (C₁.J_aff_orig p).base ∧
      (fun x => ψ p (f (p,x))) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun x => f (p,ψ p x)) =ᶠ[𝓝 (0 : MPt)] id) ∧
    C₂.chartSwap j = i ∧
    f4FamilyIsAnalytic 0 Ω₀ (C₁.U_sq j) Za ∧
    f4FamilyIsAnalytic 0 Ω₀ (f1ConjPhaseSet (C₂.U_sq i)) Zb ∧
    (∀ p ∈ Ω₀,
      g5IsNormalizedUnitary (C₁.U_sq j) (Za p) ∧
      g5IsNormalizedUnitary (f1ConjPhaseSet (C₂.U_sq i)) (Zb p) ∧
      f1ZEqOn (C₁.U_sq j) (k p (Zb p)) (Za p) ∧
      f1ZEqOn (f1ConjPhaseSet (C₂.U_sq i)) (k' p (Za p)) (Zb p) ∧
      (∀ m P, f1ZIsAnalytic m (C₁.U_sq j) P →
        f1ZEqOn (C₁.U_sq j) (k p (k' p P)) (g5Ad (Za p) m P)) ∧
      ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ f1ConjPhaseSet (C₂.U_sq i) →
        ∀ m P, f1ZIsAnalytic m Y P → f1ZEqOn Y (k' p (k p P)) (g5Ad (Zb p) m P)) ∧
    ∀ (a b : H3JointVertexV5 (D × MPt)) (Δ : Set D) (A B : Set F1PhasePt)
      (back : D → F1ZSym → F1ZSym) (p : D × MPt) (v : H3ModQ)
    (χ χInv : (D × MPt) → H3ModQ → H3ModQ) (J : (D × MPt) → H3ModQ → ℂ)
    (ct cs : (D × MPt) → ℂ) (L M : Set ((D × MPt) × H3ModQ)),
    let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
    let w := χ p v
    let Φ := fun μ z => b.r (σ μ) (g μ.1 (a.f μ z))
    let Ψ := fun μ z => a.r μ (s μ.1 (b.f (σ μ) z))
    let K := fun μ P => a.up μ (k μ.1 (b.down (σ μ) P))
    let H := fun μ P => b.up (σ μ) (back μ.1 (a.down μ P))
    let lam := fun μ q => (Φ μ (ax q)).2 0
    let gain := fun μ q => (ct μ / cs μ / J μ v) * J μ q
    let read := fun (u : OpModSec) (q : H3ModQ) t => opModPrincipal 0 u (q 0,q 1) t
    let std := fun X Y z t ψ T => h4IsOpModSemiOn (h3Tube X z t)
      (h1SymbolCone X) (h1SymbolCone Y) h4GermStdModAct h4GermStdModAct ψ T
    Δ ⊆ Ω₀ → A ⊆ C₁.U_sq j → B ⊆ f1ConjPhaseSet (C₂.U_sq i) →
    H3VertexRealizesV5 C₁.R j a → H3VertexRealizesV5 O' i b →
    H3ConicPairV5 Δ A B g s k back →
    p ∈ a.W → p.2 ∈ ball (0 : MPt) C₁.ρ_base → σ p ∈ b.W → p.1 ∈ Δ → v ∈ a.V → w ∈ b.V →
    a.f p (ax v) ∈ A → g p.1 (a.f p (ax v)) ∈ B →
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χ y.1 y.2) (p,v) →
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (p,w) →
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => J y.1 y.2) (p,v) →
    AnalyticAt ℂ ct p → AnalyticAt ℂ cs p → ct p ≠ 0 → cs p ≠ 0 →
    L ∈ 𝓝 (p,v) → M ∈ 𝓝 (p,w) →
    (∀ᶠ y : (D × MPt) × H3ModQ in 𝓝 (p,v),
      let μ := y.1
      let q := y.2
      let z := b.f (σ μ) (ax (χ μ q))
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
        H3OriginSemilinearV6 a μ b (σ μ) Y X h l d e (g μ.1) (k μ.1) (F μ)
      let right := fun μ X Y h l d e =>
        H3OriginSemilinearV6 b (σ μ) a μ X Y d e h l (s μ.1) (back μ.1) (G μ)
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
            let ra := fun ν => h3OriginActionV6 a ν (Za ν.1)
            let rb := fun ν => h3OriginActionV6 b (σ ν) (Zb ν.1)
            let Jf := fun ν v => F ν (opModSecConj v)
            let Jr := fun ν v => opModSecConj (rb ν (G ν v))
            (∀ ν ∈ C,
              H3OriginSemilinearV6 b (σ ν) a ν P St d d z t (s ν.1) (k' ν.1)
                (fun w => rb ν (G ν w)) ∧
              (∀ m Q, f1ZIsAnalytic m (a.f ν '' U) Q →
                f1ZEqOn (b.f (σ ν) '' h3Tube P d d) (k' ν.1 Q)
                  (g5Ad (Zb ν.1) m (back ν.1 Q))) ∧
              read (Jf ν (opModSmul (star (cs ν)) opModGen0)) v 1 = ct ν ∧
              (χ ν v ∈ P →
                opModPrincipal 0 (Jr ν (opModSmul (ct ν) opModGen0))
                  (conjAngular (χ ν v 0,χ ν v 1)) 1 = star (cs ν))) ∧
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
        μ ∈ a.W ∧ (μ ∈ Λ ∧ σ μ ∈ b.W) ∧ μ.1 ∈ Δ ∧ ct μ ≠ 0 ∧ cs μ ≠ 0 ∧
        IsOpen I ∧ IsPreconnected I ∧ χ μ v ∈ Ss ∧ Ss ⊆ I ∧ I ⊆ R ∧
        MapsTo (χInv μ) I St ∧
        (∀ x ∈ U, a.f μ x ∈ A ∧ g μ.1 (a.f μ x) = b.f (σ μ) (Φ μ x)) ∧
        (∀ x ∈ S, b.f (σ μ) x ∈ B ∧ (Ψ μ x ∈ U → s μ.1 (b.f (σ μ) x) = a.f μ (Ψ μ x))) ∧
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
