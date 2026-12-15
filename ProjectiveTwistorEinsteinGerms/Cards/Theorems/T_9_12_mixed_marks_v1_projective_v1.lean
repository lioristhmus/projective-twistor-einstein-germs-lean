module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix

/-- H.1, H.4 and J.6. Read the mark throughout a mixed window with
the same pair of standard module maps. The root in the generated
coordinates is the transported original root, including its relative
square and passive factor. At every marked angle the actual leg reads
the old calibrated section in these coordinates. Only the coordinate
readings are differentiated. -/
def T_9_12_mixed_marks_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D Λ O sites)
    (s₀ : H1PassiveParameterV1 k) (z₀ : P9Pt) (a₁ : α) (r₀ : H3ModQ)
    {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F a₁ (s₀,0) r₀ B₀ U₀)
    (Ω : Set (H1PassiveParameterV1 k)) (St Rs Vt Vs : Set H3ModQ)
    (zt ht zs hs z t ρ : ℝ)
    (χ : H1PassiveParameterV1 k → H3ModQ → H3ModQ)
    (lam R : H1PassiveParameterV1 k → H3ModQ → ℂ)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (ψ ψInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (B C' : H1PassiveParameterV1 k → OpModSec → OpModSec),
    let P := H1PassiveParameterV1 k
    let Q := fun s : P => O s.1 s.2
    let site := fun s : P => (s,(0 : MPt))
    let j := F.base.rootAtlas.index a₁
    let fr := (F.base.rootAtlas.line a₁).frame
    let Z := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let q₀ := (![z₀ 2,z₀ 4] : H3ModQ)
    let x := fun u : P × H3ModQ => (site u.1,χ u.1 u.2)
    let e := fun s => (Q s).coneFrame 0
    let sky := fun u : P × H3ModQ => (Q u.1).skyFrame 0 j ((x u).2 0,(x u).2 1)
    let line := fun u => fr.line (x u) 1
    let sq := fun u => fr.relativeSquare (x u)
    let base := fun u => fr.baseFrame (x u).1
    let old := fun u : P × H3ModQ => e u.1 * sky u / line u
    let contact := fun u : P × H3ModQ => c u.1 (Z u.2)
    let m := fun s => c s z₀ * line (s,q₀) / (e s * sky (s,q₀))
    let gr := fun (v : OpModSec) (q : H3ModQ) (l : ℂ) => opModPrincipal 0 v (q 0,q 1) l
    let d := fun u : P × H3ModQ => gr (B u.1 opModGen0) u.2 1
    let b := fun u => d u * old u / contact u
    let jac := fun (s : P) (q : H3ModQ) =>
      fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
      fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0]
    let root := fun (u : P × H3ModQ) (y : ℂ) => R u.1 u.2 * fr.line (x u) ((d u)⁻¹ * y)
    let T := h3Tube Vt zt ht
    let S := h3Tube Vs zs hs
    let W := Ω ×ˢ St
    Z q₀ = z₀ → IsOpen Ω → s₀ ∈ Ω → MapsTo site Ω I.Ω →
    IsOpen St → q₀ ∈ St → St ⊆ Vt → Rs ⊆ Vs → Vs ⊆ ball r₀ I.rV →
    0 < zt → 0 < ht → 0 < zs → 0 < hs → 0 < z → 0 < t →
    Ω ⊆ ball s₀ ρ → MapsTo Z St (ball z₀ ρ) →
    AnalyticOnNhd ℂ (fun u : P × P9Pt => c u.1 u.2) (ball s₀ ρ ×ˢ ball z₀ ρ) →
    AnalyticOnNhd ℂ (fun u : P × H3ModQ => χ u.1 u.2) W →
    AnalyticOnNhd ℂ (fun u : P × H3ModQ => R u.1 u.2) W →
    (∀ u ∈ W, e u.1 ≠ 0 ∧ sky u ≠ 0 ∧ contact u ≠ 0 ∧
      R u.1 u.2 ≠ 0 ∧ (R u.1 u.2)^2 = jac u.1 u.2 ∧ lam u.1 u.2 ≠ 0) →
    (∀ s ∈ Ω, ContinuousOn (Φ s) T ∧ f1IsSheafLocalOpMap S T (ψ s) (Φ s) ∧
      (∀ y ∈ T, ∀ a : ℂ, a ≠ 0 → Φ s (y.1,a • y.2) = ((Φ s y).1,a • (Φ s y).2)) ∧
      ∀ q ∈ St, ∀ h : ℂ, h ≠ 0 →
        Φ s (![0,q 0,q 1],![h,0,0]) = (![0,χ s q 0,χ s q 1],![lam s q * h,0,0])) →
    (∀ s ∈ Ω, IsOpen (χ s '' St) ∧ χ s '' St ⊆ Rs ∧
      ∀ p ∈ h1SymbolCone St, opModPrincipal 0 (B s opModGen0) p.1 p.2 =
        (m s / R s q₀) * R s ![p.1.1,p.1.2]) →
    (∀ s ∈ Ω, ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
      (MapsTo (χ s) Y X → ∀ a r : ℝ, 0 < a → a ≤ zs → 0 < r → r ≤ hs →
        h4IsOpModSemiOn (h3Tube X a r) (h1SymbolCone X) (h1SymbolCone Y)
          h4GermStdModAct h4GermStdModAct (ψ s) (B s)) ∧
      (X ⊆ χ s '' Y → ∀ a r : ℝ, 0 < a → a ≤ z → 0 < r → r ≤ t →
        h4IsOpModSemiOn (h3Tube Y a r) (h1SymbolCone Y) (h1SymbolCone X)
          h4GermStdModAct h4GermStdModAct (ψInv s) (C' s)) ∧
      (χ s '' Y = X →
        (∀ j v, opModIsAnalytic j (h1SymbolCone X) v →
          opModEqOn (h1SymbolCone X) (C' s (B s v)) v) ∧
        ∀ j w, opModIsAnalytic j (h1SymbolCone Y) w →
          opModEqOn (h1SymbolCone Y) (B s (C' s w)) w)) →
    let unit := fun f : P × H3ModQ → ℂ =>
      AnalyticOnNhd ℂ f W ∧ AnalyticOnNhd ℂ (fun u => (f u)⁻¹) W ∧ ∀ u ∈ W, f u ≠ 0
    let jets := fun f g : P × H3ModQ → ℂ => ∀ n, ∀ u ∈ W, h5JetEq n u f g
    let oldGen := fun u => opModSmul (old u) opModGen0
    let newGen := fun u => opModSmul (contact u * b u) opModGen0
    (unit old ∧ unit contact ∧ unit sq ∧ unit base ∧ unit d ∧ unit b ∧ unit (fun u => root u 1)) ∧
    (∀ s ∈ Ω, d (s,q₀) = m s ∧ m s = contact (s,q₀) / old (s,q₀) ∧ b (s,q₀) = 1) ∧
    (∀ u ∈ W, d u * old u = contact u * b u ∧
      (d u)⁻¹ * (contact u * b u) = old u ∧
      (b u)⁻¹ * d u = contact u / old u ∧
      ((b u)⁻¹ * d u)^2 * (old u)^2 = (contact u)^2 ∧
      (d u)^2 = (m u.1 / R u.1 q₀)^2 * jac u.1 u.2 ∧
      fr.line (x u) (old u) = e u.1 * sky u ∧
      root u (contact u * b u) = R u.1 u.2 * (e u.1 * sky u) ∧
      ∀ v : ℂ, root u (d u * v) = R u.1 u.2 * fr.line (x u) v ∧
        sq u * (root u (d u * v))^2 * base u =
          jac u.1 u.2 * (sq u * (fr.line (x u) v)^2 * base u)) ∧
    (∀ s ∈ Ω, ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
      χ s '' Y = X → ∀ q ∈ Y, ∀ l : ℂ, l ≠ 0 →
        let r := χ s q
        let a := lam s q * l
        (∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
          gr (B s v) q l = d (s,q) * gr v r a) ∧
        (∀ w, opModIsAnalytic 0 (h1SymbolCone Y) w →
          gr (C' s w) r a = (d (s,q))⁻¹ * gr w q l) ∧
        gr (B s (oldGen (s,q))) q l = contact (s,q) * b (s,q) ∧
        gr (C' s (newGen (s,q))) r a = old (s,q)) ∧
    (jets d (fun u => (m u.1 / R u.1 q₀) * R u.1 u.2) ∧
     jets (fun u => gr (C' u.1 opModGen0) (χ u.1 u.2) (lam u.1 u.2)) (fun u => (d u)⁻¹) ∧
     jets (fun u => gr (B u.1 (oldGen u)) u.2 1) (fun u => contact u * b u) ∧
     jets (fun u => gr (C' u.1 (newGen u)) (χ u.1 u.2) (lam u.1 u.2)) old ∧
     jets (fun u => d u * old u) (fun u => contact u * b u) ∧
     jets (fun u => sq u * (root u (contact u * b u))^2 * base u)
       (fun u => jac u.1 u.2 * (sq u * (e u.1 * sky u)^2 * base u)) ∧
     ∀ D ⊆ W, IsOpen D →
       (∀ reading : P × H3ModQ → ℂ, (∀ u ∈ D, reading u = gr (B u.1 (oldGen u)) u.2 1) →
         ∀ n, ∀ u ∈ D, h5JetEq n u reading (fun v => contact v * b v)) ∧
       (∀ reading : P × H3ModQ → ℂ, (∀ u ∈ D, reading u = old u) →
         ∀ n, ∀ u ∈ D, h5JetEq n u reading old)) ∧
    ∀ s ∈ Ω, ∀ q ∈ St,
      let r := χ s q
      let u := (r 0,r 1)
      let iso := I.iso (site s)
      let inv := I.isoInv (site s)
      let std := F.base.rootAtlas.standard a₁ (site s)
      ∀ {κ δ α' β' : Type} [Fintype α'] [Fintype β']
        (J : IndependentOperatorTuple κ) (H : IndependentOperatorTuple δ) (ref : κ → ι)
        (f : OpPhysicalComparison κ δ) (g : OpPhysicalComparison δ κ)
        {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
        (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => J) (fun _ => (0 : MPt)) rs)
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => H) (fun _ => f.affHom.base 0) rt)
        (W₁ : κ → Set P9Pt) (W₂ : δ → Set P9Pt)
        (i : κ) (j' : δ) (v w : ℂ × ℂ)
        {n : ℕ} (R₁ R₂ : IndependentOperatorTuple (Fin n))
        (cR cS : OpPhysicalComparison (Fin n) (Fin n))
        (UR US : Fin n → Fin n → F1ZSym) (a₀ b₀ : Fin n) (P₁ P₂ : F1ZSym)
        (V' D' : Set F1PhasePt) (G G' : F1PhasePt → F1PhasePt)
        (A k' : F1ZSym → F1ZSym),
        h912LegReadingV1 (Q s) J H ref f g Cs Ct W₁ W₂ j i j' u v w R₁ R₂ cR cS UR US
          a₀ b₀ P₁ P₂ V' D' G G' A k' →
        ∀ X₀ ∈ 𝓝 r, ∀ L₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ), ∀ K₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ),
        let M := f.FMod i j' ∘ (Q s).tauMod 0 (ref i) j
        let KOp := (f.kOp i j' ∘ (Q s).phiOp (ref i) j) ∘ A
        let act := h912RechartActV1 (Q s) 0 j A
        ∃ (N : Set F1PhasePt) (X L K : Set H3ModQ) (Fv Tv : OpModSec → OpModSec),
          let Rv := Tv ∘ Fv
          let Y := St ∩ χ s ⁻¹' X
          let toStd := B s ∘ iso ∘ Rv
          let fromStd := M ∘ inv ∘ C' s
          let Xi := h1SymbolCone X
          let Xt := h1SymbolCone K
          let Yc := h1SymbolCone Y
          IsOpen N ∧ N ⊆ V' ∧ (∀ l : ℂ, l ≠ 0 → G (f1ContactToPhase (h912LegCoordV1 (Q s) j u) l) ∈ N) ∧
          IsOpen X ∧ X ⊆ X₀ ∧ IsOpen L ∧ (![v.1,v.2] : H3ModQ) ∈ L ∧ L ⊆ L₀ ∧
          IsOpen K ∧ (![w.1,w.2] : H3ModQ) ∈ K ∧ K ⊆ K₀ ∧
          IsOpen Y ∧ q ∈ Y ∧ χ s '' Y = X ∧
          J.coneFrame = (Q s).coneFrame ∧ J.coneLocSys = (Q s).coneLocSys ∧
          (∃ hF : F1ConeCoverIdx → F1QuadricPt → ℂ,
            f1IsConeLocalSystemIso (H.coneLocSys 0) ((Q s).coneLocSys 0) hF ∧
            hF ((false,false),false) f1CalibratedConePt * e s = H.coneFrame 0) ∧
          (∀ a p, opModIsAnalytic a Xi p → opModEqOn Xi (Rv (M p)) p ∧
            opModEqOn Yc (toStd (M p)) (B s (iso p)) ∧ opModEqOn Yc (toStd (M (inv p))) (B s p)) ∧
          (∀ a p, opModIsAnalytic a Xt p → opModEqOn Xt (M (Rv p)) p ∧
            opModEqOn Xt (fromStd (toStd p)) p ∧ opModEqOn Xi (C' s (toStd p)) (iso (Rv p))) ∧
          (∀ a p, opModIsAnalytic a Yc p → opModEqOn Yc (toStd (fromStd p)) p ∧
            opModEqOn Xi (Rv (fromStd p)) (inv (C' s p))) ∧
          (∀ a m' P', f1ZIsAnalytic m' N P' →
            ∀ p, opModIsAnalytic a Xi p →
              opModEqOn Yc (toStd (H.modAct 0 j' (KOp P') (M p))) (B s (iso (act P' p)))) ∧
          (∀ a m' P', f1ZIsAnalytic m' N P' →
            ∀ p, opModIsAnalytic a Xt p →
              opModEqOn Yc (toStd (H.modAct 0 j' (KOp P') p)) (B s (iso (act P' (Rv p))))) ∧
          gr (toStd (M (inv opModGen0))) q 1 = d (s,q) ∧
          ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 →
            let r' := χ s y
            let a := lam s y * l
            let p := inv (oldGen (s,y))
            opModIsAnalytic 0 Xi p ∧
            gr (std p) r' a = old (s,y) ∧
            fr.line (x (s,y)) (gr (std p) r' a) = e s * sky (s,y) ∧
            gr (toStd (M p)) y l = gr (B s (oldGen (s,y))) y l ∧
            gr (toStd (M p)) y l = contact (s,y) * b (s,y) ∧
            gr (std (inv (C' s (newGen (s,y))))) r' a = old (s,y) ∧
            gr (iso (Rv (fromStd (newGen (s,y))))) r' a = old (s,y) ∧
            ∀ v', opModIsAnalytic 0 Xi v' →
              gr (toStd (M v')) y l = d (s,y) * gr (std v') r' a

end ProjectiveTwistorEinsteinGerms.Cards
end
