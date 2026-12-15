module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6. The original physical quantizer and the old
local inverse are tested on their three coordinate images. Keep the
same pointed transverse squares, both of the original slit frames and
the same module inverse on every smaller angular domain. In any pair
of moving standard charts containing the indicated incidences, derive
the nonzero mark, joint transport in both directions and the actual
framed equation on the generator and on every jointly analytic input,
including all mixed jets. This is the transported presentation with
unit one. No choice of a lift of an opposite arrow is used. -/
def T_9_12_physical_arrow_final_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites'}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    {N' : α' → ℕ} {W' : ∀ d, Fin (N' d) → Thm912QuantizedWindowV1 k ι'},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    Thm912QuantizedBetaCoverV1Projective Can β F' N' W' →
    ∀ (s : H1PassivePointV1 k) (c : α) (d : α') (q r : H3ModQ)
      (h : H1PassiveParameterV1 k → CalibratedAffineHom ι' ι)
      (A : H1PassivePointV1 k → FullSpinGroup.Spin)
      (K : H1PassiveParameterV1 k → ι' → ι → F1ZSym → F1ZSym)
      (g : H1PassiveParameterV1 k → MPt → MPt)
      (χ : H1PassivePointV1 k × H3ModQ → H3ModQ)
      (B B' : Set (H1PassivePointV1 k)) (S T : Set F1PhasePt),
    let P := H1PassiveParameterV1 k
    let X := H1PassivePointV1 k
    let e := fun t : X => (t.1,g t.1 t.2)
    let b := fun t : X => (t.1,(h t.1).base t.2)
    let Q := fun p : P => O p.1 p.2
    let Q' := fun p : P => O' p.1 p.2
    let i := F.base.rootAtlas.index c
    let j := F'.base.rootAtlas.index d
    let σ := (Q s.1).modPatch i
    let τ := (Q' s.1).modPatch j
    let Y := fun (t : X) (z : H3ModQ) => atlasCoord (Q t.1).phiY
      ((Q t.1).Q t.2 σ.1 σ.2 (z 0,z 1)) i
    let Y' := fun (t : X) (z : H3ModQ) => atlasCoord (Q' t.1).phiY
      ((Q' t.1).Q t.2 τ.1 τ.2 (z 0,z 1)) j
    let Φ := fun p y => atlasCoord (Q' p).phiY ((h p).fInv (i,y)) j
    let Ψ := fun p y => atlasCoord (Q p).phiY ((h p).f (j,y)) i
    let m := fun p y => ((h p).unit j i (Φ p y))⁻¹
    let f := fun p => opCompPhaseMap (Q' p) (h p) j i
    let φ := fun p => K p j i
    let Ω := Prod.fst '' B
    ∀ (P₁ P₂ R₂ : X → MPt → MPt)
      (Uop : X → ι' → ι' → ι → ι → F1ZSym)
      (tr₀ : X → ι' → ι → OpModSec → OpModSec),
    let O₁ := fun t => h4ReindexPointV1 (Q' (e t).1) (P₁ t)
    let O₂ := fun t : X => h4ReindexPointV1 (Q t.1) (P₂ t)
    let h' := fun t : X => ({
      affHom := { h t.1 with base := R₂ t ∘ (h t.1).base ∘ P₁ t }
      spin := A (e t)
      kOp := K t.1
      TOp := Uop t
      FMod := tr₀ t } : OpPhysicalComparison ι' ι)
    let x := fun t => (h' t).affHom.base 0
    let Src := fun t => Σ rs : MPt → ι' → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O₁ t) (fun _ => (0 : MPt)) rs
    let Tgt := fun t => Σ rt : MPt → ι → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₂ t) (fun _ => x t) rt
    ∀ (cs : ∀ t, t ∈ B → Src t) (ct : ∀ t, t ∈ B → Tgt t),
    (∀ t ∈ B, P₁ t 0 = (e t).2 ∧ P₂ t 0 = t.2 ∧ R₂ t t.2 = 0) →
    (∀ t (ht : t ∈ B), ∃ ρ E₀ ϕ ξ,
      IsRootedOpPhysicalComparisonV1 (O₁ t) (O₂ t) ρ E₀ ϕ ξ (h' t)
        (cs t ht).2 (ct t ht).2) →
    (s,q) ∈ F.base.rootCore c → (e s,r) ∈ F'.base.rootCore d →
    IsOpen B → IsOpen B' → s ∈ B → MapsTo e B B' →
    LeftInvOn b e B → LeftInvOn e b B' →
    AnalyticOnNhd ℂ e B → AnalyticOnNhd ℂ b B' →
    χ (s,q) = r → AnalyticAt ℂ χ (s,q) →
    (∀ᶠ t : X × H3ModQ in 𝓝 (s,q), Φ t.1.1 (Y t.1 t.2) = Y' (e t.1) (χ t)) →
    IsOpen S → f1IsConic S → S ⊆ f1ConicSector →
    IsOpen T → f1IsConic T → T ⊆ f1ConicSector → f1ContactToPhase (Y s q) 1 ∈ T →
    (∀ p ∈ Ω, S ⊆ (Q' p).UOp j ∧ T ⊆ opCompDtgt (Q' p) (Q p) (h p) j i ∧
      MapsTo (f p) T S) →
    (∀ p ∈ Ω, ∀ z ∈ T,
      let y := f1PhaseToContact z
      ∃ (H : Set P) (δ : ℝ),
        IsOpen H ∧ p ∈ H ∧ H ⊆ Ω ∧ 0 < δ ∧
        AnalyticOnNhd ℂ (fun u : P × P9Pt => Φ u.1 u.2) (H ×ˢ Metric.ball y δ) ∧
        AnalyticOnNhd ℂ (fun u : P × P9Pt => Ψ u.1 u.2) (H ×ˢ Metric.ball (Φ p y) δ) ∧
        AnalyticOnNhd ℂ (fun u : P × P9Pt => m u.1 u.2) (H ×ˢ Metric.ball y δ) ∧
        m p y ≠ 0 ∧
        (∀ ν ∈ H, ∀ v ∈ Metric.ball y δ, ∀ l : P9Pt,
          p81ContactForm (Φ ν v) (fderiv ℂ (Φ ν) v l) = m ν v * p81ContactForm v l) ∧
        (∀ᶠ u : P × P9Pt in 𝓝 (p,y), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
        (∀ᶠ u : P × P9Pt in 𝓝 (p,Φ p y), Φ u.1 (Ψ u.1 u.2) = u.2)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω T (fun p => φ p (f1ZCoordY l))) →
    (∀ t ∈ B, (∃ Λ, IsIndependentOperatorObjectV2 Λ (O₁ t) ∧
      IsIndependentOperatorObjectV2 Λ (O₂ t)) ∧ h4HasLocalSkyModuleDataV1 (O₂ t) (x t)) →
    (∀ t (ht : t ∈ B),
      let As := F'.base.rootAtlas
      let At := F.base.rootAtlas
      let Cs := (cs t ht).2
      let Ct := (ct t ht).2
      let z := χ (t,q)
      e t ∈ As.X d → z ∈ As.V d → t ∈ At.X c → q ∈ At.V c →
      (Cs.index d = j ∧ ((0 : MPt) ∈ Cs.X d ↔ e t ∈ As.X d) ∧ Cs.V d = As.V d ∧
        Cs.standard d 0 = As.standard d (e t) ∧
        (Cs.line d).frame.line (0,z) = (As.line d).frame.line (e t,z)) ∧
      (Ct.index c = i ∧ (x t ∈ Ct.X c ↔ t ∈ At.X c) ∧ Ct.V c = At.V c ∧
        Ct.standard c (x t) = At.standard c t ∧
        (Ct.line c).frame.line (x t,q) = (At.line c).frame.line (t,q))) →
    ∀ (Rop : P → F1ZSym → F1ZSym) (V₀ : Set F1PhasePt),
    let z₀ := f1ContactToPhase (Y s q) 1
    let gop := fun p => f1ContactSymplect (Ψ p) ((h p).unit j i)
    IsOpen V₀ → f1IsConic V₀ → V₀ ⊆ S → f s.1 z₀ ∈ V₀ →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω V₀ (fun p => Rop p (f1ZCoordY l))) →
    (∀ p ∈ Ω, f1IsSheafLocalOpMap T V₀ (Rop p) (gop p)) →
    (∀ p ∈ Ω, ∀ X Y Z : Set F1PhasePt,
      IsOpen X → f1IsConic X → X ⊆ S →
      IsOpen Y → f1IsConic Y → Y ⊆ T →
      IsOpen Z → f1IsConic Z → Z ⊆ V₀ → Z ⊆ X →
      MapsTo (f p) Y X → MapsTo (gop p) Z Y →
      ∀ l D, f1ZIsAnalytic l X D → f1ZEqOn Z (Rop p (φ p D)) D) →
    (∀ p ∈ Ω, ∀ Y Z I : Set F1PhasePt,
      IsOpen Y → f1IsConic Y → Y ⊆ T →
      IsOpen Z → f1IsConic Z → Z ⊆ V₀ →
      IsOpen I → f1IsConic I → I ⊆ Y →
      MapsTo (gop p) Z Y → MapsTo (f p) I Z →
      ∀ l D, f1ZIsAnalytic l Y D → f1ZEqOn I (φ p (Rop p D)) D) →
    ∃ (B₀ : Set X) (U₀ V₁ W₀ : Set F1PhasePt),
      IsOpen B₀ ∧ s ∈ B₀ ∧ B₀ ⊆ B ∧ U₀ ⊆ T ∧ V₁ ⊆ V₀ ∧ z₀ ∈ W₀ ∧
      (∀ a : ℂ, a ≠ 0 → (z₀.1,a • z₀.2) ∈ W₀) ∧
      h912InverseEdgeV1 B₀ S U₀ V₁ W₀ (fun t => f t.1) (fun t => gop t.1)
        (fun t => φ t.1) (fun t => Rop t.1) ∧
    ∃ (Cs : ∀ t, Src t) (Ct : ∀ t, Tgt t),
    (∀ t (ht : t ∈ B), Cs t = cs t ht ∧ Ct t = ct t ht ∧ x t = 0 ∧
      P₂ t (x t) = t.2 ∧ (h' t).spin = A (e t) ∧
      opCompDtgt (O₁ t) (O₂ t) (h' t).affHom j i =
        opCompDtgt (Q' t.1) (Q t.1) (h t.1) j i ∧
      opCompPhaseMap (O₁ t) (h' t).affHom j i = f t.1 ∧ (h' t).kOp j i = φ t.1) ∧
    h912ForwardEdgeV1 Ω S T f φ ∧
    (∃ (u : Fin (N c)) (v : Fin (N' d)),
      (s,q) ∈ thm912WindowDomainV1 (W c u) ∧ (e s,r) ∈ thm912WindowDomainV1 (W' d v)) ∧
    ∀ (u : Fin (N c)) (v : Fin (N' d)),
    let w := W c u
    let w' := W' d v
    let p := @thm912PackPointV1 k
    let p' := fun t => p (e t)
    let G := fun t => thm912WindowPhaseV1 w (p t)
    let G' := fun t => thm912WindowPhaseV1 w' (p' t)
    let R₁ := fun t => thm912WindowPhaseInvV1 w (p t)
    let R₃ := fun t => thm912WindowPhaseInvV1 w' (p' t)
    let F₀ := fun t : X => f t.1
    let K₀ := fun t : X => φ t.1
    let k₁ := fun t => w.kInv (p t)
    let k₂ := fun t => w'.kInv (p' t)
    let A₂ := fun t => w'.kQ (p' t)
    (s,q) ∈ thm912WindowDomainV1 w → (e s,r) ∈ thm912WindowDomainV1 w' →
    w.i = i ∧ w'.i = j ∧ w.patch = σ ∧ w'.patch = τ ∧
    ∃ (Δ : Set X) (I J M Z Z' : Set F1PhasePt),
      IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ B ∧ MapsTo e Δ B' ∧
      (∀ t ∈ Δ, t.1 ∈ Ω ∧ p t ∈ w.inner ∧ p' t ∈ w'.inner ∧ b (e t) = t) ∧
      IsOpen I ∧ f1IsConic I ∧ f1ContactToPhase (Y s q) 1 ∈ I ∧ I ⊆ M ∧
      M ⊆ T ∧ M ⊆ w.inv ∧ J ⊆ w'.inv ∧ Z ⊆ w.rev ∧ Z' ⊆ w'.rev ∧
      (∀ t ∈ Δ, ∀ z ∈ I, G t z ∈ Z ∧ F₀ t z ∈ J ∧ G' t (F₀ t z) ∈ Z' ∧
        h912RechartPhaseV1 R₁ F₀ G' t (G t z) = G' t (F₀ t z)) ∧
      (fun t => opCompPhaseMap (O₁ t) (h' t).affHom w'.i w.i) = F₀ ∧
      (fun t => (h' t).kOp w'.i w.i) = K₀ ∧
      h912RechartedEdgeV1 Δ (S ∩ w'.tgt) J M Z Z' R₁
        (fun t => opCompPhaseMap (O₁ t) (h' t).affHom w'.i w.i) G' R₃ k₁
        (fun t => (h' t).kOp w'.i w.i) A₂ k₂ ∧
      ∃ (Γ : Set X) (Vq : Set H3ModQ),
        IsOpen Γ ∧ s ∈ Γ ∧ Γ ⊆ Δ ∧ IsOpen Vq ∧ q ∈ Vq ∧
        AnalyticOnNhd ℂ χ (Γ ×ˢ Vq) ∧
        (∀ t ∈ Γ, ∀ z ∈ Vq,
          let z' := χ (t,z)
          (t,z) ∈ thm912WindowDomainV1 w ∧ (e t,z') ∈ thm912WindowDomainV1 w' ∧
          thm912WindowRayV1 w t z = Y t z ∧ thm912WindowRayV1 w' (e t) z' = Y' (e t) z' ∧
          Thm912QuantizedAtV1 Can β L O w t z ∧ Thm912QuantizedAtV1 Can β L' O' w' (e t) z' ∧
          ∀ a : ℂ, a ≠ 0 →
            let a' := (h t.1).unit j i (Y' (e t) z') * a
            let x := f1ContactToPhase (Y t z) a
            let x' := f1ContactToPhase (Y' (e t) z') a'
            a' ≠ 0 ∧ x ∈ I ∧ x' ∈ J ∧ F₀ t x = x' ∧
            x ∈ opCompDtgt (Q' t.1) (Q t.1) (h t.1) j i ∧ x' ∈ (Q' t.1).UOp j ∧
            ((z 0,z 1),a) ∈ (Q t.1).modDom t.2 i ∧
            ((z' 0,z' 1),a') ∈ (Q' t.1).modDom (e t).2 j ∧
            G t x ∈ Z ∧ G' t x' ∈ Z' ∧
            h912RechartPhaseV1 R₁ F₀ G' t (G t x) = G' t x') ∧
        (∀ t ∈ Γ, ∀ z ∈ Vq,
          t ∈ F.base.rootAtlas.X c ∧ z ∈ F.base.rootAtlas.V c ∧
          e t ∈ F'.base.rootAtlas.X d ∧ χ (t,z) ∈ F'.base.rootAtlas.V d) ∧
        -- Use the old labels, identified above with w.i and w'.i.
        let κ := fun t => (h' t).kOp j i
        let A₁ := fun t => w.kQ (p t)
        let tr := fun t => tr₀ t j i
        let a₁ := fun t => h912RechartActV1 (O₂ t) (x t) i (A₁ t)
        let a₂ := fun t => h912RechartActV1 (O₁ t) 0 j (A₂ t)
        let K' := h912RechartOpV1 k₁ κ A₂
        let f₁ : OpModSec → OpModSec := id
        let f₂ : OpModSec → OpModSec := id
        ∃ (Λ : Set X) (V : Set H3ModQ) (H : Set (X × H3ModQ)) (η : X × H3ModQ → H3ModQ),
          let χt := fun t z => χ (t,z)
          let ηt := fun t z => η (t,z)
          let Equation := fun (B : Set X) (Y : Set H3ModQ) (l : ℤ) (v u : X → OpModSec) =>
            (∀ t ∈ B, opModEqOn (h1SymbolCone Y) (v t) (u t)) ∧
            h4JointModuleFamilyV1 B Y l v ∧ h4JointModuleFamilyV1 B Y l u ∧
            ∀ (a : ℤ) (n : ℕ) (z : X × H3ModPt), z ∈ B ×ˢ h3ConeDom Y →
              h5JetEq n z (fun y => v y.1 a (y.2.1 0,y.2.1 1) y.2.2)
                (fun y => u y.1 a (y.2.1 0,y.2.1 1) y.2.2)
          IsOpen Λ ∧ s ∈ Λ ∧ Λ ⊆ Γ ∧ IsOpen V ∧ q ∈ V ∧ V ⊆ Vq ∧
          IsOpen H ∧ (s,χ (s,q)) ∈ H ∧ AnalyticOnNhd ℂ η H ∧
          AnalyticOnNhd ℂ χ (Λ ×ˢ V) ∧
          (∀ t ∈ Λ, ∀ z ∈ V, (t,χ (t,z)) ∈ H ∧ η (t,χ (t,z)) = z) ∧
          (∀ u ∈ H, χ (u.1,η u) = u.2) ∧
          ∃ inv : X → OpModSec → OpModSec,
          (∀ t ∈ Λ,
            (∃ ρ E₀ ϕ ξ, IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine (O₁ t)) (opToCalibratedAffine (O₂ t))
              ρ E₀ ϕ ξ (h' t).affHom (h' t).spin) ∧
            (∃ m, f1IsConeLocalSystemIso ((O₂ t).coneLocSys (x t)) ((O₁ t).coneLocSys 0) m ∧
              m ((false,false),false) f1CalibratedConePt * (O₁ t).coneFrame 0 =
                (O₂ t).coneFrame (x t)) ∧
            (∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := (h' t).affHom) (k := (h' t).kOp) (Cs t).2 (Ct t).2),
              (∀ a b z, ∃ R ∈ cover, ∃ u : ℂ × ℂ,
                P1P1Same a b z ((O₂ t).modPatch R.P.j).1 ((O₂ t).modPatch R.P.j).2 u ∧
                (![u.1,u.2] : H3ModQ) ∈ R.window) ∧
              ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R (h' t).FMod ∧
                h4GluedSliceWindowSlitMarkComparisonV1 R (fun l m => f₁ ∘ (h' t).FMod l m ∘ f₂)) ∧
            let Rv := inv t
            ∀ Y, IsOpen Y → Y ⊆ V →
              let W := χt t '' Y
              let Ws := h1SymbolCone W
              let Wt := h1SymbolCone Y
              IsOpen W ∧ MapsTo (ηt t) W Y ∧
              OpCompModBiPair (O₁ t) (O₂ t) (h' t).affHom j i Ws Wt ∧
              h912RechartedModuleV1 (O₁ t) 0 j (A₂ t) J Z' Ws ∧
              h912RechartedModuleV1 (O₂ t) (x t) i (A₁ t) I Z Wt ∧
              h4IsOpModSemiOn Z' Ws Wt (a₂ t) (a₁ t) (K' t) (tr t) ∧
              (∀ l v, opModIsAnalytic l Ws v →
                opModEqOn Ws (Rv (tr t v)) v ∧
                opModEqOn Wt (f₁ (tr t v)) (a₁ t f1ZOne (tr t (f₂ v))) ∧
                ∀ m B, f1ZIsAnalytic m Z' B →
                  f1ZIsAnalytic m Z (K' t B) ∧
                  opModEqOn Wt (tr t (a₂ t B v))
                    ((O₂ t).modAct (x t) i (κ t (A₂ t B)) (tr t v))) ∧
              ∀ l v, opModIsAnalytic l Wt v →
                opModIsAnalytic l Ws (Rv v) ∧ opModEqOn Wt (tr t (Rv v)) v ∧
                ∀ m B, f1ZIsAnalytic m Z' B →
                  opModEqOn Ws (Rv (a₁ t (K' t B) v)) (a₂ t B (Rv v))) ∧
          ∀ {si sj : X} {qi qj : H3ModQ} {Bi Bj : Set X}
            (It : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
            (Js : Thm912MovingModuleChartV1Projective F' d sj qj Bj w'.tgt),
            s ∈ It.Ω → e s ∈ Js.Ω → q ∈ Metric.ball qi It.rV → r ∈ Metric.ball qj Js.rV →
            let Lf := fun t v => It.iso t (tr t (Js.isoInv (e t) v))
            let Lb := fun t v => Js.iso (e t) (inv t (It.isoInv t v))
            let right := fun t v => It.iso t (a₁ t f1ZOne (tr t (f₂ (Js.isoInv (e t) v))))
            let y' := fun (t : X) (z : H3ModQ) => atlasCoord (Q' t.1).phiY
              ((Q' t.1).Q t.2 ((Q' t.1).modPatch j).1 ((Q' t.1).modPatch j).2 (z 0,z 1)) j
            let unit := fun t => (h' t).affHom.unit j i (y' (e t) (χt t q))
            let es := fun t => (Q' (e t).1).coneFrame (e t).2
            let et := fun t : X => (Q t.1).coneFrame t.2
            let ls := fun t => (F'.base.rootAtlas.line d).frame.line (e t,χt t q) 1
            let lt := fun t => (F.base.rootAtlas.line c).frame.line (t,q) 1
            let ks := fun t => (Q' (e t).1).skyFrame (e t).2 j (χt t q 0,χt t q 1)
            let kt := fun t : X => (Q t.1).skyFrame t.2 i (q 0,q 1)
            let mark := fun t => (et t / es t * ((unit t)⁻¹ * kt t / ks t)) * ls t / lt t
            ∃ (Ω' : Set X) (St Z₀ Ss : Set H3ModQ),
              IsOpen Ω' ∧ s ∈ Ω' ∧ Ω' ⊆ Λ ∧ Ω' ⊆ B₀ ∧ Ω' ⊆ It.Ω ∧ MapsTo e Ω' Js.Ω ∧
              IsOpen St ∧ IsPreconnected St ∧ q ∈ St ∧ St ⊆ V ∧ St ⊆ Metric.ball qi It.rV ∧
              IsOpen Z₀ ∧ Z₀ ⊆ Metric.ball qj Js.rV ∧ IsOpen Ss ∧ χt s q ∈ Ss ∧
              AnalyticOnNhd ℂ mark Ω' ∧
              (∀ t ∈ Ω', mark t ≠ 0 ∧ opModPrincipal 0 (Lf t opModGen0) (q 0,q 1) 1 = mark t) ∧
              (∀ t ∈ Ω',
                let D := χt t '' St
                IsOpen D ∧ IsPreconnected D ∧ χt t q ∈ D ∧ D ⊆ Z₀ ∧ Ss ⊆ D ∧
                MapsTo (ηt t) D St ∧
                (∀ l v, opModIsAnalytic l (h1SymbolCone D) v →
                  opModIsAnalytic l (h1SymbolCone St) (Lf t v) ∧
                  opModEqOn (h1SymbolCone D) (Lb t (Lf t v)) v) ∧
                ∀ l w, opModIsAnalytic l (h1SymbolCone St) w →
                  opModIsAnalytic l (h1SymbolCone D) (Lb t w) ∧
                  opModEqOn (h1SymbolCone St) (Lf t (Lb t w)) w) ∧
              Equation Ω' St 0 (fun t => Lf t opModGen0) (fun t => right t opModGen0) ∧
              h4JointModuleFamilyV1 Ω' Ss 0 (fun t => Lb t opModGen0) ∧
              ∀ D : Set X, IsOpen D → D ⊆ Ω' →
                (∀ l v, h4JointModuleFamilyV1 D Z₀ l v →
                  (∀ t ∈ D, opModIsAnalytic l (h1SymbolCone (χt t '' St)) (v t)) ∧
                  Equation D St l (fun t => Lf t (v t)) (fun t => right t (v t))) ∧
                (∀ l w, h4JointModuleFamilyV1 D St l w →
                  h4JointModuleFamilyV1 D Ss l (fun t => Lb t (w t)))

end ProjectiveTwistorEinsteinGerms.Cards
end
