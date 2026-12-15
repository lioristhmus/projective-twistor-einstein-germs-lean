module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6. Read the supplied operator comparison from the
rooted arrow at moving points. Its angular inverse is irrelevant here.
The reverse operator is the supplied local inverse of this very K,
without identifying it with a lift of the opposite physical arrow.
Three coordinate images each way suffice. Keep the indicated ray,
obtain both joint phase maps and the Liouville identity, and transport
arbitrary symbol families even after adding the moving point. -/
def T_9_12_physical_arrow_inverse_v1 : Prop :=
  ∀ {k : ℕ} {ι ι' α α' : Type} [Fintype α] [Fintype α']
    (Q : H1PassiveParameterV1 k → IndependentOperatorTuple ι)
    (Q' : H1PassiveParameterV1 k → IndependentOperatorTuple ι')
    (i : ι) (j : ι') (s : H1PassivePointV1 k) (z₀ : F1PhasePt)
    (h : H1PassiveParameterV1 k → CalibratedAffineHom ι' ι)
    (K : H1PassiveParameterV1 k → ι' → ι → F1ZSym → F1ZSym)
    (R : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (B : Set (H1PassivePointV1 k)) (S T V₀ : Set F1PhasePt),
    let P := H1PassiveParameterV1 k
    let X := H1PassivePointV1 k
    let Ω := Prod.fst '' B
    let Φ := fun p y => atlasCoord (Q' p).phiY ((h p).fInv (i,y)) j
    let Ψ := fun p y => atlasCoord (Q p).phiY ((h p).f (j,y)) i
    let d := fun p => (h p).unit j i
    let m := fun p y => (d p (Φ p y))⁻¹
    let f := fun p => opCompPhaseMap (Q' p) (h p) j i
    let g := fun p => f1ContactSymplect (Ψ p) (d p)
    let φ := fun p => K p j i
    ∀ (P₁ P₂ R₂ : X → MPt → MPt) (A₀ : X → FullSpinGroup.Spin)
      (Uop : X → ι' → ι' → ι → ι → F1ZSym)
      (tr₀ : X → ι' → ι → OpModSec → OpModSec),
    let O₁ := fun t : X => h4ReindexPointV1 (Q' t.1) (P₁ t)
    let O₂ := fun t : X => h4ReindexPointV1 (Q t.1) (P₂ t)
    let h' := fun t : X => ({
      affHom := { h t.1 with base := R₂ t ∘ (h t.1).base ∘ P₁ t }
      spin := A₀ t
      kOp := K t.1
      TOp := Uop t
      FMod := tr₀ t } : OpPhysicalComparison ι' ι)
    let Src := fun t => Σ rs : MPt → ι' → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O₁ t) (fun _ => (0 : MPt)) rs
    let Tgt := fun t => Σ rt : MPt → ι → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₂ t)
        (fun _ => (h' t).affHom.base 0) rt
    ∀ (cs : ∀ t, t ∈ B → Src t) (ct : ∀ t, t ∈ B → Tgt t),
    (∀ t (ht : t ∈ B), ∃ ρ E₀ ϕ ξ,
      IsRootedOpPhysicalComparisonV1 (O₁ t) (O₂ t) ρ E₀ ϕ ξ (h' t)
        (cs t ht).2 (ct t ht).2) →
    IsOpen B → s ∈ B →
    IsOpen S → f1IsConic S → S ⊆ f1ConicSector →
    IsOpen T → f1IsConic T → T ⊆ f1ConicSector → z₀ ∈ T →
    IsOpen V₀ → f1IsConic V₀ → V₀ ⊆ S → f s.1 z₀ ∈ V₀ →
    (∀ p ∈ Ω, S ⊆ (Q' p).UOp j ∧ T ⊆ opCompDtgt (Q' p) (Q p) (h p) j i) →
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
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω V₀ (fun p => R p (f1ZCoordY l))) →
    (∀ p ∈ Ω, f1IsSheafLocalOpMap T V₀ (R p) (g p)) →
    (∀ p ∈ Ω, ∀ X Y Z : Set F1PhasePt,
      IsOpen X → f1IsConic X → X ⊆ S →
      IsOpen Y → f1IsConic Y → Y ⊆ T →
      IsOpen Z → f1IsConic Z → Z ⊆ V₀ → Z ⊆ X →
      MapsTo (f p) Y X → MapsTo (g p) Z Y →
      ∀ l D, f1ZIsAnalytic l X D → f1ZEqOn Z (R p (φ p D)) D) →
    (∀ p ∈ Ω, ∀ Y Z I : Set F1PhasePt,
      IsOpen Y → f1IsConic Y → Y ⊆ T →
      IsOpen Z → f1IsConic Z → Z ⊆ V₀ →
      IsOpen I → f1IsConic I → I ⊆ Y →
      MapsTo (g p) Z Y → MapsTo (f p) I Z →
      ∀ l D, f1ZIsAnalytic l Y D → f1ZEqOn I (φ p (R p D)) D) →
    ∃ (Δ : Set P) (B₀ : Set X) (U V W : Set F1PhasePt),
      let F := fun t => opCompPhaseMap (O₁ t) (h' t).affHom j i
      let G := fun t : X => g t.1
      let L := fun t => (h' t).kOp j i
      let M := fun t : X => R t.1
      IsOpen Δ ∧ s.1 ∈ Δ ∧ Δ ⊆ Ω ∧ IsOpen B₀ ∧ s ∈ B₀ ∧ B₀ ⊆ B ∧
      B₀ = B ∩ Prod.fst ⁻¹' Δ ∧ U ⊆ T ∧ V ⊆ V₀ ∧ z₀ ∈ W ∧
      (∀ a : ℂ, a ≠ 0 → (z₀.1,a • z₀.2) ∈ W) ∧
      h912InverseEdgeV1 Δ S U V W f g φ R ∧
      h912InverseEdgeV1 B₀ S U V W F G L M ∧
      AnalyticOnNhd ℂ (fun u : X × F1PhasePt => F u.1 u.2) (B₀ ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : X × F1PhasePt => G u.1 u.2) (B₀ ×ˢ V) ∧
      (∀ t ∈ B₀, h1ChosenStraighteningLiouvilleV1 (F t) U) ∧
      (∀ t ∈ B, U ⊆ opCompDtgt (O₁ t) (O₂ t) (h' t).affHom j i) ∧
      ∀ (σ : X → P) (D : Set X), IsOpen D → AnalyticOnNhd ℂ σ D → MapsTo σ D Δ →
        h912InverseEdgeV1 D S U V W (fun t => f (σ t)) (fun t => g (σ t))
          (fun t => φ (σ t)) (fun t => R (σ t))

end ProjectiveTwistorEinsteinGerms.Cards
end
