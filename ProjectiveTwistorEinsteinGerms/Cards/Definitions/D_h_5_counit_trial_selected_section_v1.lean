module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_physical_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- In the transported auxiliary frame the selected signed coefficient is
fixed on the entire physical germ. The square condition and the specified
central lift determine this representative independently of the choice of
analytic function realizing it. -/
def HasH5TransportedAuxiliaryRootGerm {ι κ : Type}
    (D : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ)
    (hInv : CalibratedAffineHom κ ι) (σ : MPt → ℂ) : Prop :=
  let ρ := fun y => D.e0 * σ (hInv.base y)
  AnalyticAt ℂ ρ 0 ∧ ρ 0 = D.e0 ∧
  ((ρ ∘ h.base) =ᶠ[𝓝 (0 : MPt)] fun x => D.e0 * σ x) ∧
  (∀ᶠ x in 𝓝 (0 : MPt),
    D.beta0 * ρ (h.base x) ^ 2 = σ x ^ 2 ∧
    (fderiv ℂ ρ (h.base x)).comp (fderiv ℂ h.base x) = D.e0 • fderiv ℂ σ x) ∧
  ∀ f : MPt → ℂ, ContinuousAt f 0 → f 0 = D.e0 →
    (∀ᶠ x in 𝓝 (0 : MPt), D.beta0 * f (h.base x) ^ 2 = σ x ^ 2) →
    f =ᶠ[𝓝 (0 : MPt)] ρ

/-- Evaluate the transported squared root in the actual target density line.
The source and target contact-frame coefficients are compared in the very
same incidence chart as the vertical vectors. Here the target projected
generator represents the evaluation of the intrinsic density line. -/
def HasH5RootSquareOnActualIncidence {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (gC gD : MetricField) (h : CalibratedAffineHom ι κ)
    (hInv : CalibratedAffineHom κ ι) (σ : MPt → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (q : ℂ × ℂ) (i : ι),
    AtlasInChart C.O (C.Q x a b q) i →
    let y := h5IncidencePoint C a b i (x,q)
    let f := fun z => atlasCoord D.phi (h.f (i,z))
    y ∈ h.Vsrc i →
    ∀ (A B : Bool) (Q : ℂ × ℂ) (j : κ),
      AtlasSame D.O D.phi (D.Q (h.base x) A B Q) (j,f y j) →
      AtlasInChart D.O (h.f (i,y)) j →
      let u := h.unit i j y
      let V₁ := h5VerticalDensityEval C gC x a b q i
      let V₂ := h5VerticalDensityEval D gD (h.base x) A B Q j
      let ρ := fun w => D.e0 * σ (hInv.base w)
      let D₂ := u • fderiv ℂ h.base x ((σ x ^ 2)⁻¹ • V₁)
      u ≠ 0 ∧ u • fderiv ℂ h.base x V₁ = V₂ ∧
      D₂ = (σ x ^ 2)⁻¹ • V₂ ∧
      (D.beta0 * ρ (h.base x) ^ 2) • D₂ = V₂ ∧
      (∀ w, D.alpha j (f y j) (fderiv ℂ (fun z => f z j) y w) = u * C.alpha i y w)

/-- Read any given local root frame in the actual target evaluation
trivialization. Its square-map coefficient and marked lift determine the
holomorphic comparison with the transported optical root. -/
def HasH5ComparisonToGivenLocalRootFrame {ι κ : Type} (D : CalibratedAffineTuple κ)
    (gD : MetricField) (hInv : CalibratedAffineHom κ ι) (σ : MPt → ℂ) : Prop :=
  (∀ᶠ y in 𝓝 (0 : MPt),
    (∀ a b q i, AtlasInChart D.O (D.Q y a b q) i →
      h5VerticalDensityEval D gD y a b q i ≠ 0 ∧
      AnalyticAt ℂ (fun v : MPt × (ℂ × ℂ) => h5VerticalDensityEval D gD v.1 a b v.2 i) (y,q)) ∧
    h5IsProjectedDensitySection D gD y (h5VerticalDensityEval D gD y) ∧
    ∀ S : Bool → Bool → ℂ × ℂ → κ → MPt, h5IsProjectedDensitySection D gD y S →
      ∃! c : ℂ, ∀ a b q i, AtlasInChart D.O (D.Q y a b q) i →
        S a b q i = c • h5VerticalDensityEval D gD y a b q i) ∧
  ∀ (β' : MPt → ℂ) (e' : ℂ), AnalyticAt ℂ β' 0 → β' 0 * e' ^ 2 = 1 →
    let η := σ ∘ hInv.base
    let β := fun y => D.beta0 / η y ^ 2
    let ρ := fun y => D.e0 * η y
    ∃ r : MPt → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = e' / D.e0 ∧
      (∀ᶠ y in 𝓝 (0 : MPt), r y ≠ 0 ∧ r y ^ 2 * β' y = β y) ∧
      (∀ f : MPt → ℂ, ContinuousAt f 0 → f 0 = e' / D.e0 →
        (∀ᶠ y in 𝓝 (0 : MPt), f y ^ 2 * β' y = β y) → f =ᶠ[𝓝 (0 : MPt)] r) ∧
      let σ' := fun y => r y * ρ y
      AnalyticAt ℂ σ' 0 ∧ σ' 0 = e' ∧
      (∀ᶠ y in 𝓝 (0 : MPt), β' y * σ' y ^ 2 = 1 ∧
        ∀ a b q i, AtlasInChart D.O (D.Q y a b q) i →
          (β' y * σ' y ^ 2) • h5VerticalDensityEval D gD y a b q i =
            h5VerticalDensityEval D gD y a b q i)

/-- The actual AN49 ray packet on a refined overlap carries the vertical
transport and the selected signed root on the same ray through the mark.
The latter is read in the actual target chart and common ray time. -/
def HasH5ActualSelectedSectionBridge {ι κ : Type} (P : GenerationPresentation)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) (C : CalibratedAffineTuple ι)
    (D : CalibratedAffineTuple κ) (ref : ι → K5Chart)
    (gD : MetricField) (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι) : Prop :=
  match S with
  | (_,O,φ,α,c,Q,_,_,_,_,_) =>
    ∃ V : Set MPt, IsOpen V ∧ (0 : MPt) ∈ V ∧
      ∀ I J, ∀ z ∈ C.O I J,
        let i := ref I
        let j := ref J
        let τ := Y (.hitTime i j) z
        let σ := Y (.density false)
        ∃ (a b : Bool) (X : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt)
          (U : Set ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ) (F : ℂ → P57Matrix ℂ)
          (unit : ℂˣ) (si sj : P9Pt → P57State ℂ),
          τ ∈ U ∧ IsTangentSkyGraph O φ α Q i z a b X w e f U G ∧
          IsOpticalFundamentalOn U (opticalPotential G) F ∧
          storedEval Y true (X 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
          storedEval Y true (X τ) =
            hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
          (unit : ℂ) = c i j z ∧
          (∀ l, Y (.hit i j l) z = atlasCoord φ (Q (X τ) a b (w τ)) j l) ∧
          storedOptical Y i j false z =
            opticalHitMatrix (fun _ : P9Pt => unit) (fun _ => τ) (fun s _ => F s) z ∧
          p57Column (si z) = opticalCauchyJet (σ ∘ X) 0 ∧
          p57Column (si z) = (fun l => Y (.cauchy i l) z) ∧
          p57Column (sj (φ i j z)) = (fun l => Y (.cauchy j l) (φ i j z)) ∧
          (∀ s ∈ U, X s ∈ V → AtlasInChart C.O (C.Q (X s) a b (w s)) I →
            h5IncidencePoint C a b I (X s,w s) = z ∧
            (z ∈ h.Vsrc I →
              (∃ A B q, AtlasSame D.O D.phi (D.Q (h.base (X s)) A B q) (h.f (I,z))) ∧
              ∀ (A B : Bool) (q : ℂ × ℂ) (k : κ),
                AtlasSame D.O D.phi (D.Q (h.base (X s)) A B q) (k,atlasCoord D.phi (h.f (I,z)) k) →
                AtlasInChart D.O (h.f (I,z)) k →
                let u := h.unit I k z
                u ≠ 0 ∧
                D.tau (h.base (X s)) A B q k = u⁻¹ * C.tau (X s) a b (w s) I + h.shift I k z ∧
                fderiv ℂ h.base (X s) ((σ (X s)) ^ 2 • deriv X s) =
                  u⁻¹ • h5VerticalDensityEval D gD (h.base (X s)) A B q k)) ∧
          ∀ s₀ ∈ U, X s₀ = 0 → AtlasInChart C.O (C.Q 0 a b (w s₀)) I →
            z ∈ h.Vsrc I →
            ∀ (A B : Bool) (Q₀ : ℂ × ℂ) (k : κ), AtlasInChart D.O (h.f (I,z)) k →
              AtlasSame D.O D.phi (D.Q 0 A B Q₀) (k,atlasCoord D.phi (h.f (I,z)) k) →
              let τS := fun s => C.tau (X s) a b (w s) I
              let σS := σ ∘ X
              let u := h.unit I k z
              ∃ Q : ℂ → ℂ × ℂ,
                Q s₀ = Q₀ ∧ AnalyticAt ℂ Q s₀ ∧
                (∀ᶠ s in 𝓝 s₀, AtlasSame D.O D.phi (D.Q (h.base (X s)) A B (Q s))
                  (k,atlasCoord D.phi (h.f (I,z)) k)) ∧
                let τD := fun s => D.tau (h.base (X s)) A B (Q s) k
                let βD := D.beta0 / deriv τD s₀
                let σD := fun s => D.e0 * σS s
                u ≠ 0 ∧ deriv τS s₀ = 1 ∧ deriv τD s₀ = u⁻¹ ∧ βD * D.e0 ^ 2 = u ∧
                (τD =ᶠ[𝓝 s₀] fun s => u⁻¹ * τS s + h.shift I k z) ∧
                AnalyticAt ℂ σD s₀ ∧ σD s₀ = D.e0 ∧
                (∀ᶠ s in 𝓝 s₀, σS s ≠ 0 ∧ σD s ≠ 0 ∧
                  σS s ^ 2 = (deriv τS s)⁻¹ ∧ βD * σD s ^ 2 = (deriv τD s)⁻¹) ∧
                (∀ f : ℂ → ℂ, ContinuousAt f s₀ → f s₀ = C.e0 →
                  (∀ᶠ s in 𝓝 s₀, f s ^ 2 = (deriv τS s)⁻¹) → f =ᶠ[𝓝 s₀] σS) ∧
                (∀ f : ℂ → ℂ, ContinuousAt f s₀ → f s₀ = D.e0 →
                  (∀ᶠ s in 𝓝 s₀, βD * f s ^ 2 = (deriv τD s)⁻¹) → f =ᶠ[𝓝 s₀] σD) ∧
                (σD =ᶠ[𝓝 s₀] fun s => D.e0 * σ (hInv.base (h.base (X s))))

end ProjectiveTwistorEinsteinGerms.Cards
end
