module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_optical_frame_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Proposition 8.1 and J.4, lines 1519–1557, 5201–5206 and 5221–5232.
Identify the optical plane along the marked short ray with the calibrated
plane in the given bundle. The same two constant coefficients identify
parallel sections at all times. The restriction of I has the selected
Cauchy values. The affine evaluation and the Wronskian functional give
the supplied point and translation, with the same action of every
represented comparison. The last clause reads an arbitrary change of
optical clock in this frame, including actual Taylor restriction. -/
def T_j_4_optical_identity_v6 : Prop :=
  ∀ {ι : Type} {Λ : ℂ} (S : RayTuple ι) V R i y,
    IsRayObjectT Λ S → IsContactDualTranslation S V R → y ∈ V i →
    let Y := r4Y S i y
    let W := R i y
    let A := fun c b : ℂ => b • Y + c • W
    let H := bundleForm (r4H S i y) (r4I S i y)
    let P := Submodule.span ℂ ({Y,W} : Set R4V)
    (∀ c b, H (A c b) = b) ∧
    (∀ (g : MetricField) (η : ℂ → Point) (D : Set ℂ),
      IsOpen D → IsPreconnected D →
      (∀ t ∈ D, deriv η t ≠ 0) →
      let Z := fun c b t : ℂ => b • trX + (c - t*b) • trTheta (deriv η t)
      (∀ c b, ∀ t ∈ D, j4CurveTractorD g η (Z c b) t = 0) →
      (∀ t ∈ D, HasDerivAt (fun u => A u 1) W t) ∧
      (∀ (j : ℂ → R4V) (t₀ : ℂ), t₀ ∈ D → j t₀ = A t₀ 1 →
        (∀ t ∈ D, HasDerivAt j W t) → ∀ t ∈ D, j t = A t 1) ∧
      ∀ t ∈ D,
        let k := deriv η t
        let I := trFormAt (g (η t)) (trI Λ)
        ∃ e : j4OpticalPlane k ≃ₗ[ℂ] P,
          let sends := fun v z : R4V => ∃ x : j4OpticalPlane k, x.val = v ∧ (e x).val = z
          (∀ c b, j4CurveTractorD g η (Z c b) t = 0 ∧ sends (Z c b t) (A c b) ∧
            I (Z c b t) = b ∧
            ∀ p q : ℂ,
              let l := opticalCauchyJet (fun u => p + q*u) t
              b*l 0 + (c-t*b)*l 1 = p*b + q*c) ∧
          (∀ x : j4OpticalPlane k, I x.val = H (e x).val ∧
            (x.val ∈ j4AffineSlice (g (η t)) (trI Λ) k ↔ H (e x).val = 1)) ∧
          ![I trX,I (trTheta k)] = opticalCauchyJet (fun _ => (1 : ℂ)) t ∧
          sends (j4EvalSlicePt 1) (A t 1) ∧ sends (trTheta k) W ∧
          (∀ (J : R4Mat) (Y' W' : R4V) (d u : ℂ),
            let B := fun c b : ℂ => b • Y' + c • W'
            (∀ c b, J.mulVec (A c b) = B (d⁻¹*c+u*b) b) →
            (∀ c b, ∃ x : j4OpticalPlane k, x.val = Z c b t ∧
              J.mulVec (e x).val = B (d⁻¹*c+u*b) b) ∧
            J.mulVec (A t 1) = B (d⁻¹*t+u) 1 ∧ J.mulVec W = d⁻¹ • W') ∧
          ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
            (τ σ : E × ℂ → ℂ) (x : E × ℂ),
            IsJointOpticalFrameV6 τ σ x → τ x = t →
            let s := fun r => σ (x.1,r)
            let z := fun r => s r * τ (x.1,r)
            let C := opticalCauchyJet s x.2
            let B := opticalCauchyJet z x.2
            sends (σ x • trX) (A (z x.2) (s x.2)) ∧
            sends (j4EvalSlicePt 1) ((σ x)⁻¹ • A (z x.2) (s x.2)) ∧
            (∀ p q : ℂ, j4AffineEvalOnBasis s z x.2 p q = p + q*t) ∧
            ∀ ν : ℂ, sends (ν • trTheta k)
              (A (j4WronskianTrans ν C B) (j4WronskianTrans ν C C)) ∧
              A (j4WronskianTrans ν C B) (j4WronskianTrans ν C C) = ν • W) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (τ σ : E × ℂ → ℂ) (x : E × ℂ), IsJointOpticalFrameV6 τ σ x →
      let z := fun w => σ w * τ w
      let f := fun w => ![σ w,opticalDtV6 σ w]
      let g := fun w => ![z w,opticalDtV6 z w]
      ∀ (N : ℕ) (a : ℂ → E × ℂ), AnalyticAt ℂ a 0 → a 0 = x →
        let j := fun h : E × ℂ → ℂ => jetTrunc N (h ∘ a)
        let s := ![j σ,j (opticalDtV6 σ)]
        let c := ![j z,j (opticalDtV6 z)]
        let F := algebraMap ℂ (Amplitude.JetAlgebra N)
        IsUnit (j σ) ∧ opticalJetWedge s c = 1 ∧
        (∀ p q ν : Amplitude.JetAlgebra N,
          (p • s + q • c) 0 = j σ * (p + q * j τ) ∧
          ν * opticalJetWedge s (p • s + q • c) = ν * q) ∧
        (∀ n : Fin 6,
          j (fun w => ((σ w)⁻¹ • A (z w) (σ w)) n) = F (Y n) + j τ * F (W n)) ∧
        (∀ ν : E × ℂ → ℂ, AnalyticAt ℂ ν x →
          j (fun w => j4WronskianTrans (ν w) (f w) (g w)) = j ν * opticalJetWedge s c ∧
          ∀ n : Fin 6, j (fun w => A (j4WronskianTrans (ν w) (f w) (g w))
            (j4WronskianTrans (ν w) (f w) (f w)) n) = j ν * F (W n)) ∧
        ∀ d u : E × ℂ → ℂ, AnalyticAt ℂ d x → AnalyticAt ℂ u x → d x ≠ 0 →
          let τ' := fun w => (d w)⁻¹ * τ w + u w
          IsUnit (j d) ∧
          ∀ h : (Amplitude.JetAlgebra N)ˣ, (h : Amplitude.JetAlgebra N) = j d →
            j τ' = (↑h⁻¹ : Amplitude.JetAlgebra N) * j τ + j u ∧
            ∀ ν : E × ℂ → ℂ, AnalyticAt ℂ ν x →
              j (fun w => (d w)⁻¹ * j4WronskianTrans (ν w) (f w) (g w)) =
                (↑h⁻¹ : Amplitude.JetAlgebra N) * j ν

end ProjectiveTwistorEinsteinGerms.Cards
end
