module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_raywise_local_twistor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Differentiate in the optical coordinate before evaluating on a moving slice. -/
def opticalDtV6 (f : E × ℂ → ℂ) (x : E × ℂ) : ℂ :=
  deriv (fun t => f (x.1,t)) x.2

/-- D.8 and J.4 at an arbitrary moving argument. The first two entries are
the prescribed affine coordinate and a density in its optical frame. The
companion is their product. The two equations use the Schwarzian potential
of this very coordinate. The continuous uniqueness test includes arbitrary
pullbacks, in particular moving initial sections. Taylor reduction is taken
after evaluating both columns and their vertical derivatives. -/
def IsJointOpticalFrameV6 (τ σ : E × ℂ → ℂ) (x : E × ℂ) : Prop :=
  let y := fun z => σ z * τ z
  let W := fun z => σ z * opticalDtV6 y z - opticalDtV6 σ z * y z
  let s := fun t => σ (x.1,t)
  let c := fun t => y (x.1,t)
  let k := scalarSchwarzian (fun t => τ (x.1,t)) x.2 / 2
  AnalyticAt ℂ τ x ∧ AnalyticAt ℂ σ x ∧ AnalyticAt ℂ y x ∧
  AnalyticAt ℂ (opticalDtV6 τ) x ∧
  σ x ≠ 0 ∧ opticalDtV6 τ x ≠ 0 ∧
  (∀ᶠ z in 𝓝 x, σ z ^ 2 * opticalDtV6 τ z = 1) ∧
  j4Wronskian s c x.2 = 1 ∧
  iteratedDeriv 2 s x.2 + k * s x.2 = 0 ∧
  iteratedDeriv 2 c x.2 + k * c x.2 = 0 ∧
  j4AffineEvalOnBasis s c x.2 1 0 = 1 ∧ j4AffineEvalOnBasis s c x.2 0 1 = τ x ∧
  (∀ {B : Type} [TopologicalSpace B] (p : B) (f : B → E × ℂ) (r : B → ℂ),
    ContinuousAt f p → f p = x → ContinuousAt r p → r p = σ x →
    (∀ᶠ b in 𝓝 p, r b ^ 2 * opticalDtV6 τ (f b) = 1) → r =ᶠ[𝓝 p] σ ∘ f) ∧
  ∀ N : ℕ, h5JetEq N x W (fun _ => 1) ∧
    h5JetEq N x (fun z => y z / σ z) τ ∧
    ∀ a : ℂ → E × ℂ, AnalyticAt ℂ a 0 → a 0 = x →
      let j := fun h : E × ℂ → ℂ => jetTrunc N (h ∘ a)
      IsUnit (j σ) ∧ j σ ^ 2 * j (opticalDtV6 τ) = 1 ∧
      j σ * j (opticalDtV6 y) - j (opticalDtV6 σ) * j y = 1 ∧
      j y = j σ * j τ ∧ j (fun z => y z / σ z) = j τ

end ProjectiveTwistorEinsteinGerms.Cards
end
