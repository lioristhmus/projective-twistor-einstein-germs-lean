module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Theorem J.6d1 Helper Card: Off-Origin Curved Flag `ℓ ⊂ h`, Optical Pencil
`j6TransportedPencilPlane`, and Infinity-Pair Covariance Under `B i w`
(`T_j_6d1_off_origin_flag_and_pencil_v1`)

Pure statement card (single registered definition import `D_j_6_simultaneous_diagram_v1`; zero
`T_*`, `C_*`, or `S_*` imports; strictly 1 public declaration) discharging Scope Note #5 of
the proof of Theorem J.6 for ALL `Λ : ℂ` (including `Λ = 0`,
zero division by `Λ`, zero raw `opModGen0`):

From `J6SimultaneousNaturality`, retains EVERY curved ray-atlas domain, openness, subset,
holomorphic `f_ray` mapping, central-sky covering, overlap commutation, hit-transition, ray-ODE,
`S_Q₂`/`S_Φ` connected-ball lift and frame-intertwining, origin-anchor, and
`J6MovingBundleComparison` predicate on `U₁'`, `f_ray`, `B`, `S_Φ`, `S_Q₂`, and proves explicitly
for EVERY chart index `i` and EVERY ray coordinate `w ∈ U₁' i` (off-origin `y₁ = hitBase i.1 w`,
NOT restricted to `y₁ = 0`) that `B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁)`
intertwines the raywise flag vector/covector, `j2FlagLine`, `j2FlagHyperplane`, `j2FlagAnnLine`,
and tautological pairing `j2FlagLinePairing`, transports `j6TransportedPencilPlane` faithfully
into the target completed optical pencil `j2FlagLine π₂ ≤ _ ≤ j2FlagHyperplane κ₂` (with unique
target pencil coordinates `[a' : b']` and arbitrary-`Ex₁` covariance), and preserves
`(I_cov, I_contra)` for all `Λ : ℂ` (including `Λ = 0` and over `Amplitude.JetAlgebra M`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem J.6d1 helper card: off-origin raywise flag `ℓ ⊂ h`, curved optical pencil
`j6TransportedPencilPlane`, and `(I_cov, I_contra)` / `JetAlgebra M` covariance under `B i w`
directly from `J6SimultaneousNaturality`, retaining all domain/openness/sky-covering/holomorphy/
overlap-commutation/ODE/spin-lift predicates (valid for all `Λ : ℂ` including `Λ = 0`). -/
def T_j_6d1_off_origin_flag_and_pencil_v1 : Prop :=
  ∀ (Λ : ℂ) {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (g₁ g₂ : MetricField) (ρ' : ℝ)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (comp : OpPhysicalComparison ι κ),
    J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp →
    ∃ (F₁ : Point → Matrix Index Index ℂ) (γ₁ : Point → Point → ℂ → Point)
      (ρ₁ r₁ K₁ T₁ : ℝ) (P_LT₁ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (F₂ : Point → Matrix Index Index ℂ) (γ₂ : Point → Point → ℂ → Point)
      (ρ₂ r₂ K₂ T₂ : ℝ) (P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (U₁' : (Bool × Bool) × (Bool × Bool) → Set (Fin 5 → ℂ))
      (f_ray : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (B : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (r_Q : ℝ) (S_Φ S_Q₂ : Point → FullSpinGroup.Spin),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
      let U₁ := fun i => canonChart r₁ (e i)
      let O_hit₁ := fun i j => hitOverlap F₁ γ₁ T₁ r₁ (e i) (e j)
      let T_LT₁ := j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁
      let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
      let U₂ := fun i => canonChart r₂ (e i)
      let O_hit₂ := fun i j => hitOverlap F₂ γ₂ T₂ r₂ (e i) (e j)
      let T_LT₂ := j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ e φ₂_hit
      let φ₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun i j w => φ₁ i.1 j.1 w
      let O_hit₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          Set (Fin 5 → ℂ) := fun i j =>
        {w | w ∈ U₁' i ∧ w ∈ O_hit₁ i.1 j.1 ∧ φ₁ i.1 j.1 w ∈ U₁' j}
      let T_LT₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun i j w => T_LT₁ i.1 j.1 w
      IsHitFlowData g₁ F₁ γ₁ ρ₁ r₁ K₁ T₁ ∧
      IsRadialFrameOn g₁ ρ₁ F₁ ∧
      IsHitTransition F₁ γ₁ T₁ r₁ e φ₁ ∧
      (∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
          (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t)) ∧
      J2IsDescendedLTBundleCocycle U₁ O_hit₁ φ₁ T_LT₁ ∧
      IsHitFlowData g₂ F₂ γ₂ ρ₂ r₂ K₂ T₂ ∧
      IsRadialFrameOn g₂ ρ₂ F₂ ∧
      IsHitTransition F₂ γ₂ T₂ r₂ e φ₂_hit ∧
      (∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
          (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t)) ∧
      J2IsDescendedLTBundleCocycle U₂ O_hit₂ φ₂_hit T_LT₂ ∧
      0 < r_Q ∧ r_Q ≤ r₂ / 5 ∧ ‖comp.affHom.base 0‖ < r_Q ∧
      S_Q₂ 0 = 1 ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
        DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q)) ∧
      (∀ y : Point, ‖y‖ < r_Q →
        φ₂ (ψ₂ y) = y ∧
        FullSpinGroup.vectorMatrix (S_Q₂ y) =
          (F₂ y)⁻¹ *
            (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y))) ∧
      S_Φ 0 = S_Q₂ (comp.affHom.base 0) * comp.spin ∧
      (i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) =
        j3InducedLTMatrix comp ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Φ y).1.val a b) (Metric.ball (0 : Point) r₁) ∧
        DifferentiableOn ℂ (fun y => (S_Φ y).2.val a b) (Metric.ball (0 : Point) r₁)) ∧
      (∀ y : Point, ‖y‖ < r₁ →
        ‖comp.affHom.base y‖ < r₂ / 5 ∧
        FullSpinGroup.vectorMatrix (S_Φ y) =
          (F₂ (comp.affHom.base y))⁻¹ *
            ActualNonlinearMetricPullback.jacobian comp.affHom.base y * F₁ y) ∧
      (∀ i, IsOpen (U₁' i) ∧ U₁' i ⊆ U₁ i.1 ∧
        DifferentiableOn ℂ (f_ray i) (U₁' i) ∧ Set.MapsTo (f_ray i) (U₁' i) (U₂ i.2)) ∧
      (∀ (c₁ : Bool × Bool) (z : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        ∃ c₂ : Bool × Bool, (![0, 0, 0, z.1, z.2] : Fin 5 → ℂ) ∈ U₁' (c₁, c₂)) ∧
      (∀ i j, ∀ w ∈ O_hit₁' i j,
        f_ray i w ∈ O_hit₂ i.2 j.2 ∧
        f_ray j (φ₁' i j w) = φ₂_hit i.2 j.2 (f_ray i w)) ∧
      J6MovingBundleComparison U₁' O_hit₁' φ₁' T_LT₁' T_LT₂ Prod.snd f_ray B ∧
      ∀ i, ∀ w ∈ U₁' i,
        let y₁ := hitBase i.1 w
        let k₁ := canonDir F₁ i.1 w
        let w₂ := f_ray i w
        let κ₁ := p1Spinor i.1.1 (w 3)
        let π₁ := p1Spinor i.1.2 (w 4)
        let κ₂ := p1Spinor i.2.1 (w₂ 3)
        let π₂ := p1Spinor i.2.2 (w₂ 4)
        let μ₁ := i3SolderMat (nullDir i.1 (hitDir w))
        let μ₂ := i3SolderMat (nullDir i.2 (hitDir w₂))
        ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
          (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
          (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧
            comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
          canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
          B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
          (y₁ = 0 →
            B i w = P_LT₂ (comp.affHom.base 0) k₂ τ *
              i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * j3InducedLTMatrix comp ∧
            (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = j3InducedLTMatrix comp)) ∧
          (B i w).det = 1 ∧
          -- Off-origin raywise flag ℓ ⊂ h & tautological pairing ℓ ⊗ Ann(h) ≃ ℒ⁻¹ covariance
          (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam * s ∧
            (B i w).mulVec (j2FlagVec π₁) = β • j2FlagVec π₂ ∧
            Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹ = α • j2FlagCovec κ₂) ∧
          (Matrix.toLin' (B i w) '' (j2FlagLine π₁ : Set (Fin 4 → ℂ)) =
            (j2FlagLine π₂ : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (B i w) '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ₂ : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((B i w)⁻¹).transpose '' (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ₂ : Set (Fin 4 → ℂ))) ∧
          (∀ v : MPt,
            j2FlagLinePairing ((B i w).mulVec (j2FlagVec π₁))
              (Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹) v =
            (lam * s) * rayKodModel κ₂ π₂ v) ∧
          -- Off-origin curved optical pencil j6TransportedPencilPlane covariance
          (∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
              j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
                (i3SolderMat (FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)))) a b ∧
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
              j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
                (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a (lam * b) ∧
            Module.finrank ℂ
              (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b)) = 2 ∧
            (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) :
                Set (Fin 4 → ℂ)) =
              (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (B i w) (j4PencilMat μ₁ a b))) :
                Set (Fin 4 → ℂ)) ∧
            j2FlagLine π₂ ≤
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ∧
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ≤
              j2FlagHyperplane κ₂ ∧
            ∃ a' b' : ℂ, (a' ≠ 0 ∨ b' ≠ 0) ∧
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
                j6TransportedPencilPlane 1 μ₂ a' b' ∧
              ∀ a'' b'' : ℂ, (a'' ≠ 0 ∨ b'' ≠ 0) →
                j6TransportedPencilPlane 1 μ₂ a'' b'' = j6TransportedPencilPlane 1 μ₂ a' b' →
                ∃ u : ℂˣ, a'' = (u : ℂ) * a' ∧ b'' = (u : ℂ) * b') ∧
          (∀ (Ex₁ : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ μ a b) =
              j6TransportedPencilPlane (B i w * Ex₁) μ a b) ∧
          (∀ (Ex₁ Ex₂ : Matrix (Fin 4) (Fin 4) ℂ) (S : FullSpinGroup.Spin)
            (v : Point) (a b : ℂ),
            B i w * Ex₁ = Ex₂ * i3FullSpinMatrix S →
            Submodule.map (Matrix.toLin' (B i w))
              (j6TransportedPencilPlane Ex₁ (i3SolderMat v) a b) =
              j6TransportedPencilPlane Ex₂
                (i3SolderMat (FullSpinGroup.vectorAction S v)) a b) ∧
          -- Off-origin infinity pair (I_cov, I_contra) preservation (all Λ incl. Λ = 0 & JetAlgebra M)
          j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6) ∧
          (Λ = 0 →
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧
            Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2) ∧
          (Λ ≠ 0 →
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 4) ∧
          ∀ M : ℕ,
            let BM : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (B i w).map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let BM_inv : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (B i w)⁻¹.map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let cM₀ : Amplitude.JetAlgebra M := algebraMap ℂ (Amplitude.JetAlgebra M) (Λ / 6)
            let LM : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (i3FullSpinMatrix (S_Φ y₁)).map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let LM_inv : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (i3FullSpinMatrix (S_Φ y₁)⁻¹).map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
            BM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ * BM_inv =
              i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ ∧
            BM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ * BM.transpose =
              i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ ∧
            LM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM * LM_inv =
              i3InfinityCovOver (Amplitude.JetAlgebra M) cM ∧
            LM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM * LM.transpose =
              i3InfinityContraOver (Amplitude.JetAlgebra M) cM

end ProjectiveTwistorEinsteinGerms.Cards

end
