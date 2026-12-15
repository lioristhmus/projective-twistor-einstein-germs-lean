module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Helper Card J.6b: Curved Moving-Frame Local-Twistor Naturality and Schwarz-Reflected Lorentz Ray-ODE Conservation
(`T_j_6b_curved_lt_naturality_and_lorentz_ode_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) extracting verbatim:
1. The exact Part III Clauses 1–2 of **Theorem J.6** (`T_j_6_simultaneous_diagram_comparisons_v1`):
   - simultaneous rooted physical naturality `J6SimultaneousNaturality` (`β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}`
     with `S_Q₂` holomorphically pinned on `Metric.ball 0 r_Q` containing `comp.affHom.base 0`,
     unified `B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁)` across all
     `w ∈ U₁' i`, curved descended `𝒯_{LT,ray}` moving-frame bundle intertwining, and full-spin
     equivariance of `i3FullLTConn`, ray ODEs, flag `ℓ ⊂ h`, optical pencil, and infinity pair);
   - moving-frame `SL_4(ℂ)` gauge-transformation ODE `j6MovingGaugeConn` and functorial composition
     `j6CompBundleMap` of `J6MovingBundleComparison`.
2. The exact Part V Clause 1 of **Theorem J.6** (`T_j_6_simultaneous_diagram_comparisons_v1`):
   - `j7AntilinearDual` / `j7AntilinearDualComp` involution;
   - infinitesimal `i3FullLTConn` Hermitian pairing identity;
   - Schwarz-reflected curved ray-ODE Hermitian conservation law on `Convex ℝ D` closed under `star`
     and its real-parameter specialization;
   - curved `j6EinsteinLTConn` ODE derivation of `J6CurvedLorentzPairedCocycle` at `τ₁ = star τ₂`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Helper Theorem J.6b: exact Part III Clauses 1–2 (simultaneous rooted physical and curved
moving-frame naturality, moving gauge ODE, and bundle comparison composition) and Part V Clause 1
(infinitesimal `i3FullLTConn` Hermitian pairing, Schwarz-reflected curved ray-ODE conservation law,
and curved `j6EinsteinLTConn` ODE derivation of `J6CurvedLorentzPairedCocycle`) of Theorem J.6. -/
def T_j_6b_curved_lt_naturality_and_lorentz_ode_v1 : Prop :=
  -- =========================================================================
  -- (1) Exact Part III Clauses 1–2 of Theorem J.6
  -- =========================================================================
  ((∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
      ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
        IsIndependentOperatorObjectV2 Λ O₂ →
        CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
        IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
            ∀ (ι α β : Type) [Fintype α] [Fintype β]
              (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
              IsIndependentOperatorObjectV2 Λ O₁ →
              CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                ∀ (comp : OpPhysicalComparison ι κ)
                  {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
                  (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
                  (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
                    (fun _ => comp.affHom.base 0) rt),
                  IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                    J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp) ∧
   -- Moving-frame SL_4 gauge-transformation ODE & functorial bundle comparisons
   ((∀ (D : Set ℂ) (L dL Γ₁ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      J2IsRayMatrixODEOn D Γ₁ G₁ →
      (∀ t ∈ D, (L t).det = 1) →
      (∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun s => L s i j) (dL t i j) t) →
      let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => L t * G₁ t * (L 0)⁻¹
      J2IsRayMatrixODEOn D (j6MovingGaugeConn L dL Γ₁) G₂ ∧
      ((∀ t ∈ D, (G₁ t).det = 1) → ∀ t ∈ D, (G₂ t).det = 1)) ∧
    (∀ {ι κ μ : Type}
      (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
      (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
      (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (T₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (T₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (T₃ : μ → μ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (idx₁ : ι → κ) (idx₂ : κ → μ)
      (f₁ : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (f₂ : κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (B₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (B₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, DifferentiableOn ℂ (f₁ i) (U₁ i) ∧ Set.MapsTo (f₁ i) (U₁ i) (U₂ (idx₁ i))) →
      (∀ i j, ∀ w ∈ O₁ i j, f₁ i w ∈ O₂ (idx₁ i) (idx₁ j) ∧
        f₁ j (φ₁ i j w) = φ₂ (idx₁ i) (idx₁ j) (f₁ i w)) →
      J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₂ idx₁ f₁ B₁ →
      J6MovingBundleComparison U₂ O₂ φ₂ T₂ T₃ idx₂ f₂ B₂ →
      J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₃ (idx₂ ∘ idx₁) (fun i w => f₂ (idx₁ i) (f₁ i w))
        (j6CompBundleMap idx₁ f₁ B₁ B₂)))) ∧
  -- =========================================================================
  -- (2) Exact Part V Clause 1 of Theorem J.6
  -- =========================================================================
  ((∀ Z : Fin 4 → ℂ, j7AntilinearDualComp (j7AntilinearDual Z) = Z) ∧
   (∀ W : Fin 4 → ℂ, j7AntilinearDual (j7AntilinearDualComp W) = W) ∧
   (∀ (c₁ : ℂ) (U₁ V₁ θ₁ : Matrix (Fin 2) (Fin 2) ℂ),
     (i3FullLTConn c₁ U₁ V₁ θ₁).conjTranspose * j7HermitianH +
       j7HermitianH * i3FullLTConn (star c₁) (V₁.map star) (U₁.map star) θ₁.conjTranspose = 0) ∧
   (∀ (D : Set ℂ) (Γ₁ Γ₂ G₁ G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
     Convex ℝ D → (∀ t ∈ D, star t ∈ D) →
     J2IsRayMatrixODEOn D Γ₁ G₁ →
     J2IsRayMatrixODEOn D Γ₂ G₂ →
     (∀ t ∈ D, (Γ₁ (star t)).conjTranspose * j7HermitianH + j7HermitianH * Γ₂ t = 0) →
     (∀ t ∈ D, (G₁ (star t)).conjTranspose * j7HermitianH * G₂ t = j7HermitianH) ∧
     (∀ t : ℝ, (t : ℂ) ∈ D →
       (G₁ (t : ℂ)).conjTranspose * j7HermitianH * G₂ (t : ℂ) = j7HermitianH)) ∧
   (∀ {ι : Type} (Λ₁ : ℂ) (g₁ g₂ : MetricField) (O₁ : ι → ι → Set (Fin 5 → ℂ))
     (L_F1 L_F2 : Point → Matrix (Fin 4) (Fin 4) ℂ)
     (F₁ F₂ : Point → Matrix Index Index ℂ)
     (γ₁ γ₂ : Point → Point → ℂ → Point)
     (P_LT1 P_LT2 : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
     (Tm : ℝ) (e : ι ≃ Bool × Bool)
     (φ₁ φ₂ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
     (σ_ch : ι → ι) (ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
     (∀ i j, ∀ w ∈ O₁ i j,
       let y₁ := hitBase (e i) w
       let y₁' := hitBase (e j) (φ₁ i j w)
       let k₁ := canonDir F₁ (e i) w
       let τ₁ := hitTime F₁ γ₁ Tm e φ₁ i j w
       let y₂ := hitBase (e (σ_ch i)) (ι_ray w)
       let y₂' := hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))
       let k₂ := canonDir F₂ (e (σ_ch i)) (ι_ray w)
       let τ₂ := hitTime F₂ γ₂ Tm e φ₂ (σ_ch i) (σ_ch j) (ι_ray w)
       (L_F1 y₁).det = 1 ∧ (L_F1 y₁').det = 1 ∧
       (L_F2 y₂).det = 1 ∧ (L_F2 y₂').det = 1 ∧
       (L_F1 y₁).conjTranspose * j7HermitianH * L_F2 y₂ = j7HermitianH ∧
       (L_F1 y₁').conjTranspose * j7HermitianH * L_F2 y₂' = j7HermitianH ∧
       ‖τ₂‖ < Tm ∧ τ₁ = star τ₂ ∧
       J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
         (fun t => j6EinsteinLTConn Λ₁ g₁ F₁ (γ₁ y₁ k₁ t) (deriv (γ₁ y₁ k₁) t))
         (fun t => P_LT1 y₁ k₁ t) ∧
       J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
         (fun t => j6EinsteinLTConn (star Λ₁) g₂ F₂ (γ₂ y₂ k₂ t) (deriv (γ₂ y₂ k₂) t))
         (fun t => P_LT2 y₂ k₂ t) ∧
       (∀ t : ℂ, ‖t‖ < Tm →
         let ω₁ := j6FrameConn g₁ F₁ (γ₁ y₁ k₁ (star t)) (deriv (γ₁ y₁ k₁) (star t))
         let ω₂ := j6FrameConn g₂ F₂ (γ₂ y₂ k₂ t) (deriv (γ₂ y₂ k₂) t)
         SpinConnectionAlgebra.alpha ω₂ = (SpinConnectionAlgebra.beta ω₁).map star ∧
         SpinConnectionAlgebra.beta ω₂ = (SpinConnectionAlgebra.alpha ω₁).map star ∧
         i3SolderMat ((F₂ (γ₂ y₂ k₂ t))⁻¹.mulVec (deriv (γ₂ y₂ k₂) t)) =
           (i3SolderMat ((F₁ (γ₁ y₁ k₁ (star t)))⁻¹.mulVec
             (deriv (γ₁ y₁ k₁) (star t)))).conjTranspose)) →
     J6CurvedLorentzPairedCocycle O₁
       (j2RayLTTransition L_F1 F₁ γ₁ P_LT1 Tm e φ₁)
       (j2RayLTTransition L_F2 F₂ γ₂ P_LT2 Tm e φ₂)
       σ_ch ι_ray))

end ProjectiveTwistorEinsteinGerms.Cards

end
