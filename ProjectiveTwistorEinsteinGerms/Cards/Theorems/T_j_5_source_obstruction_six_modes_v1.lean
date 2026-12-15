module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_1_normal_spin_and_lorentz_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_clock_correction_v1

/-!
# Proposition J.5: Source Obstruction, Actual Mismatch Identification, and Six Flat Scale Modes
(`T_j_5_source_obstruction_six_modes_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Appendix J.4 / Proposition J.5** (the v1.1 manuscript, L5240–5266)
with ZERO division by `Λ`:

1. **Flat-space kernel of `Hess_0 f = 0` and six flat tractor initial values (L5265)**:
   - On any connected open neighborhood `U` of `0` in `MPt`, an analytic function `f : MPt → ℂ`
     satisfies `j5FlatHess0 f = 0` on `U` iff there exist unique `(a, b, γ)` with
     `f = j5FlatScaleMode a b γ` on `U`.
   - Exact flat Laplacian `Δ_η q = 8`, `Δ_η (j5FlatScaleMode a b γ) = 8 γ`, flat tractor
     prolongation `normalProlongationI η (j5FlatScaleMode a b γ) 0 = j5FlatTractorInit a b γ = (a, b^♯, -2 γ)`,
     flat parallelism `j1NormalTractorDefect η (j5FlatScaleMode a b γ) = 0`, and first-order
     variation `δλ = -6 δρ = 12 γ` around the flat unit residue `(1, 0, 0)` uniquely fixing all
     six modes `(a, b, γ)` from value `a`, four gradients `b`, and numerical shift `δλ` via
     `γ = δλ / 12` (zero division by `Λ`).
2. **Order-`N + 1` six-mode and quadratic scale responses (L5265 & `T_5_ft13`)**:
   - Perturbing a flat-residue density `d₁` by `ε^(N + 1) * j5FlatScaleMode a b γ` preserves the
     `(N + 1)`-jet of `generationTraceFreeSchouten` everywhere on `U`, preserves the `N`-jet of
     `generationEinsteinTrace`, and shifts `[ε^(N + 1)] generationEinsteinTrace` by `+12 γ`.
   - Setting `γ = (λ_target - λ_*) / 12` hits any prescribed target coefficient `λ_target` at `x = 0`
     without dividing by `Λ`.
3. **Actual flat-residue trial stage: J.1 middle defect = `P^{trial,∘}` = Hessian quotient class
   `o_m` / `L_m` matching D.9 mismatch `(G_i ∘ Φ_{ij})⁻¹ r_{ij} = e_1 - T_{ij} e_1` (L5240–5264)**:
   - On any non-circular §5 trial stage `HasNonCircularSec5TrialStageAt P a E N p`, evaluating the
     J.1 normal-tractor defect on the actual trial metric `g_trial ε` with provisional density
     `σ = 1` yields top slot `0`, lowered middle slot `generationTraceFreeSchouten (g_trial ε)`,
     bottom slot `-(1/4) ∂_a J_{trial}`, highest raised middle coefficient
     `η^{mb} [ε^(N + 1)] P^{trial,∘}_{ab}`, and exact spatial Taylor polynomial readout matching
     `A_m = ft3TrialSchoutenOf N g_trial m`.
   - On every overlap `(i, j)`, the D.9 adapted mismatch `(G_i ∘ Φ_{ij})⁻¹ r_{ij} = e_1 - T_{ij} e_1
     = ![1 - T 0 0, -T 1 0]` and clock-derivative mismatch recover `trialActualDefectAtOrder`.
   - On a common radius `R_rad > 1`, `h5TrialClockCochain = trialActualDefectCochain = h5D9Cochain`
     connects via `wTrialPrimitive A_m.1` to `[A_m] = (E.stage (N + 1) p).opticalClass m` with
     `d5SymbolD m [A_m] = 0`, uniquely determines the zero-record inverse correction
     `-d5L m cls + d5Iota m Z`, and satisfies `H5D9CorrectionAt`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Proposition J.5 (manuscript L5240–5266): flat-space six-mode classification & tractor initial
values, arbitrary-order quadratic scale response without dividing by `Λ`, and actual flat-residue
trial identification between the J.1 normal-tractor middle defect, D.9 mismatch, and `o_m`/`L_m`
correction. -/
def T_j_5_source_obstruction_six_modes_v1 : Prop :=
  -- (1) Flat-space kernel of Hess_0 f = 0, six scale modes, flat tractor initial values, and δλ = 12 γ
  ((∀ (U : Set MPt) (f : MPt → ℂ),
      IsOpen U → IsConnected U → (0 : MPt) ∈ U → AnalyticOnNhd ℂ f U →
      ((∀ x ∈ U, ∀ a b : Index, j5FlatHess0 f x a b = 0) ↔
        ∃ (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ), ∀ x ∈ U, f x = j5FlatScaleMode a b γ x)) ∧
   (∀ (U : Set MPt) (a₁ a₂ : ℂ) (b₁ b₂ : MPt →L[ℂ] ℂ) (γ₁ γ₂ : ℂ),
      IsOpen U → (0 : MPt) ∈ U →
      (∀ x ∈ U, j5FlatScaleMode a₁ b₁ γ₁ x = j5FlatScaleMode a₂ b₂ γ₂ x) →
      a₁ = a₂ ∧ b₁ = b₂ ∧ γ₁ = γ₂) ∧
   (∀ x : MPt, normalLaplacian (fun _ => FixedTangent.metric) j5FlatQuad x = 8) ∧
   (∀ (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt),
      normalLaplacian (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) x = 8 * γ ∧
      normalProlongationI (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) x =
        trVec (j5FlatScaleMode a b γ x) (j5FlatSharp b + (2 * γ) • x) (-2 * γ) ∧
      ∀ v : MPt, j1NormalTractorDefect (fun _ => FixedTangent.metric)
        (j5FlatScaleMode a b γ) x v = 0) ∧
   (∀ (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ),
      normalProlongationI (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) 0 =
        j5FlatTractorInit a b γ ∧
      (∀ t : ℂ,
        normalProlongationLambda (fun _ => FixedTangent.metric)
          (fun x => 1 + t * j5FlatScaleMode a b γ x) 0 =
        12 * γ * t +
          t ^ 2 * (12 * a * γ - 3 * metricPair FixedTangent.metric (j5FlatSharp b) (j5FlatSharp b))) ∧
      deriv (fun t : ℂ =>
        normalProlongationLambda (fun _ => FixedTangent.metric)
          (fun x => 1 + t * j5FlatScaleMode a b γ x) 0) 0 = 12 * γ) ∧
   (∀ (a₀ : ℂ) (b₀ : MPt →L[ℂ] ℂ) (dLam : ℂ),
      ∃! p : ℂ × (MPt →L[ℂ] ℂ) × ℂ,
        j5FlatScaleMode p.1 p.2.1 p.2.2 0 = a₀ ∧
        fderiv ℂ (j5FlatScaleMode p.1 p.2.1 p.2.2) 0 = b₀ ∧
        deriv (fun t : ℂ =>
          normalProlongationLambda (fun _ => FixedTangent.metric)
            (fun x => 1 + t * j5FlatScaleMode p.1 p.2.1 p.2.2 x) 0) 0 = dLam)) ∧
  -- (2) Arbitrary order-(N + 1) six-mode and quadratic scale response (zero division by Λ)
  ((∀ {U : Set MPt}, IsOpen U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField}
      (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ),
      (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
      (∀ x ∈ U, ∀ i j : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 i j) (0, x)) →
      (∀ x ∈ U, d₁ 0 x = 1) →
      (∀ x ∈ U, A 0 x = FixedTangent.metric) →
      let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * j5FlatScaleMode a b γ x
      let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
      let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
      (∀ x ∈ U, ∀ i j : Index,
        jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x i j) =
          jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x i j)) ∧
      (∀ x ∈ U,
        jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
          jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
        ampTaylorCoeff (fun ε =>
          generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) =
          12 * γ)) ∧
   (∀ {U : Set MPt}, IsOpen U → (0 : MPt) ∈ U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField}
      (lamTarget : ℂ),
      (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
      (∀ x ∈ U, ∀ i j : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 i j) (0, x)) →
      (∀ x ∈ U, d₁ 0 x = 1) →
      (∀ x ∈ U, A 0 x = FixedTangent.metric) →
      let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
      let lamStar : ℂ := ampTaylorCoeff (fun ε => generationEinsteinTrace (g₁ ε) 0) (N + 1)
      let γ : ℂ := (lamTarget - lamStar) / 12
      let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * (γ * j5FlatQuad x)
      let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
      (∀ x ∈ U, ∀ i j : Index,
        jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x i j) =
          jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x i j)) ∧
      ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) 0) (N + 1) = lamTarget)) ∧
  -- (3) Actual flat-residue §5 trial stage: J.1 middle defect = P^{trial,∘} = Hessian quotient
  --     class matching D.9 mismatch (G_i ∘ Φ_{ij})⁻¹ r_{ij} = e_1 - T_{ij} e_1 and o_m / L_m
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
      HasNonCircularSec5TrialStageAt P a E N p →
      let C := E.trial N p
      let R := E.trialReadout N p
      let R' := strictTrialRebundle C R
      let L := R'.lift
      let g_trial := R.lift.rawMetric
      -- (3a) Exact J.1 normal-tractor defect on g_trial with provisional density σ = 1
      (∃ r_pt : ℝ, 0 < r_pt ∧
        (∀ x ∈ Metric.ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a₁ b₁ : Index,
          j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1) 0 = 0 ∧
          j1LowerMu (g_trial ε x)
            (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) b₁ =
            generationTraceFreeSchouten (g_trial ε) x a₁ b₁ ∧
          j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1) 5 =
            -(1 / 4 : ℂ) * coordPartial a₁ (normalSchoutenTrace (g_trial ε)) x) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ m : Index,
          ampTaylorCoeff (fun ε =>
            trMu (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) m) (N + 1) =
            ∑ b : Index, FixedTangent.metricInverse m b *
              ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b) (N + 1)) ∧
        (∀ n : ℕ,
          let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial (n + 2)
          ∀ a₁ b₁ : Index, ∀ v : MPt,
            MvPolynomial.eval v (A_m.1 a₁ b₁) =
              ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
                j1LowerMu (g_trial ε (t • v))
                  (j1NormalTractorDefect (g_trial ε) (fun _ => 1) (t • v) (Pi.single a₁ 1)) b₁) n)
                (N + 1))) ∧
      -- (3b) D.9 target-minus-source mismatch (G_i ∘ Φ_{ij})⁻¹ r_{ij} = e_1 - T_{ij} e_1 & clock
      (∀ i j : K5Chart, ∀ z ∈ C.overlap i j,
        (∀ᶠ ε in 𝓝 (0 : ℂ),
          let φ := h5TrialPointMap L ε i j
          let si := h5TrialState L ε j
          let sj := h5TrialState L ε i
          let B := finiteSourceOpticalMatrix L ε i j
          let T := p57Adapt φ si sj B z
          pI1TrialDefect φ si sj B z = finiteSourceOpticalDefect L ε i j z ∧
          pI1AdaptedDefect φ si sj B z = ![1, 0] - T.mulVec ![1, 0] ∧
          pI1AdaptedDefect φ si sj B z = ![1 - T 0 0, -T 1 0]) ∧
        ∀ b : Fin 2,
          jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
          (-1 / 2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N + 1) =
            trialActualDefectAtOrder N R' i j z b) ∧
      -- (3c) Hessian quotient class, o_m / L_m inverse Δc = -L_m a_m + ι Z, and executed correction
      (∃ R_rad : ℝ, 1 < R_rad ∧
        (∀ m : ℕ,
          h5TrialClockCochain C R R_rad m = trialActualDefectCochain N R' m ∧
          h5TrialClockCochain C R R_rad m = h5D9Cochain C R R_rad m) ∧
        (∀ n : ℕ,
          let m := n + 2
          let r_m := h5D9Cochain C R R_rad m
          let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
          ∃ (hr : WKernelZ1 R_rad m r_m) (E_iso : WWeightedH1 R_rad m ≃ₗ[ℂ] D5Q m),
            let cls : D5Q m := E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R_rad m))
            (∀ (r : wKernelCocycles R_rad m) (A : d5SymTF n) (u : WChart0),
              WConnects R_rad m r A.1 u →
                E_iso (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
            WConnects R_rad m (⟨r_m, hr⟩ : wKernelCocycles R_rad m)
              A_m.1 (wTrialPrimitive A_m.1) ∧
            cls = Submodule.Quotient.mk A_m ∧
            cls = (E.stage (N + 1) p).opticalClass m ∧
            d5SymbolD m cls = 0 ∧
            ∀ Z : D5W m,
              d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧
              d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
              ∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z →
                c = -d5L m cls + d5Iota m Z) ∧
        H5D9CorrectionAt P a E N p R_rad (h5D9Cochain C R R_rad)))

end ProjectiveTwistorEinsteinGerms.Cards

end
