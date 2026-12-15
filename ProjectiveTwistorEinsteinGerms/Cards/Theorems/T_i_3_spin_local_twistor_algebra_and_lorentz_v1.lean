module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_i_2_projective_infinity_structure_v1

/-!
# Proposition I.3 (Part A): Rank-Four Local-Twistor Spin Algebra, Sign/Pfaffian Dictionary, Full-Spin Naturality, and Lorentz Slice (`T_i_3_spin_local_twistor_algebra_and_lorentz_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the local-twistor spin
realization, external comparison dictionary, finite-jet preservation, full-spin naturality, and
Lorentz slice fibers of Proposition I.3 (the v1.1 manuscript,
L4853–4968, L4983–4986) without dividing by `Λ` or `c = Λ / 6`:

1. **Covariant exterior-square isomorphism, exact connection identity, and Pfaffian norm
   (`eq:gg-original-infinity-spin-connection`–`eq:gg-original-infinity-exterior-square`):**
   - Adjugate/metric match `i3MatPair (i3SolderMat v) (i3SolderMat w) = metricPair η v w`,
     skew-symmetry and exact linear inverse of `ℱ(σ, μ, ρ)`, and `2 Pf(ℱ(u)) = trForm u u`;
   - Exact covariant derivative `D_v^∧ ℱ(σ, μ, ρ) = ℱ(d_v σ - g(v, μ), ∇_v μ + (c σ + ρ) θ_v, d_v ρ - c g(v, μ))`
     for arbitrary trace-free spin connections `(U, V)` and directly for `ActualSpinConnection`
     on any curved analytic metric frame (`ActualSpinConnection.actual_decomposition`).
2. **Selected infinity tensors, `c ≠ 0` rank-4 vs `c = 0` rank-2 degeneration, and finite Taylor
   ring `JetAlgebra` preservation (`eq:gg-original-infinity-product`):**
   - `I_cov * I_contra = c · 1_4`, `2 Pf(I_cov) = -2 c = -Λ/3`, volume duality, `det = c²`;
   - Rank 4 iff `c ≠ 0`; explicit complementary rank-2 `ker`/`range` splitting at `c = 0`;
   - Uniform preservation over any commutative `ℂ`-algebra `R` and explicit `JetAlgebra 1`
     (`ℂ[ε]/(ε²)`) first-order non-summand witness (`c² = 0` yet `3 × 3` minor `-c ≠ 0`).
3. **Comparison spinor dictionary `ε_P`, calibrated basis map `C = 1_4`, and primary transport
   (`eq:gg-original-infinity-external-spinor-convention`–`eq:gg-original-infinity-external-transport`):**
   - Inverse left-raising / right-lowering and opposite sign of `ε_P^{AB}` vs `FixedTangent.epsilonUpper`;
   - Basis map `C = 1_4` carrying both tensors, volume duality, product `I^P I_P = -λ_P 1_4`,
     and uniqueness of all four `ε_P` arrays when `λ_P ≠ 0`;
   - Exact primary transport equations `∇_v (ω, π)ᵀ = -Ω_v (ω, π)ᵀ`.
4. **Full-spin naturality under `L(g) = diag(A, B⁻ᵀ)` and central sign faithfulness:**
   - Faithful `SL_4(ℂ)` homomorphism intertwining `θ_v`, `Ω_v`, `ℱ(σ, μ, ρ)`, `I_cov`, and `I_contra`,
     with `L(FullSpinGroup.central) = -1_4 ≠ 1_4` acting trivially on `θ_v` and `ℱ`.
5. **Lorentz slice real primed spinor momentum, `U(1)` phase quotient, celestial sphere `S²`,
   `PhysicalFrame` Minkowski identification, Segre real locus, and central spin lift (L4983–4986):**
   - `P_{ab} = conj(π_a) π_b` characterizes the positive null-momentum cone `𝒫_+` with exact
     `U(1)` phase fiber (`ℂ² \ {0} → 𝒫_+`) and positive scaling quotient `𝒫_+ / ℝ_{>0} ≃ S² ⊂ ℝ³`;
   - Exact match with `LorentzWavePair.hermitianSubspace`, `FullSpinLorentz.tensorConjugation`,
     `PhysicalFrame.pointToCoordinates`, Lorentz `SL_2(ℂ)` covariance, and nontrivial central spin lift.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix TensorProduct

/-- Proposition I.3 (Part A): rank-four local-twistor exterior-square connection and Pfaffian
isomorphism, selected infinity tensors and `Λ = 0` / finite-jet degeneration, external spinor
dictionary `ε_P` and primary transport, faithful full-spin naturality, and Lorentz slice
phase-scaled fibers. -/
def T_i_3_spin_local_twistor_algebra_and_lorentz_v1 : Prop :=
  -- (1) Soldering, alternating exterior-square isomorphism, Pfaffian norm, and covariant connection
  ((∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      i3Adjugate2 M = Matrix.adjugate M ∧
      i3MatPair M M = 2 * M.det ∧
      (i3Adjugate2 M).transpose * i3SympJ = i3SympJ * M ∧
      i3SympJ * M + M.transpose * i3SympJ = M.trace • i3SympJ) ∧
   (∀ v w : Point, i3MatPair (i3SolderMat v) (i3SolderMat w) = metricPair FixedTangent.metric v w) ∧
   (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3ExteriorSquareMap σ μ ρ).transpose = -i3ExteriorSquareMap σ μ ρ ∧
      i3Pfaffian4 (i3ExteriorSquareMap σ μ ρ) = σ * ρ + μ.det ∧
      2 * i3Pfaffian4 (i3ExteriorSquareMap σ μ ρ) = 2 * σ * ρ + i3MatPair μ μ) ∧
   (∀ u : Fin 6 → ℂ, 2 * i3Pfaffian4 (i3ExteriorSquareOfTractor u) = trForm u u) ∧
   (∀ K : Matrix (Fin 4) (Fin 4) ℂ, K.transpose = -K →
      let topRight : Matrix (Fin 2) (Fin 2) ℂ := !![K 0 2, K 0 3; K 1 2, K 1 3]
      K = i3ExteriorSquareMap (K 2 3) ((-Complex.I) • (i3SympJ * topRight)) (K 0 1)) ∧
   (∀ (c σ dσ ρ dρ : ℂ) (U V θ μ dμ : Matrix (Fin 2) (Fin 2) ℂ),
      SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree V →
      i3CovExtDeriv (i3FullLTConn c U V θ) (i3ExteriorSquareMap dσ dμ dρ)
          (i3ExteriorSquareMap σ μ ρ) =
        i3ExteriorSquareMap (dσ - i3MatPair θ μ)
          (dμ + U * μ + μ * V.transpose + (c * σ + ρ) • θ)
          (dρ - c * i3MatPair θ μ)) ∧
   (∀ (g inverse : MetricField) (x : Point),
      x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) →
      (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
      ∀ (a : Index),
        let U := ActualSpinConnection.unprimed g inverse x a
        let V := ActualSpinConnection.primed g inverse x a
        SpinConnectionAlgebra.TraceFree U ∧ SpinConnectionAlgebra.TraceFree V ∧
        (∀ μ : Point,
          i3SolderMat ((MetricFrameConnection.frameConnection g inverse x a).mulVec μ) =
            U * i3SolderMat μ + i3SolderMat μ * V.transpose) ∧
        (∀ (c σ dσ ρ dρ : ℂ) (v μ dμ : Point),
          i3CovExtDeriv (i3FullLTConn c U V (i3SolderMat v))
              (i3ExteriorSquareMap dσ (i3SolderMat dμ) dρ)
              (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) =
            i3ExteriorSquareMap (dσ - metricPair FixedTangent.metric v μ)
              (i3SolderMat (dμ + (MetricFrameConnection.frameConnection g inverse x a).mulVec μ +
                (c * σ + ρ) • v))
              (dρ - c * metricPair FixedTangent.metric v μ)) ∧
        (∀ (Λ : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
          i3ExteriorSquareOfTractor (trI Λ) = i3InfinityCov (Λ / 6) ∧
          i3CovExtDeriv (i3FullLTConn (Λ / 6) U V θ) 0 (i3InfinityCov (Λ / 6)) = 0))) ∧
  -- (2) Selected infinity tensors, c ≠ 0 vs c = 0 rank dichotomy, and JetAlgebra preservation
  ((∀ c : ℂ,
      i3ExteriorSquareMap 1 0 (-c) = i3InfinityCov c ∧
      (i3InfinityCov c).transpose = -i3InfinityCov c ∧
      (i3InfinityContra c).transpose = -i3InfinityContra c ∧
      i3InfinityCov c * i3InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      i3InfinityContra c * i3InfinityCov c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      2 * i3Pfaffian4 (i3InfinityCov c) = -2 * c ∧
      (i3InfinityCov c).det = c ^ 2 ∧
      (i3InfinityContra c).det = c ^ 2 ∧
      i3VolumeDual4 (i3InfinityCov c) = i3InfinityContra c ∧
      i3VolumeDual4 (i3InfinityContra c) = i3InfinityCov c ∧
      (c ≠ 0 ↔ IsUnit (i3InfinityCov c).det) ∧
      (c ≠ 0 →
        LinearMap.ker (Matrix.toLin' (i3InfinityCov c)) = ⊥ ∧
        LinearMap.range (Matrix.toLin' (i3InfinityCov c)) = ⊤ ∧
        LinearMap.ker (Matrix.toLin' (i3InfinityContra c)) = ⊥ ∧
        LinearMap.range (Matrix.toLin' (i3InfinityContra c)) = ⊤)) ∧
   (∀ Λ : ℂ, 2 * i3Pfaffian4 (i3InfinityCov (Λ / 6)) = -Λ / 3) ∧
   (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)) =
      LinearMap.range (Matrix.toLin' (i3InfinityContra 0)) ∧
    LinearMap.range (Matrix.toLin' (i3InfinityCov 0)) =
      LinearMap.ker (Matrix.toLin' (i3InfinityContra 0)) ∧
    IsCompl (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)))
      (LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) ∧
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) = 2 ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0))) = 2 ∧
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityContra 0))) = 2 ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityContra 0))) = 2) ∧
   (∀ (R : Type) [CommRing R] [Algebra ℂ R] (c : R),
      i3ExteriorSquareMapOver (1 : R) 0 (-c) = i3InfinityCovOver R c ∧
      i3InfinityCovOver R c * i3InfinityContraOver R c = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      i3InfinityContraOver R c * i3InfinityCovOver R c = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      2 * i3Pfaffian4Over (i3InfinityCovOver R c) = -2 * c ∧
      (i3InfinityCovOver R c).det = c ^ 2 ∧
      (i3InfinityContraOver R c).det = c ^ 2) ∧
   (∀ Λ : ℂ, Λ ≠ 0 →
      let c : Amplitude.JetAlgebra 1 := (Λ / 6 : ℂ) • Amplitude.parameter 1
      let K := i3InfinityCovOver (Amplitude.JetAlgebra 1) c
      c ≠ 0 ∧ c ^ 2 = 0 ∧ K.det = 0 ∧
      2 * i3Pfaffian4Over K = (-Λ / 3 : ℂ) • Amplitude.parameter 1 ∧
      (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 ∧
      (K.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)).det = -c ∧
      ∀ r s : Fin 3 → Fin 4, (K.submatrix r s).det ∈ Ideal.span ({c} : Set (Amplitude.JetAlgebra 1)))) ∧
  -- (3) Comparison spinor dictionary ε_P, basis map C = 1_4, uniqueness, and primary transport
  ((∀ u : Fin 2 → ℂ, i3ExtLower (i3ExtRaise u) = u ∧ i3ExtRaise (i3ExtLower u) = u) ∧
   (∀ A C : Fin 2,
      (∑ B : Fin 2, i3ExtEpsLower A B * i3ExtEpsUpper C B) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) A C ∧
      (∑ B : Fin 2, i3ExtEpsLower A B * i3ExtEpsUpper B C) =
        -(1 : Matrix (Fin 2) (Fin 2) ℂ) A C) ∧
   (i3ExtEpsLower = Matrix.of FixedTangent.epsilonLower ∧
    i3ExtEpsUpper = -Matrix.of FixedTangent.epsilonUpper ∧
    i3ExtEpsUpper ≠ Matrix.of FixedTangent.epsilonUpper) ∧
   (i3ExtBasisMap.det = 1 ∧
    ∀ Λ : ℂ,
      let c := Λ / 6
      let lamP := i3ExtLambdaP Λ
      i3ExtInfinityCov lamP = i3InfinityCov c ∧
      i3ExtInfinityContra lamP = i3InfinityContra c ∧
      i3VolumeDual4 (i3ExtInfinityCov lamP) = i3ExtInfinityContra lamP ∧
      i3VolumeDual4 (i3ExtInfinityContra lamP) = i3ExtInfinityCov lamP ∧
      i3ExtInfinityCov lamP * i3ExtInfinityContra lamP = (-lamP) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
   (∀ lamP a b d : ℂ, lamP ≠ 0 →
      let Kcov := i3Block4 ((lamP * a) • i3SympJ) 0 0 i3SympJ
      let Kcontra := i3Block4 (b • i3SympJ) 0 0 ((lamP * d) • i3SympJ)
      i3VolumeDual4 Kcov = Kcontra →
      Kcov * Kcontra = (-lamP) • (1 : Matrix (Fin 4) (Fin 4) ℂ) →
      a = 1 ∧ b = 1 ∧ d = 1) ∧
   (∀ (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (B' B : Fin 2),
      (∑ A : Fin 2, ∑ A' : Fin 2, t A A' * i3ExtSchoutenSpinor c A A' B B') =
        c * i3Adjugate2 t B' B) ∧
   (∀ (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (ω π : Fin 2 → ℂ),
      i3ExtTransportRHS c t ω π = -(i3SpinConnBlock c t).mulVec (i3TwistorCol ω π))) ∧
  -- (4) Full-spin naturality under L(g) = diag(A, B⁻ᵀ) and central sign faithfulness
  (i3FullSpinMatrix 1 = 1 ∧
   (∀ g h : FullSpinGroup.Spin,
      i3FullSpinMatrix (g * h) = i3FullSpinMatrix g * i3FullSpinMatrix h) ∧
   (∀ g : FullSpinGroup.Spin,
      i3FullSpinMatrix g * i3FullSpinMatrix g⁻¹ = 1 ∧
      i3FullSpinMatrix g⁻¹ * i3FullSpinMatrix g = 1 ∧
      (i3FullSpinMatrix g).det = 1) ∧
   Function.Injective i3FullSpinMatrix ∧
   (∀ (g : FullSpinGroup.Spin) (v : Point),
      i3SolderMat (FullSpinGroup.vectorAction g v) = g.1.val * i3SolderMat v * g.2.val.transpose) ∧
   (∀ (g : FullSpinGroup.Spin) (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
      i3FullSpinMatrix g * i3SpinConnBlock c θ * i3FullSpinMatrix g⁻¹ =
        i3SpinConnBlock c (g.1.val * θ * g.2.val.transpose)) ∧
   (∀ (g : FullSpinGroup.Spin) (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullSpinMatrix g⁻¹).transpose * i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix g⁻¹ =
        i3ExteriorSquareMap σ (g.1.val * μ * g.2.val.transpose) ρ) ∧
   (∀ (g : FullSpinGroup.Spin) (c : ℂ),
      (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov c * i3FullSpinMatrix g⁻¹ = i3InfinityCov c ∧
      i3FullSpinMatrix g * i3InfinityContra c * (i3FullSpinMatrix g).transpose = i3InfinityContra c) ∧
   i3FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
   i3FullSpinMatrix FullSpinGroup.central ≠ 1 ∧
   (∀ v : Point, FullSpinGroup.vectorAction FullSpinGroup.central v = v) ∧
   (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullSpinMatrix FullSpinGroup.central⁻¹).transpose *
        i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix FullSpinGroup.central⁻¹ =
          i3ExteriorSquareMap σ μ ρ)) ∧
  -- (5) Lorentz slice null-momentum cone, U(1) phase fiber, celestial sphere S², and central spin lift
  ((∀ π : Fin 2 → ℂ,
      (i3LorentzNullMom π).conjTranspose = i3LorentzNullMom π ∧
      (i3LorentzNullMom π).det = 0 ∧
      (0 < i3LorentzTrace (i3LorentzNullMom π) ↔ π ≠ 0)) ∧
   (∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      i3IsPosNullMom P ↔ ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ i3LorentzNullMom π = P) ∧
   (∀ π π' : Fin 2 → ℂ, π ≠ 0 →
      (i3LorentzNullMom π' = i3LorentzNullMom π ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ π' = ζ • π)) ∧
   (∀ P : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P →
      i3IsUnitSphere3 (i3CelestialVec P) ∧
      P = ((i3LorentzTrace P : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P)) ∧
   (∀ n : Fin 3 → ℝ, i3IsUnitSphere3 n →
      i3IsPosNullMom (i3MomOfCelestial n) ∧
      i3LorentzTrace (i3MomOfCelestial n) = 1 ∧
      i3CelestialVec (i3MomOfCelestial n) = n) ∧
   (∀ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P₁ → i3IsPosNullMom P₂ →
      (i3CelestialVec P₁ = i3CelestialVec P₂ ↔ ∃ r : ℝ, 0 < r ∧ P₂ = (r : ℂ) • P₁)) ∧
   (∀ π₁ π₂ : Fin 2 → ℂ, π₁ ≠ 0 → π₂ ≠ 0 →
      (i3CelestialVec (i3LorentzNullMom π₁) = i3CelestialVec (i3LorentzNullMom π₂) ↔
        ∃ c : ℂ, c ≠ 0 ∧ π₂ = c • π₁)) ∧
   (∀ π : Fin 2 → ℂ,
      i3PointOfMat (i3LorentzNullMom π) ∈ LorentzWavePair.hermitianSubspace ∧
      FullSpinLorentz.tensorConjugation ((fun a => star (π a)) ⊗ₜ[ℂ] π) =
        (fun a => star (π a)) ⊗ₜ[ℂ] π) ∧
   (∀ P : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P →
      let h := i3LorentzTrace P
      let n := i3CelestialVec P
      PhysicalFrame.pointToCoordinates (i3PointOfMat P) =
        ![(h : ℂ) * PhysicalFrame.halfRoot,
          ((h * n 0 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
          ((h * n 1 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
          ((h * n 2 : ℝ) : ℂ) * PhysicalFrame.halfRoot]) ∧
   (∀ (A : FullSpinGroup.Factor) (π : Fin 2 → ℂ),
      i3SolderMat (FullSpinGroup.vectorAction (FullSpinLorentz.lorentz A)
        (i3PointOfMat (i3LorentzNullMom π))) =
      i3LorentzNullMom (FullSpinGroup.spinorAction (FullSpinLorentz.conjugateFactor A) π)) ∧
   (IsRealLorentzSpin FullSpinGroup.central ∧
    ∀ π : Fin 2 → ℂ, π ≠ 0 →
      (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) = -i3TwistorCol 0 π ∧
      (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) ≠ i3TwistorCol 0 π ∧
      i3LorentzNullMom (-π) = i3LorentzNullMom π))

end ProjectiveTwistorEinsteinGerms.Cards

end
