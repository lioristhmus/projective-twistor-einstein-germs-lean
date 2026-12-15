module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_raywise_local_twistor_v1

/-!
# Proposition J.4: Optical Two-Plane, Cauchy Pairing, Completed Projective Optical Pencil over Local Algebras, and Admitted Affine Slice (`T_j_4_optical_point_pencil_and_affine_slice_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Proposition J.4** (the v1.1 manuscript, L5182–5233) with ZERO
division by `Λ`, `c`, or curvature:

1. **Optical two-plane `V_γ = span(X, D_k X)` along a retained short null ray (NO Einstein
   assumption, `eq:gg-same-optical-plane`, L5194–5201):**
   - `D_k X = (0, k, 0)`, `D_k^2 X = -P(k, k) X` with `P(k, k) = Ric(k, k) / 2`;
   - `V_γ` is parallel, rank-2 (linearly independent), and totally null under `trFormAt`;
   - Realized on every retained short null ray `η = γ (hitBase c w) (canonDir F c w)` from
     `IsHitFlowData` with `P(k, k) = κ_M = opticalPotential M` via `T_5_3_selected_physical_jacobi_graph`.
2. **Canonical Cauchy isomorphism `V_γ^* ≃ ℰ_{J,γ}` sending `X(u) ↔ ε_u` and stored clock
   reparametrization `t = f(u)` (`eq:gg-same-optical-cauchy-comparison`, L5201–5207):**
   - Exact equivalence between parallel functionals `λ ∈ V_γ^*` and optical solutions `y ∈ ℰ_{J,γ}`
     matching value and slope on a transverse slice (with fundamental matrix `F`, `det F = 1`,
     existence & uniqueness for every initial Cauchy datum `(y₀, p₀)`);
   - Stored clock reparametrization `t = f(u)` with `r = (f')^{-1/2}`, `r² f' = 1`,
     `κ_{S∘f} = (f')² κ_S∘f + {f, u} / 2`, unit-determinant Cauchy matrix preserving the Wronskian,
     and Einstein specialization `y = density * (a + b * time)`.
3. **Exact exterior-square matrices `ℱ_spin(X)` and `ℱ_spin(D_k X)` (`eq:gg-same-point-pencil-matrices`,
   L5208–5218):**
   - `ℱ_spin(X) = [[J, 0], [0, 0]]`, `ℱ_spin(D_k X) = [[0, -i J μ], [-i μᵀ J, 0]]`, point plane
     `ker ℱ_spin(X) = S'_x`, and finite pencil kernel `{(i z μ v, v) : v ∈ S'_x}`.
4. **Completed projective optical pencil over ANY local commutative `ℂ`-algebra `R` (covering `ℂ`
   and finite Taylor truncations `JetAlgebra M = ℂ[ε]/(ε^{M+1})`, L5217–5222):**
   - Null factorization `μ = k α` from `det μ = 0` + unit entry with explicit basis `(e, w)` of `R²`;
   - For every primitive homogeneous pair `[a : b]`: `K_{[a:b]} = R(0, e) ⊕ R(i b k, a w)` is a
     rank-2 free direct summand with vanishing Pfaffian and unit `2 × 2` minor;
   - Common line `ℓ_γ = 0 ⊕ R e = K_{[1:0]} ⊓ K_{[0:1]}`, span `h_γ = R k ⊕ S' = K_{[1:0]} ⊔ K_{[0:1]}`,
     bijective completed pencil `ℙ¹(R) ≃ {K : ℓ_γ ⊂ K ⊂ h_γ}`, `[1:0] ↦ S'_x = ker ℱ_spin(X)`;
   - Exact commutation with arbitrary `ℂ`-algebra homomorphisms `R →ₐ[ℂ] S` and finite Taylor
     truncation `j4JetMat M` of holomorphic null families into `JetAlgebra M`.
5. **Admitted affine slice `A_s = {v ∈ V_γ : H(I, v) = 1}`, compact evaluation `j_s = X / σ ↔ ε / σ`,
   Wronskian translation, calibrated companion `t_i = σ_i τ_i`, sky gluing, moving affine transitions
   `τ_j = c_{ij}(y)⁻¹ τ_i + a_{ij}(y)`, slice-independence, and finite jets
   `j^N(t_i / σ_i) = j^N(t_i) j^N(σ_i)⁻¹` (`eq:gg-same-infinity-affine-slice`, L5223–5233).**
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix

/-- Proposition J.4 (manuscript L5182–5233): optical two-plane `V_γ = span(X, D_k X)`, canonical
Cauchy isomorphism `V_γ^* ≃ ℰ_{J,γ}` with stored-clock covariance, exterior-square pencil matrices,
completed projective optical pencil over arbitrary local commutative `ℂ`-algebras `R` (including
`JetAlgebra M`), and admitted affine slice `A_s` matching the supplied compact torsor, moving
affine transitions, complete-sky gluing, slice-independence, and finite jets. -/
def T_j_4_optical_point_pencil_and_affine_slice_v1 : Prop :=
  -- (1) Optical two-plane V_γ = span(X, D_k X): parallel, rank-2, totally null (NO Einstein assumption)
  ((∀ (g : MetricField) (η : ℂ → Point) (D : Set ℂ),
      IsOpen D →
      (∀ t ∈ D,
        deriv η t ≠ 0 ∧
        metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧
        HasDerivAt (deriv η) (-christoffelAction g (η t) (deriv η t) (deriv η t)) t) →
      ∀ t ∈ D,
        let k := deriv η t
        let κ := metricPair (normalSchouten g (η t)) k k
        j4CurveTractorD g η (fun _ => trX) t = trTheta k ∧
        j4CurveTractorD g η (fun s => trTheta (deriv η s)) t = (-κ) • trX ∧
        κ = (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
          (ordinaryMetricInverse g) (η t))) k k ∧
        LinearIndependent ℂ (![trX, trTheta k] : Fin 2 → Fin 6 → ℂ) ∧
        Module.finrank ℂ (j4OpticalPlane k) = 2 ∧
        (∀ u ∈ j4OpticalPlane k, ∀ v ∈ j4OpticalPlane k, trFormAt (g (η t)) u v = 0) ∧
        (∀ a b : ℂ → ℂ, DifferentiableAt ℂ a t → DifferentiableAt ℂ b t →
          j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t =
            (deriv a t - κ * b t) • trX + (deriv b t + a t) • trTheta k ∧
          j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t ∈
            j4OpticalPlane k)) ∧
   (∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
      IsHitFlowData g F γ ρ R K T →
      ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c →
      let η := γ (hitBase c w) (canonDir F c w)
      ∃ (H : ℂ → Matrix Index Index ℂ)
        (Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ),
        let E : ℂ → Fin 2 → Point := fun t j => (H t).col (1, j)
        let Rκ : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
          fun t => opticalScreenCurvature g (η t) (deriv η t) (E t)
        let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => (Y t)⁻¹ * Z t
        0 < δ ∧ δ ≤ T ∧
        (∀ t : ℂ, ‖t‖ < T →
          (H t).col (0, 0) = deriv η t ∧ (H t).det ≠ 0 ∧
          (H t).transpose * g (η t) * H t =
            Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
          (∀ a b : Fin 2, metricPair (g (η t)) (E t a) (E t b) = if a = b then 1 else 0) ∧
          (∀ a : Fin 2, metricPair (g (η t)) (deriv η t) (E t a) = 0) ∧
          (∀ i : Index, HasDerivAt (fun s => (H s).col i)
            (-christoffelAction g (η t) (deriv η t) ((H t).col i)) t) ∧
          (Rκ t).transpose = Rκ t) ∧
        IsNormalizedScreenJacobiPair T Rκ Y V Z W ∧
        (∀ i j : Fin 2, DifferentiableOn ℂ (fun t => Rκ t i j) (Metric.ball (0 : ℂ) T)) ∧
        ∀ t : ℂ, ‖t‖ < δ →
          (Y t).det ≠ 0 ∧ (M t).transpose = M t ∧
          AnalyticAt ℂ (fun s i j => M s i j) t ∧ (matDeriv 1 M t).det ≠ 0 ∧
          (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((M t).mulVec b)) ∧
          matrixSchwarzian M t = ((Y t)⁻¹ * Rκ t * Y t).transpose ∧
          deriv η t ≠ 0 ∧
          metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧
          j4CurveTractorD g η (fun _ => trX) t = trTheta (deriv η t) ∧
          j4CurveTractorD g η (fun s => trTheta (deriv η s)) t = (-opticalPotential M t) • trX ∧
          metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) = opticalPotential M t ∧
          opticalPotential M t = (1 / 2 : ℂ) * (Rκ t).trace ∧
          Module.finrank ℂ (j4OpticalPlane (deriv η t)) = 2 ∧
          ∀ u ∈ j4OpticalPlane (deriv η t), ∀ v ∈ j4OpticalPlane (deriv η t),
            trFormAt (g (η t)) u v = 0)) ∧
  -- (2) Canonical Cauchy isomorphism V_γ^* ≃ ℰ_{J,γ} (X(u) ↔ ε_u) and stored clock t = f(u)
  ((∀ (κ : ℂ → ℂ) (D : Set ℂ),
      (∀ lam : ℂ → Fin 2 → ℂ, J4IsParallelOpticalFunctional κ D lam →
        IsRayOpticalSolution κ D (fun t => lam t 0) ∧
        ∀ t ∈ D, deriv (fun s => lam s 0) t = lam t 1 ∧
          opticalCauchyJet (fun s => lam s 0) t = lam t) ∧
      (∀ y : ℂ → ℂ, IsRayOpticalSolution κ D y →
        J4IsParallelOpticalFunctional κ D (opticalCauchyJet y) ∧
        ∀ t ∈ D, opticalCauchyJet y t 0 = y t)) ∧
   (∀ (κ : ℂ → ℂ) (t0 : ℂ), AnalyticAt ℂ κ t0 →
      ∃ (δ : ℝ) (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        0 < δ ∧ F t0 = 1 ∧
        (∀ t ∈ Metric.ball t0 δ, (F t).det = 1) ∧
        (∀ y0 p0 : ℂ,
          let lam : ℂ → Fin 2 → ℂ := fun t => (F t).mulVec ![y0, p0]
          let y : ℂ → ℂ := fun t => lam t 0
          J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam ∧
          IsRayOpticalSolution κ (Metric.ball t0 δ) y ∧
          y t0 = y0 ∧ deriv y t0 = p0 ∧
          (∀ lam' : ℂ → Fin 2 → ℂ, J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam' →
            lam' t0 = ![y0, p0] → ∀ t ∈ Metric.ball t0 δ, lam' t = lam t) ∧
          (∀ y' : ℂ → ℂ, IsRayOpticalSolution κ (Metric.ball t0 δ) y' →
            y' t0 = y0 → deriv y' t0 = p0 → ∀ t ∈ Metric.ball t0 δ, y' t = y t))) ∧
   (∀ (S : ℂ → Fin 2 → Fin 2 → ℂ) (f r y_t : ℂ → ℂ) (u : ℂ),
      AnalyticAt ℂ S (f u) → AnalyticAt ℂ f u → AnalyticAt ℂ r u → AnalyticAt ℂ y_t (f u) →
      deriv f u ≠ 0 → (matDeriv 1 S (f u)).det ≠ 0 → r u ≠ 0 →
      (∀ᶠ s in 𝓝 u, r s ^ 2 * deriv f s = 1) →
      let y_u : ℂ → ℂ := fun s => r s * y_t (f s)
      opticalPotential (S ∘ f) u =
        (deriv f u) ^ 2 * opticalPotential S (f u) + (1 / 2 : ℂ) * scalarSchwarzian f u ∧
      (j4ClockChangeMatrix r f u).det = 1 ∧
      (∀ a b : Fin 2 → ℂ,
        opticalJetWedge ((j4ClockChangeMatrix r f u).mulVec a)
          ((j4ClockChangeMatrix r f u).mulVec b) = opticalJetWedge a b) ∧
      opticalCauchyJet y_u u = (j4ClockChangeMatrix r f u).mulVec (opticalCauchyJet y_t (f u)) ∧
      iteratedDeriv 2 y_u u + opticalPotential (S ∘ f) u * y_u u =
        (r u * deriv f u ^ 2) * (iteratedDeriv 2 y_t (f u) + opticalPotential S (f u) * y_t (f u))) ∧
   (∀ (S M : ℂ → Fin 2 → Fin 2 → ℂ) (time density : ℂ → ℂ) (m u a b : ℂ),
      AnalyticAt ℂ M (time u) → (matDeriv 1 M (time u)).det ≠ 0 →
      opticalPotential M (time u) = 0 → (S =ᶠ[𝓝 u] M ∘ time) →
      AnalyticAt ℂ time u → AnalyticAt ℂ density u → density u ≠ 0 → m ≠ 0 →
      (∀ᶠ s in 𝓝 u, HasDerivAt time ((m * (density s) ^ 2)⁻¹) s) →
      let y := fun s => density s * (a + b * time s)
      HasDerivAt y (deriv y u) u ∧ HasDerivAt (deriv y) (-(opticalPotential S u * y u)) u)) ∧
  -- (3) Exact exterior-square matrices ℱ_spin(X) and ℱ_spin(D_k X) and finite pencil kernel over ℂ
  (i3ExteriorSquareOfTractor trX = i3Block4 i3SympJ 0 0 0 ∧
   (∀ k : Point,
      i3ExteriorSquareOfTractor (trTheta k) =
        i3Block4 0 ((-Complex.I) • (i3SympJ * i3SolderMat k))
          ((-Complex.I) • ((i3SolderMat k).transpose * i3SympJ)) 0) ∧
   (∀ (a b : ℂ) (k : Point),
      a • i3ExteriorSquareOfTractor trX + b • i3ExteriorSquareOfTractor (trTheta k) =
        j4PencilMat (i3SolderMat k) a b) ∧
   LinearMap.ker (Matrix.toLin' (i3ExteriorSquareOfTractor trX)) = j4PointPlaneOver ℂ ∧
   (∀ k : Point, k ≠ 0 → metricPair FixedTangent.metric k k = 0 →
      j4IsNullWithUnit (i3SolderMat k) ∧
      ∀ z : ℂ,
        (j4PencilKer (i3SolderMat k) 1 z : Set (Fin 4 → ℂ)) =
          {Z | ∃ v : Fin 2 → ℂ, Z = i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v})) ∧
  -- (4) Completed projective optical pencil over ANY local commutative ℂ-algebra R and JetAlgebra M
  ((∀ (R : Type) [CommRing R] (μ : Matrix (Fin 2) (Fin 2) R),
      j4IsNullWithUnit μ →
      ∃ (k α e w : Fin 2 → R),
        j4IsPrimitiveVec2 k ∧ j4IsPrimitiveVec2 α ∧
        μ = j4Outer2 k α ∧
        dotProduct α e = 0 ∧ dotProduct α w = 1 ∧
        (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
        (∀ v : Fin 2 → R, ∃ c : R, v = (dotProduct α v) • w + c • e) ∧
        {v : Fin 2 → R | dotProduct α v = 0} = (Submodule.span R {e} : Set (Fin 2 → R))) ∧
   (∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R]
      (k α e w : Fin 2 → R),
      j4IsPrimitiveVec2 k →
      dotProduct α e = 0 → dotProduct α w = 1 →
      (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 →
      let μ := j4Outer2 k α
      (∀ (a b : R), j4IsPrimitivePair a b →
        j4PencilKer μ a b = Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a b} ∧
        LinearIndependent R (![j4PencilGen1 e, j4PencilGen2 k w a b] : Fin 2 → Fin 4 → R) ∧
        (∃ Q : Submodule R (Fin 4 → R), IsCompl (j4PencilKer μ a b) Q) ∧
        i3Pfaffian4Over (j4PencilMat μ a b) = 0 ∧
        (∃ r s : Fin 2 → Fin 4, IsUnit ((j4PencilMat μ a b).submatrix r s).det) ∧
        j4PencilLineOver e ≤ j4PencilKer μ a b ∧
        j4PencilKer μ a b ≤ j4PencilHyperplaneOver k e w) ∧
      j4PencilKer μ 1 0 = j4PointPlaneOver R ∧
      j4PencilKer μ 0 1 = Submodule.span R {j4PencilGen1 e, j2Vec4Over k 0} ∧
      j4PencilKer μ 1 0 ⊓ j4PencilKer μ 0 1 = j4PencilLineOver e ∧
      j4PencilKer μ 1 0 ⊔ j4PencilKer μ 0 1 = j4PencilHyperplaneOver k e w ∧
      (∀ (a₁ b₁ a₂ b₂ : R), j4IsPrimitivePair a₁ b₁ → j4IsPrimitivePair a₂ b₂ →
        (j4PencilKer μ a₁ b₁ = j4PencilKer μ a₂ b₂ ↔
          ∃ u : Rˣ, a₂ = (u : R) * a₁ ∧ b₂ = (u : R) * b₁)) ∧
      (∀ K : Submodule R (Fin 4 → R),
        j4IsIntermediatePencilPlane k e w K ↔
          ∃ a b : R, j4IsPrimitivePair a b ∧ K = j4PencilKer μ a b)) ∧
   (∀ (R S : Type) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
      (f : R →ₐ[ℂ] S) (μ : Matrix (Fin 2) (Fin 2) R) (k w e : Fin 2 → R) (a b : R),
      (j4PencilMat μ a b).map f = j4PencilMat (μ.map f) (f a) (f b) ∧
      (fun i => f (j4PencilGen1 e i)) = j4PencilGen1 (fun j => f (e j)) ∧
      (fun i => f (j4PencilGen2 k w a b i)) =
        j4PencilGen2 (fun j => f (k j)) (fun j => f (w j)) (f a) (f b)) ∧
   (∀ (M : ℕ) (μ_fam : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j : Fin 2, AnalyticAt ℂ (fun ε => μ_fam ε i j) 0) →
      (∀ᶠ ε in 𝓝 (0 : ℂ), (μ_fam ε).det = 0) →
      μ_fam 0 ≠ 0 →
      j4IsNullWithUnit (j4JetMat M μ_fam) ∧
      (j4JetMat M μ_fam).map (Amplitude.residue M) = μ_fam 0 ∧
      ∀ a b : Amplitude.JetAlgebra M,
        (j4PencilMat (j4JetMat M μ_fam) a b).map (Amplitude.residue M) =
          j4PencilMat (μ_fam 0) (Amplitude.residue M a) (Amplitude.residue M b))) ∧
  -- (5) Admitted affine slice A_s, Wronskian translation, calibrated companion t_i = σ_i τ_i,
  --     sky gluing, moving affine transitions, slice-independence, and finite jets j^N(t_i / σ_i)
  ((∀ (gAux : MetricField) (ω : Point → ℂ) (η : ℂ → Point) (D : Set ℂ),
      IsOpen D →
      (∀ t ∈ D,
        (∀ a b : Index, AnalyticAt ℂ (fun y => gAux y a b) (η t)) ∧
        (∀ᶠ y in 𝓝 (η t), ∀ a b : Index, gAux y a b = gAux y b a) ∧
        (gAux (η t)).det ≠ 0 ∧
        AnalyticAt ℂ ω (η t) ∧ ω (η t) ≠ 0 ∧
        DifferentiableAt ℂ η t ∧ deriv η t ≠ 0 ∧
        metricPair (gAux (η t)) (deriv η t) (deriv η t) = 0 ∧
        HasDerivAt (deriv η) (-christoffelAction gAux (η t) (deriv η t) (deriv η t)) t) →
      let I := normalProlongationI gAux ω
      let σ : ℂ → ℂ := fun t => ω (η t)
      (∀ t ∈ D,
        trFormAt (gAux (η t)) (I (η t)) trX = σ t ∧
        trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t)) = deriv σ t ∧
        j4EvalSlicePt (σ t) ∈ j4AffineSlice (gAux (η t)) (I (η t)) (deriv η t)) ∧
      ((∀ t ∈ D, ∀ v : Point, normalTractorD gAux I (η t) v = 0) →
        J4IsParallelOpticalFunctional
          (fun t => metricPair (normalSchouten gAux (η t)) (deriv η t) (deriv η t)) D
          (fun t => ![trFormAt (gAux (η t)) (I (η t)) trX,
            trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t))]))) ∧
   (∀ (ν : ℂ) (s t_c : Fin 2 → ℂ),
      opticalJetWedge s t_c = 1 →
      j4WronskianTrans ν s s = 0 ∧
      j4WronskianTrans ν s t_c = ν ∧
      (∀ a b : ℂ, ∀ v₁ v₂ : Fin 2 → ℂ,
        j4WronskianTrans ν s (a • v₁ + b • v₂) =
          a * j4WronskianTrans ν s v₁ + b * j4WronskianTrans ν s v₂)) ∧
   (∀ (σ t_c : ℂ → ℂ) (u : ℂ),
      DifferentiableAt ℂ σ u → DifferentiableAt ℂ t_c u →
      σ u ≠ 0 → j4Wronskian σ t_c u = 1 →
      j4AffineEvalOnBasis σ t_c u 1 0 = 1 ∧
      j4AffineEvalOnBasis σ t_c u 0 1 = t_c u / σ u ∧
      HasDerivAt (fun s => t_c s / σ s) ((σ u)⁻¹ ^ 2) u) ∧
   (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
      (∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ,
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1 →
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2 →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i) ∧
      (∃ W ∈ 𝓝 (0 : MPt),
        ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
          (e f : Fin 2 → (Fin 5 → ℂ)) (Dom : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
          IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f Dom Sgr →
          let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
          let kappa : ℂ → ℂ := opticalPotential Sgr
          ∀ u0 ∈ Dom, gamma u0 ∈ W →
            ∀ sigma0 : ℂ, sigma0 ≠ 0 → sigma0 ^ 2 * deriv tauRay u0 = 1 →
              ∃ (δ : ℝ) (sigma : ℂ → ℂ),
                0 < δ ∧ Metric.ball u0 δ ⊆ Dom ∧
                AnalyticAt ℂ sigma u0 ∧ sigma u0 = sigma0 ∧
                (∀ u ∈ Metric.ball u0 δ,
                  sigma u ≠ 0 ∧
                  DifferentiableAt ℂ tauRay u ∧
                  DifferentiableAt ℂ sigma u ∧
                  deriv tauRay u = (sigma u)⁻¹ ^ 2 ∧
                  iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
                  iteratedDeriv 2 (fun s => sigma s * tauRay s) u +
                    kappa u * (sigma u * tauRay u) = 0 ∧
                  j4Wronskian sigma (fun s => sigma s * tauRay s) u = 1) ∧
                (∀ (j : ℂ → ℂ) (u1 : ℂ), u1 ∈ Metric.ball u0 δ →
                  (∀ u ∈ Metric.ball u0 δ, HasDerivAt j ((sigma u)⁻¹ ^ 2) u) →
                  j u1 = tauRay u1 →
                  ∀ u ∈ Metric.ball u0 δ, j u = tauRay u ∧ j u = (sigma u * tauRay u) / sigma u)) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
        let y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
        C.tau x ab1 ab2 z j = (C.c i j y)⁻¹ * C.tau x ab1 ab2 z i + C.a i j y ∧
        ∀ (r : ℂ) (σ_i t_i : ℂ → ℂ) (u : ℂ),
          r ≠ 0 → r ^ 2 = C.c i j y →
          DifferentiableAt ℂ σ_i u → DifferentiableAt ℂ t_i u → σ_i u ≠ 0 →
          let σ_j : ℂ → ℂ := fun s => r * σ_i s
          let t_j : ℂ → ℂ := fun s => r⁻¹ * t_i s + (r * C.a i j y) * σ_i s
          j4Wronskian σ_j t_j u = j4Wronskian σ_i t_i u ∧
          t_j u / σ_j u = (C.c i j y)⁻¹ * (t_i u / σ_i u) + C.a i j y) ∧
      (∀ (i j k : ι) (y : Fin 5 → ℂ), y ∈ C.O i j → C.phi i j y ∈ C.O j k →
        C.a i k y = C.a j k (C.phi i j y) + (C.c j k (C.phi i j y))⁻¹ * C.a i j y)) ∧
   (∀ (N : ℕ) (σ_i t_i c_ij a_ij : ℂ → ℂ),
      AnalyticAt ℂ σ_i 0 → AnalyticAt ℂ t_i 0 → AnalyticAt ℂ c_ij 0 → AnalyticAt ℂ a_ij 0 →
      σ_i 0 ≠ 0 → c_ij 0 ≠ 0 →
      IsUnit (jetTrunc N σ_i) ∧
      IsUnit (jetTrunc N c_ij) ∧
      jetTrunc N (fun ε => t_i ε / σ_i ε) * jetTrunc N σ_i = jetTrunc N t_i ∧
      (∀ (uσ uc : (Amplitude.JetAlgebra N)ˣ),
        (uσ : Amplitude.JetAlgebra N) = jetTrunc N σ_i →
        (uc : Amplitude.JetAlgebra N) = jetTrunc N c_ij →
        let τ_i : ℂ → ℂ := fun ε => t_i ε / σ_i ε
        let τ_j : ℂ → ℂ := fun ε => (c_ij ε)⁻¹ * τ_i ε + a_ij ε
        jetTrunc N τ_i = jetTrunc N t_i * (↑uσ⁻¹ : Amplitude.JetAlgebra N) ∧
        jetTrunc N τ_j = (↑uc⁻¹ : Amplitude.JetAlgebra N) * jetTrunc N τ_i + jetTrunc N a_ij)))

end ProjectiveTwistorEinsteinGerms.Cards

end
