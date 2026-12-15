module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_raywise_local_twistor_v1

/-!
# Theorem J.2 and Proposition J.3: Raywise Local-Twistor Descent, Infinity Equivalence, Naturality, Normalized 2-Isomorphism Identity, and Central Spin Action (`T_j_2_raywise_local_twistor_descent_and_naturality_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Theorem J.2** (the v1.1 manuscript, L5117–5153) and
**Proposition J.3** (L5157–5173) with ZERO division by `Λ` or `c = Λ / 6`:

1. **Initialized finite matrix ODE transport along short null rays & descended `𝒯_{LT,ray}`
   (Theorem J.2, `eq:gg-ward-descent`, L5121–5129):**
   - Jointly holomorphic existence and uniqueness of `G(q, 0) = 1`, `∂_t G = -Γ G` on a common ball;
   - Trace-zero volume descent (`tr Γ = 0 ⇒ det G = 1`, including `tr(i3FullLTConn) = 0`), exact
     inverse law `P(t, s) P(s, t) = 1`, exact triple composition cocycle `P(t₂, t₃) P(t₁, t₂) = P(t₁, t₃)`,
     uniqueness on convex open ray domains, affine-reparametrization covariance of `J2IsRayMatrixODEOn`,
     and parallel section/covector/2-form descent `q^* 𝒯_{LT,ray} ≃ p^* 𝒯_{LT}`;
   - Genuine hit-chart descent for `j2RayLTTransition` on `IsHitFlowData` / `IsHitTransition`
     (deriving the raywise cocycle and `J2IsDescendedLTBundleCocycle` from ODE uniqueness +
     affine-reparametrization covariance without assuming `P_LT` is a cocycle), evaluation-at-`x`
     trivialization `𝒯_{LT,ray}|_{Q_x} ≃ Q_x × ℂ⁴`, and preservation of the parallel flag `ℓ ⊂ h`
     across hit overlaps and onto curved skies `Q_x` with `ℓ ⊗ Ann(h) ≃ ℒ⁻¹`.
2. **Parallel rank-1/rank-3 flag `ℓ ⊂ h` and complete-sky tautological lines
   (Theorem J.2, `eq:gg-ward-flag-lines`, L5131–5140):**
   - Along an affinely parametrized null geodesic `k^{AA'} = κ^A π^{A'}` with parallel spinors,
     `(0, π_{A'})` and `(κ_A, 0)` are parallel under `i3FullLTConn c U V θ` for ALL `c : ℂ`,
     descending to `ℓ ⊂ h` (`finrank ℓ = 1`, `finrank h = 3`, `finrank Ann(h) = 1`);
   - On the complete sky `Q_x = ℙ¹ × ℙ¹`: `𝒯_{LT,ray}|_{Q_x} ≃ (𝒯_{LT})_x ⊗ 𝒪_{Q_x}`,
     `ℓ|_{Q_x} = 𝒪(0, -1)`, `Ann(h)|_{Q_x} = 𝒪(-1, 0)`, and `ℓ ⊗ Ann(h) ≃ ℒ⁻¹` matching
     `rayKodModel κ π v = κ_A π_{A'} v^{AA'}` and root calibration.
3. **Raywise descent `D_q I = 0` on complete sky `Q_x` ⇔ full `D I = 0` ⇔ `I2IsAdmittedProjectiveInfinity`
   (Theorem J.2, L5142):**
   - Null vectors of any symmetric nondegenerate complex bilinear form on `Point` span `Point`;
   - Exterior-square raywise parallelism `D_v^∧ ℱ = 0` on all null `v` ⇔ full `D^∧ ℱ = 0`;
   - On any regular affine domain `J2IsRegularAffineDomain D`, for the SAME unit density `ω`
     (`ω 0 = D.e0`) and optical root `(D.e0, D.beta0)`: sky-raywise `D_q I = 0` ⇔ null-raywise
     `D_v I = 0` ⇔ full `D I = 0` ⇔ `I2IsAdmittedProjectiveInfinity Λ D` ⇔
     `I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0`, contrasted against arbitrary
     initial-value parallel extension.
4. **Admitted infinity forms `I_cov`, `I_contra`, Pfaffian, volume duality, `Λ ≠ 0` vs `Λ = 0`
   rank dichotomy, and finite-jet `JetAlgebra M` preservation (Theorem J.2, `eq:gg-ward-infinity-pair`,
   L5144–5153):**
   - `I_cov = diag(-c J, J)`, `I_contra = diag(J, -c J)`, `I_cov I_contra = c · 1_4`,
     `2 Pf(I_cov) = -Λ/3`, volume duality, rank 4 iff `Λ ≠ 0` and rank 2 at `Λ = 0`, plus
     commutative `ℂ`-algebra and `JetAlgebra M` preservation (`2 × 2` unit minor, `3 × 3` minors in `(c)`).
5. **Naturality of raywise local-twistor descent under rooted physical comparisons
   `IsRootedOpPhysicalComparisonV1` and composition compatibility (Proposition J.3, L5159, L5172).**
6. **Normalized comparison 2-isomorphism `OpNormalizedCompIsoV2` over the same classical torsor,
   root, and Spin label induces the IDENTITY finite-rank comparison on `𝒯_{LT,ray}`, uses BOTH
   strict translation sheaf and supplied torsor maps, and leaves actual associators
   `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}` untouched (Proposition J.3, `eq:gg-ward-actual-associators`,
   L5161–5172).**
7. **Physical central Spin arrow `(-1, -1)` acts by `-1_4 ≠ 1_4` on `𝒯_{LT,ray}` while acting
   trivially on exterior squares `∧² 𝒯_{LT,ray}`, projective flags `ℓ ⊂ h`, and the even
   Euler-(-2) sector (Proposition J.3, L5159, L5172).**
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem J.2 and Proposition J.3 (manuscript L5117–5173): raywise local-twistor ODE descent,
volume and flag `ℓ ⊂ h`, tautological line pairing `ℓ ⊗ Ann(h) ≃ ℒ⁻¹`, raywise descent equivalence
with `I2IsAdmittedProjectiveInfinity`, admitted infinity forms and finite-jet minors, rooted
physical comparison naturality, identity of normalized comparison 2-isomorphisms with untouched
associators, and faithful central Spin `-1_4` action. -/
def T_j_2_raywise_local_twistor_descent_and_naturality_v1 : Prop :=
  -- (1) Initialized finite matrix ODE transport, trace-zero volume, exact inverse/triple cocycle,
  --     and descended holomorphic SL_4 bundle 𝒯_{LT,ray}
  ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q0 : E)
      (Γ : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ p i j) (q0, (0 : ℂ))) →
      ∃ (G : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r : ℝ),
        J2IsHolomorphicRayTransport q0 r Γ G ∧
        ((∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, (Γ p).trace = 0) →
          ∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, (G p).det = 1) ∧
        ∀ (G' : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r' : ℝ),
          J2IsHolomorphicRayTransport q0 r' Γ G' →
          (∀ p ∈ Metric.ball (q0, (0 : ℂ)) (min r r'), (Γ p).trace = 0) →
          ∀ p ∈ Metric.ball (q0, (0 : ℂ)) (min r r'), G' p = G p) ∧
   (∀ (D : Set ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      IsOpen D → Convex ℝ D →
      J2IsRayMatrixODEOn D Γ G →
      (∀ t ∈ D, (Γ t).trace = 0) →
      let P : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s t => G t * (G s)⁻¹
      (∀ t ∈ D, (G t).det = 1 ∧ G t * (G t)⁻¹ = 1 ∧ (G t)⁻¹ * G t = 1) ∧
      (∀ s ∈ D, J2IsRayMatrixODEFrom D s Γ (fun t => P s t)) ∧
      (∀ s ∈ D, ∀ t ∈ D, (P s t).det = 1 ∧ P t s * P s t = 1) ∧
      (∀ s₁ ∈ D, ∀ s₂ ∈ D, ∀ s₃ ∈ D, P s₂ s₃ * P s₁ s₂ = P s₁ s₃) ∧
      (∀ s0 ∈ D, ∀ H : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
        J2IsRayMatrixODEFrom D s0 Γ H → ∀ t ∈ D, H t = P s0 t) ∧
      (∀ s : ℂ → Fin 4 → ℂ,
        J2IsRayParallelVec D Γ s ↔ ∀ t ∈ D, s t = (G t).mulVec (s 0)) ∧
      (∀ α : ℂ → Fin 4 → ℂ,
        J2IsRayParallelCovec D Γ α ↔ ∀ t ∈ D, α t = Matrix.vecMul (α 0) (G t)⁻¹) ∧
      (∀ K : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
        J2IsRayParallelTwoForm D Γ K ↔
          ∀ t ∈ D, K t = ((G t)⁻¹).transpose * K 0 * (G t)⁻¹) ∧
      (∀ (s α : ℂ → Fin 4 → ℂ),
        J2IsRayParallelVec D Γ s → J2IsRayParallelCovec D Γ α →
        ∀ t ∈ D, dotProduct (α t) (s t) = dotProduct (α 0) (s 0))) ∧
   (∀ (D₁ D₂ : Set ℂ) (Γ₁ Γ₂ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t0 a : ℂ),
      Convex ℝ D₁ → IsOpen D₂ → Convex ℝ D₂ →
      (0 : ℂ) ∈ D₂ → t0 ∈ D₁ → (∀ s ∈ D₂, t0 + a * s ∈ D₁) →
      J2IsRayMatrixODEOn D₁ Γ₁ G₁ →
      (∀ t ∈ D₁, (Γ₁ t).trace = 0) →
      (∀ s ∈ D₂, Γ₂ s = a • Γ₁ (t0 + a * s)) →
      let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s => G₁ (t0 + a * s) * (G₁ t0)⁻¹
      J2IsRayMatrixODEOn D₂ Γ₂ G₂ ∧
      (∀ s ∈ D₂, (Γ₂ s).trace = 0 ∧ (G₂ s).det = 1) ∧
      ∀ H : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
        J2IsRayMatrixODEOn D₂ Γ₂ H → ∀ s ∈ D₂, H s = G₂ s ∧ H s * G₁ t0 = G₁ (t0 + a * s)) ∧
   (∀ (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ),
      SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree V →
      (i3FullLTConn c U V θ).trace = 0) ∧
   (∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (ρ₀ R K T r Tm : ℝ)
      (ι : Type) (e : ι ≃ Bool × Bool)
      (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (A_LT : Point → Point → Matrix (Fin 4) (Fin 4) ℂ)
      (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (L_F : Point → Matrix (Fin 4) (Fin 4) ℂ),
      IsHitFlowData g F γ ρ₀ R K T →
      0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
      IsHitTransition F γ Tm r e φ →
      (∀ y : Point, ‖y‖ < ρ₀ → ∀ v : Point,
        (A_LT y v).trace = 0 ∧ ∀ a : ℂ, A_LT y (a • v) = a • A_LT y v) →
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom R K T)) →
      (∀ x k : Point, ‖x‖ < R → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T)
          (fun t => A_LT (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t)) →
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun y => L_F y a b) (Metric.ball (0 : Point) R)) →
      (∀ y : Point, ‖y‖ < R → (L_F y).det = 1) →
      let U : ι → Set (Fin 5 → ℂ) := fun i => canonChart r (e i)
      let O : ι → ι → Set (Fin 5 → ℂ) := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition L_F F γ P_LT Tm e φ
      (∀ (x k : Point) (τ a : ℂ), ‖x‖ < R → ‖k‖ < K → ‖τ‖ < T →
        ‖γ x k τ‖ < R → ‖a • deriv (γ x k) τ‖ < K →
        (P_LT x k τ).det = 1 ∧
        ∀ s : ℂ, ‖s‖ < T → ‖τ + a * s‖ < T →
          P_LT (γ x k τ) (a • deriv (γ x k) τ) s * P_LT x k τ = P_LT x k (τ + a * s)) ∧
      J2IsDescendedLTBundleCocycle U O φ T_LT ∧
      (∀ x : Point, ‖x‖ < r / 5 →
        let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
          let br := skyBranch F γ Tm r x (a, b) z
          (L_F (hitBase (a, b) br.1))⁻¹ * P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2 * L_F x
        let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
        let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
        (∀ a b : Bool,
          (∀ p q : Fin 4, DifferentiableOn ℂ (fun z => Ex a b z p q)
            {z : ℂ × ℂ | ‖z.1‖ < 5 / 4 ∧ ‖z.2‖ < 5 / 4}) ∧
          ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
            (Ex a b z).det = 1 ∧
            LinearIndependent ℂ (fun m : Fin 4 => (Ex a b z).mulVec (j2SkyTrivialBasis m a b z)) ∧
            ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0) ∧
        (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
          P1P1Same a b z a' b' z' →
          let i := e.symm (a, b)
          let j := e.symm (a', b')
          let w := (skyBranch F γ Tm r x (a, b) z).1
          let w' := (skyBranch F γ Tm r x (a', b') z').1
          w ∈ O i j ∧ φ i j w = w' ∧
          T_LT i j w * Ex a b z = Ex a' b' z' ∧
          ∀ Z : Fin 4 → ℂ, (T_LT i j w).mulVec ((Ex a b z).mulVec Z) = (Ex a' b' z').mulVec Z) ∧
        (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let i := e.symm (false, b)
          let j := e.symm (true, b)
          let w := (skyBranch F γ Tm r x (false, b) z).1
          (T_LT i j w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧
          Matrix.vecMul (α_x false b z) (T_LT i j w)⁻¹ = z.1 • α_x true b (z.1⁻¹, z.2)) ∧
        (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let i := e.symm (a, false)
          let j := e.symm (a, true)
          let w := (skyBranch F γ Tm r x (a, false) z).1
          (T_LT i j w).mulVec (ℓ_x a false z) = z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧
          Matrix.vecMul (α_x a false z) (T_LT i j w)⁻¹ = α_x a true (z.1, z.2⁻¹))) ∧
      (∀ (i j : ι) (w : Fin 5 → ℂ), w ∈ O i j →
        let y_i := hitBase (e i) w
        let k_i := canonDir F (e i) w
        let η := γ y_i k_i
        let τ := hitTime F γ Tm e φ i j w
        let s := hitSpeed F γ Tm e φ i j w
        let κ_i := p1Spinor (e i).1 (w 3)
        let π_i := p1Spinor (e i).2 (w 4)
        let κ_j := p1Spinor (e j).1 ((φ i j w) 3)
        let π_j := p1Spinor (e j).2 ((φ i j w) 4)
        ∀ (D : Set ℂ) (c : ℂ) (U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
          IsOpen D → Convex ℝ D → τ ∈ D →
          J2IsSpinorParallelOn D U_s V_s κ π →
          κ 0 = κ_i → π 0 = π_i →
          j2NullSolder (κ τ) (π τ) = s • j2NullSolder κ_j π_j →
          J2IsRayMatrixODEOn D (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t)))
            (fun t => (L_F (η t))⁻¹ * P_LT y_i k_i t * L_F y_i) →
          (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧
            (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧
            Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
          (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
          j3PullbackTwoForm (T_LT i j w) (i3InfinityCov c) = i3InfinityCov c ∧
          j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra c) = i3InfinityContra c ∧
          ∀ v : MPt,
            j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i))
              (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v =
            (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
      (∀ (x : Point) (a b : Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        let br := skyBranch F γ Tm r x (a, b) z
        let w := br.1
        let s_x := br.2.1
        let τ_x := br.2.2
        let k_x := (F x).mulVec (nullDir (a, b) z)
        let η_x := γ x k_x
        let Ex_ab := (L_F (hitBase (a, b) w))⁻¹ * P_LT x k_x τ_x * L_F x
        let κ_w := p1Spinor a (w 3)
        let π_w := p1Spinor b (w 4)
        ∀ (D : Set ℂ) (c : ℂ) (U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
          IsOpen D → Convex ℝ D → τ_x ∈ D →
          J2IsSpinorParallelOn D U_s V_s κ π →
          κ 0 = p1Spinor a z.1 → π 0 = p1Spinor b z.2 →
          j2NullSolder (κ τ_x) (π τ_x) = s_x • j2NullSolder κ_w π_w →
          J2IsRayMatrixODEOn D (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t)))
            (fun t => (L_F (η_x t))⁻¹ * P_LT x k_x t * L_F x) →
          (Matrix.toLin' Ex_ab '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' Ex_ab '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (Ex_ab⁻¹).transpose '' (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
          Ex_ab.mulVec (j2SkyFlagLineSec a b z) ∈ j2FlagLine π_w ∧
          Matrix.vecMul (j2SkyFlagAnnSec a b z) Ex_ab⁻¹ ∈ j2FlagAnnLine κ_w ∧
          j3PullbackTwoForm Ex_ab (i3InfinityCov c) = i3InfinityCov c ∧
          j3PushforwardContraTwoForm Ex_ab (i3InfinityContra c) = i3InfinityContra c ∧
          ∀ v : MPt,
            j2FlagLinePairing (Ex_ab.mulVec (j2SkyFlagLineSec a b z))
              (Matrix.vecMul (j2SkyFlagAnnSec a b z) Ex_ab⁻¹) v =
            s_x * rayKodModel κ_w π_w v))) ∧
  -- (2) Parallel rank-1 / rank-3 flag ℓ ⊂ h along null geodesics and complete-sky line bundles
  ((∀ (c : ℂ) (κ π : Fin 2 → ℂ),
      (i3SpinConnBlock c (j2NullSolder κ π)).mulVec (j2FlagVec π) = 0 ∧
      Matrix.vecMul (j2FlagCovec κ) (i3SpinConnBlock c (j2NullSolder κ π)) = 0 ∧
      dotProduct (j2FlagCovec κ) (j2FlagVec π) = 0 ∧
      j2FlagLine π ≤ j2FlagHyperplane κ ∧
      (∀ v : MPt, j2FlagLinePairing (j2FlagVec π) (j2FlagCovec κ) v = rayKodModel κ π v)) ∧
   (∀ (D : Set ℂ) (c : ℂ) (U V : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
      J2IsSpinorParallelOn D U V κ π →
      let Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
        fun t => i3FullLTConn c (U t) (V t) (j2NullSolder (κ t) (π t))
      J2IsRayParallelVec D Γ (fun t => j2FlagVec (π t)) ∧
      J2IsRayParallelCovec D Γ (fun t => j2FlagCovec (κ t)) ∧
      ∀ t ∈ D, (Γ t).trace = 0 ∧ j2FlagLine (π t) ≤ j2FlagHyperplane (κ t)) ∧
   (∀ (κ π : Fin 2 → ℂ), κ ≠ 0 → π ≠ 0 →
      Module.finrank ℂ (j2FlagLine π) = 1 ∧
      Module.finrank ℂ (j2FlagHyperplane κ) = 3 ∧
      Module.finrank ℂ (j2FlagAnnLine κ) = 1 ∧
      j2FlagLine π ≤ j2FlagHyperplane κ ∧
      ∀ (a : ℂ), a ≠ 0 →
        j2FlagLine (a • π) = j2FlagLine π ∧
        j2FlagHyperplane (a • κ) = j2FlagHyperplane κ ∧
        j2FlagAnnLine (a • κ) = j2FlagAnnLine κ) ∧
   ((∀ (a b : Bool) (z : ℂ × ℂ),
      LinearIndependent ℂ (fun m : Fin 4 => j2SkyTrivialBasis m a b z) ∧
      j2SkyFlagLineSec a b z ≠ 0 ∧
      j2SkyFlagAnnSec a b z ≠ 0 ∧
      j2SkyFlagLineSec a b z ∈ j2FlagHyperplane (p1Spinor a z.1) ∧
      ∀ v : MPt,
        j2SkyNullCovecSec a b z v = rayKodModel (p1Spinor a z.1) (p1Spinor b z.2) v ∧
        j2SkyNullCovecSec a b z v = metricPair FixedTangent.metric (nullDir (a, b) z) v) ∧
    (∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 →
      j2SkyFlagLineSec false b z = j2SkyFlagLineSec true b (z.1⁻¹, z.2) ∧
      j2SkyFlagAnnSec false b z = z.1 • j2SkyFlagAnnSec true b (z.1⁻¹, z.2) ∧
      ∀ v : MPt, j2SkyNullCovecSec false b z v = z.1 * j2SkyNullCovecSec true b (z.1⁻¹, z.2) v) ∧
    (∀ (a : Bool) (z : ℂ × ℂ), z.2 ≠ 0 →
      j2SkyFlagLineSec a false z = z.2 • j2SkyFlagLineSec a true (z.1, z.2⁻¹) ∧
      j2SkyFlagAnnSec a false z = j2SkyFlagAnnSec a true (z.1, z.2⁻¹) ∧
      ∀ v : MPt, j2SkyNullCovecSec a false z v = z.2 * j2SkyNullCovecSec a true (z.1, z.2⁻¹) v))) ∧
  -- (3) Null span of T_x M, raywise D_q I = 0 ⇔ full D I = 0 ⇔ I2IsAdmittedProjectiveInfinity
  ((∀ M : Matrix Index Index ℂ,
      (∀ a b : Index, M a b = M b a) → M.det ≠ 0 →
      Submodule.span ℂ {v : Point | metricPair M v v = 0} = ⊤) ∧
   (∀ (c : ℂ) (U V : Index → Matrix (Fin 2) (Fin 2) ℂ)
      (σ ρ : ℂ) (dσ dρ : Index → ℂ) (μ : Point) (dμ : Index → Point),
      (∀ a : Index, SpinConnectionAlgebra.TraceFree (U a) ∧ SpinConnectionAlgebra.TraceFree (V a)) →
      (J2IsExtSquareNullParallelAt c U V σ ρ dσ dρ μ dμ ↔
        ∀ v : Point,
          i3CovExtDeriv
              (i3FullLTConn c (∑ a : Index, v a • U a) (∑ a : Index, v a • V a) (i3SolderMat v))
              (i3ExteriorSquareMap (∑ a : Index, v a * dσ a)
                (i3SolderMat (∑ a : Index, v a • dμ a)) (∑ a : Index, v a * dρ a))
              (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) = 0)) ∧
   (∀ (ι : Type) (D : I2ProjectiveInfinityData ι),
      J2IsRegularAffineDomain D →
      let C := i2ToCalibratedAffine D
      ∃ g : MetricField,
        CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
        ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
          let gAux := normalRescaledMetric g ω
          let I := normalProlongationI gAux ω
          let Λ := normalProlongationLambda gAux ω 0
          (∀ᶠ x in 𝓝 (0 : Point),
            (J2IsSkyRayParallelAt C gAux I x ↔ J2IsNullRayParallelAt gAux I x) ∧
            (J2IsNullRayParallelAt gAux I x ↔ ∀ v : Point, normalTractorD gAux I x v = 0)) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            ∀ᶠ x in 𝓝 (0 : Point), J2IsSkyRayParallelAt C gAux I x) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0)) ∧
   (∀ C : ℂ, C ≠ 0 →
      let Iconst : Point → Fin 6 → ℂ := fun _ => trVec 1 0 (-C)
      let Ipar : Point → Fin 6 → ℂ := normalProlongationI i3FlatMetric (i3FlatTestDensity (C / 2))
      Iconst 0 = Ipar 0 ∧
      (∃ v : Point, normalTractorD i3FlatMetric Iconst 0 v ≠ 0) ∧
      (∀ x v : Point, normalTractorD i3FlatMetric Ipar x v = 0) ∧
      normalProlongationLambda i3FlatMetric (i3FlatTestDensity (C / 2)) 0 = 6 * C)) ∧
  -- (4) Admitted infinity forms I_cov, I_contra, tractor identification, parallelism,
  --     raywise transport invariance (all Λ including Λ = 0), coupling to admitted D, and JetAlgebra M
  ((∀ Λ : ℂ,
      let c := Λ / 6
      let Icov := i3InfinityCov c
      let Icontra := i3InfinityContra c
      i3ExteriorSquareOfTractor (trI Λ) = Icov ∧
      Icov * Icontra = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      Icontra * Icov = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      2 * i3Pfaffian4 Icov = -Λ / 3 ∧
      i3VolumeDual4 Icov = Icontra ∧
      i3VolumeDual4 Icontra = Icov ∧
      (Λ ≠ 0 →
        IsUnit Icov.det ∧
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icov)) = 4 ∧
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icontra)) = 4) ∧
      (Λ = 0 →
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icov)) = 2 ∧
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Icov)) = 2 ∧
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icontra)) = 2 ∧
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Icontra)) = 2 ∧
        IsCompl (LinearMap.ker (Matrix.toLin' Icov)) (LinearMap.range (Matrix.toLin' Icov))) ∧
      (∀ (U V θ : Matrix (Fin 2) (Fin 2) ℂ),
        SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree V →
        i3CovExtDeriv (i3FullLTConn c U V θ) 0 Icov = 0 ∧
        i3FullLTConn c U V θ * Icontra + Icontra * (i3FullLTConn c U V θ).transpose = 0) ∧
      (∀ (Dom : Set ℂ) (U V θ : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
        (G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
        IsOpen Dom → Convex ℝ Dom →
        (∀ t ∈ Dom, SpinConnectionAlgebra.TraceFree (U t) ∧ SpinConnectionAlgebra.TraceFree (V t)) →
        let Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullLTConn c (U t) (V t) (θ t)
        J2IsRayMatrixODEOn Dom Γ G →
        J2IsRayParallelTwoForm Dom Γ (fun _ => Icov) ∧
        ∀ t ∈ Dom,
          ((G t)⁻¹).transpose * Icov * (G t)⁻¹ = Icov ∧
          G t * Icontra * (G t).transpose = Icontra)) ∧
   (∀ (Λ : ℂ) (ι : Type) (D : I2ProjectiveInfinityData ι),
      I2IsAdmittedProjectiveInfinity Λ D →
      ∃ gE : MetricField,
        CalibratedAffineRecovers (i2ToCalibratedAffine D) gE ∧
        IsMarkedEinsteinGerm Λ gE ∧
        ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
          let gAux := normalRescaledMetric gE ω
          let I := normalProlongationI gAux ω
          I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0 ∧
          normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
          ∀ᶠ x in 𝓝 (0 : Point),
            normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ ∧
            i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) =
              i3InfinityCov (Λ / 6) ∧
            ∀ (Dom : Set ℂ) (U V θ : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
              (G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
              IsOpen Dom → Convex ℝ Dom →
              (∀ t ∈ Dom, SpinConnectionAlgebra.TraceFree (U t) ∧ SpinConnectionAlgebra.TraceFree (V t)) →
              J2IsRayMatrixODEOn Dom (fun t => i3FullLTConn (Λ / 6) (U t) (V t) (θ t)) G →
              ∀ t ∈ Dom,
                ((G t)⁻¹).transpose *
                  i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) *
                  (G t)⁻¹ =
                i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x))) ∧
   (∀ (R : Type) [CommRing R] [Algebra ℂ R] (c : R),
      let K := i3InfinityCovOver R c
      let K' := i3InfinityContraOver R c
      K * K' = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      K' * K = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      2 * i3Pfaffian4Over K = -2 * c ∧
      K.det = c ^ 2 ∧
      (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 ∧
      (K.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)).det = -c ∧
      ∀ r s : Fin 3 → Fin 4, (K.submatrix r s).det ∈ Ideal.span ({c} : Set R)) ∧
   (∀ (M : ℕ) (Λ : ℂ),
      let c : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
      let K := i3InfinityCovOver (Amplitude.JetAlgebra M) c
      let K' := i3InfinityContraOver (Amplitude.JetAlgebra M) c
      K * K' = c • (1 : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M)) ∧
      2 * i3Pfaffian4Over K = (-Λ / 3 : ℂ) • Amplitude.parameter M ∧
      (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 ∧
      ∀ r s : Fin 3 → Fin 4, (K.submatrix r s).det ∈ Ideal.span ({c} : Set (Amplitude.JetAlgebra M)))) ∧
  -- (5) Proposition J.3: Naturality under IsRootedOpPhysicalComparisonV1 and composition compatibility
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
                    let L := j3InducedLTMatrix comp
                    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
                      ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin ∧
                    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin ∧
                    L.det = 1 ∧
                    (∀ v : Point,
                      j3ConjugateLTMatrix L (i3SpinConnBlock (Λ / 6) (i3SolderMat v)) =
                        i3SpinConnBlock (Λ / 6) (i3SolderMat (FullSpinGroup.vectorAction comp.spin v))) ∧
                    (∀ (U V : Matrix (Fin 2) (Fin 2) ℂ) (v : Point),
                      j3ConjugateLTMatrix L (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) =
                        i3FullLTConn (Λ / 6)
                          (comp.spin.1.val * U * comp.spin.1⁻¹.val)
                          (comp.spin.2.val * V * comp.spin.2⁻¹.val)
                          (i3SolderMat (FullSpinGroup.vectorAction comp.spin v))) ∧
                    (∀ (D : Set ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
                      J2IsRayMatrixODEOn D Γ G →
                      J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix L (Γ t))
                        (fun t => j3ConjugateLTMatrix L (G t))) ∧
                    (∀ (κs πs : Fin 2 → ℂ),
                      L.mulVec (j2FlagVec πs) = j2FlagVec (FullSpinGroup.spinorAction comp.spin.2 πs) ∧
                      Matrix.vecMul (j2FlagCovec κs) L⁻¹ =
                        j2FlagCovec (FullSpinGroup.spinorAction comp.spin.1 κs) ∧
                      (Matrix.toLin' L '' (j2FlagLine πs : Set (Fin 4 → ℂ)) =
                        (j2FlagLine (FullSpinGroup.spinorAction comp.spin.2 πs) : Set (Fin 4 → ℂ))) ∧
                      (Matrix.toLin' L '' (j2FlagHyperplane κs : Set (Fin 4 → ℂ)) =
                        (j2FlagHyperplane (FullSpinGroup.spinorAction comp.spin.1 κs) : Set (Fin 4 → ℂ))) ∧
                      ∀ v : MPt,
                        j2FlagLinePairing (L.mulVec (j2FlagVec πs))
                          (Matrix.vecMul (j2FlagCovec κs) L⁻¹)
                          (FullSpinGroup.vectorAction comp.spin v) =
                        j2FlagLinePairing (j2FlagVec πs) (j2FlagCovec κs) v) ∧
                    j3PullbackTwoForm L (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
                    j3PushforwardContraTwoForm L (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6)) ∧
   (∀ (g₁ g₂ : FullSpinGroup.Spin) (M K : Matrix (Fin 4) (Fin 4) ℂ),
      let L₁ := i3FullSpinMatrix g₁
      let L₂ := i3FullSpinMatrix g₂
      i3FullSpinMatrix (g₂ * g₁) = L₂ * L₁ ∧
      j3ConjugateLTMatrix (L₂ * L₁) M = j3ConjugateLTMatrix L₂ (j3ConjugateLTMatrix L₁ M) ∧
      j3PullbackTwoForm (L₂ * L₁) K = j3PullbackTwoForm L₂ (j3PullbackTwoForm L₁ K) ∧
      j3PushforwardContraTwoForm (L₂ * L₁) K =
        j3PushforwardContraTwoForm L₂ (j3PushforwardContraTwoForm L₁ K))) ∧
  -- (6) Proposition J.3: OpNormalizedCompIsoV2 induces identity on 𝒯_{LT,ray}, uses both strict
  --     translation sheaf and supplied torsor maps, and leaves actual associators untouched
  ((∀ (ι κ : Type) (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
      (c₁ c₂ : OpPhysicalComparison ι κ) (P : ι → κ → F1ZSym),
      OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P →
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
          c₁.affHom c₂.affHom ∧
        c₁.spin = c₂.spin ∧
        j3InducedLTMatrix c₁ = j3InducedLTMatrix c₂ ∧
        j3RelativeLTMatrix c₁ c₂ = 1 ∧
        (∀ (D : Set ℂ) (Γ G₁ G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
          IsOpen D → Convex ℝ D → (∀ t ∈ D, (Γ t).trace = 0) →
          J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix (j3InducedLTMatrix c₁) (Γ t)) G₁ →
          J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix (j3InducedLTMatrix c₂) (Γ t)) G₂ →
          ∀ t ∈ D, G₁ t = G₂ t)) ∧
   (∀ (c a₁ a₂ τ : ℂ),
      (j3AffineFiberMap c a₁ τ = j3AffineFiberMap c a₂ τ ↔ a₁ = a₂) ∧
      (a₁ ≠ 0 → j3AffineFiberMap 1 a₁ τ ≠ j3AffineFiberMap 1 0 τ)) ∧
   (∀ (ι κ : Type) (h : CalibratedAffineHom ι κ) (a₀ : ℂ),
      a₀ ≠ 0 →
      (j3ShiftAffHom h a₀).base = h.base ∧
      (j3ShiftAffHom h a₀).f = h.f ∧
      (j3ShiftAffHom h a₀).unit = h.unit ∧
      ∀ i j y, (j3ShiftAffHom h a₀).shift i j y ≠ h.shift i j y) ∧
   (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ O →
        J3ActualOpAssociators O ∧
        (∀ W : ι → ι → F1ZSym, opToCalibratedAffine (h4TwistOpTuple O W) = opToCalibratedAffine O)) ∧
   (∃ C : F1ZSym,
      g5IsNormalizedUnitary f1ConicSector C ∧
      ∃ q ∈ f1ConicSector, C (-1) q.1 q.2 ≠ 0 ∧ g5Ad C 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0)) ∧
  -- (7) Proposition J.3: Central Spin (-1, -1) acts by -1_4 ≠ 1_4 on 𝒯_{LT,ray} and trivially on
  --     exterior squares, projective flags, and the even Euler-(-2) sector
  ((let Lc := i3FullSpinMatrix FullSpinGroup.central
    Lc = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    Lc ≠ 1 ∧
    Lc.det = 1 ∧
    (∀ Z : Fin 4 → ℂ, Z ≠ 0 → Lc.mulVec Z = -Z ∧ Lc.mulVec Z ≠ Z) ∧
    (∀ K : Matrix (Fin 4) (Fin 4) ℂ,
      j3PullbackTwoForm Lc K = K ∧ j3PushforwardContraTwoForm Lc K = K) ∧
    (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      j3PullbackTwoForm Lc (i3ExteriorSquareMap σ μ ρ) = i3ExteriorSquareMap σ μ ρ) ∧
    (∀ c : ℂ,
      j3PullbackTwoForm Lc (i3InfinityCov c) = i3InfinityCov c ∧
      j3PushforwardContraTwoForm Lc (i3InfinityContra c) = i3InfinityContra c) ∧
    (∀ (κ π : Fin 2 → ℂ),
      (Matrix.toLin' Lc '' (j2FlagLine π : Set (Fin 4 → ℂ)) = (j2FlagLine π : Set (Fin 4 → ℂ))) ∧
      (Matrix.toLin' Lc '' (j2FlagHyperplane κ : Set (Fin 4 → ℂ)) =
        (j2FlagHyperplane κ : Set (Fin 4 → ℂ))) ∧
      (Matrix.toLin' (Lc⁻¹).transpose '' (j2FlagAnnLine κ : Set (Fin 4 → ℂ)) =
        (j2FlagAnnLine κ : Set (Fin 4 → ℂ)))) ∧
    (∀ v : Point, FullSpinGroup.vectorAction FullSpinGroup.central v = v) ∧
    (∀ (w α : Fin 4 → ℂ) (v : MPt),
      j2FlagLinePairing (Lc.mulVec w) (Matrix.vecMul α Lc⁻¹) v = j2FlagLinePairing w α v) ∧
    (∀ (m : ℕ) (z : ℂ), ((-1 : ℂ) * z) ^ (2 * m) = z ^ (2 * m))) ∧
   (∀ (Λ : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
      IsIndependentOperatorObjectV2 Λ O →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
        rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι),
        IsIndependentOperatorObjectV2 Λ R ∧
        IsOpFiniteRefinementV2 O R ref ∧
        IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
        IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
        j3InducedLTMatrix (h4IdOpComparison R 1) = 1 ∧
        j3InducedLTMatrix (h4IdOpComparison R FullSpinGroup.central) = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
        j3InducedLTMatrix (h4IdOpComparison R FullSpinGroup.central) ≠
          j3InducedLTMatrix (h4IdOpComparison R 1) ∧
        ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
          (h4IdOpComparison R FullSpinGroup.central)))

end ProjectiveTwistorEinsteinGerms.Cards

end
