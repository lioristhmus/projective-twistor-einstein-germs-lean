module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_1_normal_spin_and_lorentz_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_raywise_local_twistor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_local_slit_projective_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1

/-!
# Appendix J.5 Shared Pure Definitions: Simultaneous Diagram Comparisons `β_O = Q(θ_O) ∘ ρ_O`
and `α_A = Can(η_A) ∘ β_{𝒮_op A}` (`D_j_6_simultaneous_diagram_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) providing the
simultaneous diagram structures for **Theorem J.6**
(the v1.1 manuscript, L5269–5319; Theorem 9.12 context L2011–2025) with
ZERO division by `Λ`:

1. **Actual operator/module comparison representatives, literal composition, and normalized
   representative comparison (`eq:gg-simultaneous-actual-comparison-equations`):**
   - `j6CompUnit` (`W_{ij} = l_i(U_{ij}) V_{ij}`), `j6CompEquivUnit` (`R = Q * l_i(P)`),
     `J6ActualOpModComparisonRep` (all three exact equations: conjugation, exact triple associator
     retaining BOTH `C^s_{ijk}` and `C^t_{ijk}`, and `k_i`-semilinear module overlap descent),
     `J6NormalizedRepComparison` (`T^{13}_{ij} φ^u_{ij}(P_j) = P_i W_{ij}`).
2. **Actual curved Einstein local-twistor connection, moving-frame bundle comparisons, curved
   transported optical pencil, output diagram `𝒫(O)`, canonical model `Can(g)`, and simultaneous
   comparison `β_O = Q(θ_O) ∘ ρ_O`:**
   - `j6FrameConn`, `j6EinsteinLTConn`, `j6MovingGaugeConn` (`L Γ L⁻¹ - L' L⁻¹`),
     `J6MovingBundleComparison`, `j6CompBundleMap`, `j6TransportedPencilPlane`;
   - `J6SkyCoveringRootAtlas`, `J6HasLocalRootedCalibration`, `J6SimultaneousOutputDiagram`
     (coupling `O, gE` to arbitrary-section sky/null parallelism, curved descended `𝒯_{LT,ray}`
     cocycle `J2IsDescendedLTBundleCocycle`, raywise flag `ℓ ⊂ h` with `ℓ ⊗ Ann(h) ≃ ℒ⁻¹`,
     curved transported optical pencil `j6TransportedPencilPlane`, and affine-slice optical
     evaluation `X/σ ↔ ε/σ`), `J6CanonicalModel`, `J6SimultaneousBetaComparison` (with exact
     `h4CompAffHom` factorization `h_beta ≈ h_Qtheta ∘ h_FO_to`, `h_Qtheta ≈ h_can_to ∘ h_theta ∘ h_FO_from`,
     and mutual-inverse roundtrips).
3. **Simultaneous naturality square `β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}`:**
   - `J6SimultaneousNaturality` (commutation of `h4CompAffHom C_O₂ comp.affHom h_beta₂` and
     `h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf` with full `comp.spin` preservation, curved
     `J6MovingBundleComparison` intertwining on `𝒯_{LT,ray}`, and rank-4 spin/flag/pencil/infinity
     equivariance).
4. **Source-side simultaneous comparison `α_A = Can(η_A) ∘ β_{𝒮_op A}` & highest square-zero
   linear obstruction extension:**
   - `J6GeneralSquareZeroCorrection`, `J6SourceSideAlphaComparison` (with exact `h4CompAffHom`
     factorization `h_alpha ≈ h_CanEta ∘ h_beta`).
5. **Typed coupled Lorentz compatibility (`J_LT` + curved `𝒯_{LT,ray}` + `Z_U`):**
   - `J6CurvedLorentzPairedCocycle`, `J6LorentzDualityNaturality`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Actual Operator/Module Comparison Representatives and Literal Composition -/

/-- Exact composite comparison unit `W_{ij} = l_i(U_{ij}) V_{ij}` for literal composition
`(l_i ∘ k_i, W_{ij}, G_i ∘ F_i)` of two actual operator/module comparison representatives
(readback L109, matching `T_g_5a` Clause 3c and `T_h_4c2c_op_composition_and_mixed_conjugation_v1`). -/
def j6CompUnit (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym) : F1ZSym :=
  f1ZProd 0 0 (l_i U_ij) V_ij

/-- Exact composite normalized 2-isomorphism unit `R = Q * l_i(P)` for equivalence descent across
composed operator/module representatives. -/
def j6CompEquivUnit (l_i : F1ZSym → F1ZSym) (P Q : F1ZSym) : F1ZSym :=
  f1ZProd 0 0 Q (l_i P)

/-- All three exact equations of an actual operator/module comparison representative `(k_i, U_{ij}, F_i)`
between operator/module presentations `s` and `t` (`eq:gg-simultaneous-actual-comparison-equations`,
manuscript L5293–5299):
1. Conjugation: `k_i φ^s_{ij} = Ad(U_{ij}) φ^t_{ij} k_j`;
2. Exact triple associator (retaining BOTH `C^s_{ijk}` and `C^t_{ijk}`):
   `U_{ij} φ^t_{ij}(U_{jk}) C^t_{ijk} = k_i(C^s_{ijk}) U_{ik}`;
3. Module semilinearity and overlap descent: `F_i τ^s_{ij} = U_{ij} · τ^t_{ij} F_j`. -/
def J6ActualOpModComparisonRep
    (U_s1 U_s2 D_ov D_3 : Set F1PhasePt)
    (W_s1 W_s2 W_t1 : Set ((ℂ × ℂ) × ℂ))
    (k_i k_j φ_s φ_t : F1ZSym → F1ZSym)
    (U_ij U_jk U_ik C_s C_t : F1ZSym)
    (act_s act_t : F1ZSym → OpModSec → OpModSec)
    (τ_s τ_t F_i F_j : OpModSec → OpModSec) : Prop :=
  g5IsNormalizedUnitary D_ov U_ij ∧
  g5SatisfiesOpPhysicalDescent U_s2 D_ov k_i k_j φ_s φ_t U_ij ∧
  g5SatisfiesBothAssocDescent D_3 k_i φ_t U_ij U_jk U_ik C_t C_s ∧
  h4IsOpModSemiOn U_s1 W_s1 W_t1 act_s act_t k_i F_i ∧
  ∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W_s2 v →
    opModEqOn W_t1 (F_i (τ_s v)) (act_t U_ij (τ_t (F_j v)))

/-- Exact normalized representative comparison equation `T^{13}_{ij} φ^u_{ij}(P_j) = P_i W_{ij}`
linking an independently chosen composite representative `T^{13}_{ij}` to the literal composite unit
`W_{ij} = l_i(U_{ij}) V_{ij}` via normalized units `P_i, P_j ∈ 1 + F_{-1}` (readback L121). -/
def J6NormalizedRepComparison (W_ij : Set F1PhasePt)
    (φ_u : F1ZSym → F1ZSym) (T13_ij W_comp P_i P_j : F1ZSym) : Prop :=
  g5IsNormalizedUnitary W_ij P_i ∧
  f1ZEqOn W_ij (f1ZProd 0 0 T13_ij (φ_u P_j)) (f1ZProd 0 0 P_i W_comp)

/-! ### 2. Curved Local-Twistor Connection, Bundle Comparisons, Output Diagram `𝒫(O)`, `Can(g)`, and `β_O` -/

/-- Levi-Civita frame connection 1-form `ω_v(y) = F(y)⁻¹ (∂_v F(y) + Γ_v(y) F(y))` of `g` in
an analytic `g`-orthonormal tangent frame `F`. -/
def j6FrameConn (g : MetricField) (F : Point → Matrix Index Index ℂ) (y v : Point) :
    Matrix Index Index ℂ :=
  let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
  let inv : MetricField := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS
  (F y)⁻¹ * Matrix.of (fun m i =>
    (∑ a : Index, v a * coordPartial a (fun z => F z m i) y) +
    ∑ a : Index, ∑ n : Index, connection gS inv y a n m * v a * F y n i)

/-- Actual curved rank-four Einstein local-twistor connection 1-form `Ω_v(y)` of `(Λ, g)` in
a `g`-orthonormal tangent frame `F`, combining the trace-free Levi-Civita spin connections
`SpinConnectionAlgebra.alpha/beta (j6FrameConn g F y v)` with the Einstein Schouten-solder block
at `c = Λ / 6` and frame solder `i3SolderMat ((F y)⁻¹.mulVec v)` (zero division by `Λ`, valid
at `Λ = 0`, aligned with the radial frame `F` of the hit atlas and skies). -/
def j6EinsteinLTConn (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (y v : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ω := j6FrameConn g F y v
  i3FullLTConn (Λ / 6) (SpinConnectionAlgebra.alpha ω) (SpinConnectionAlgebra.beta ω)
    (i3SolderMat ((F y)⁻¹.mulVec v))

/-- Moving-frame gauge-transformed local-twistor connection `Γ₂(t) = L(t) Γ₁(t) L(t)⁻¹ - L'(t) L(t)⁻¹`
along a ray carrying the moving gauge-derivative term `-L' L⁻¹` (readback L42). -/
def j6MovingGaugeConn (L dL Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  L t * Γ t * (L t)⁻¹ - dL t * (L t)⁻¹

/-- Moving-frame holomorphic `SL_4(ℂ)` bundle isomorphism `B_i(w)` on ray-space atlases
intertwining two descended local-twistor cocycles `T₁` and `T₂` across chart transitions
`B_j(φ₁_{ij}(w)) * T₁_{ij}(w) = T₂_{idx(i), idx(j)}(f_i(w)) * B_i(w)`. -/
def J6MovingBundleComparison {ι κ : Type}
    (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
    (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (T₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (T₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (idx : ι → κ) (f : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (B : ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ i, ∀ a b : Fin 4, DifferentiableOn ℂ (fun w => B i w a b) (U₁ i)) ∧
  (∀ i, ∀ w ∈ U₁ i, (B i w).det = 1) ∧
  (∀ i j, ∀ w ∈ O₁ i j,
    B j (φ₁ i j w) * T₁ i j w = T₂ (idx i) (idx j) (f i w) * B i w)

/-- Composition `(B₂ ∘ B₁)_i(w) = B₂_{idx₁(i)}(f₁_i(w)) * B₁_i(w)` of two moving-frame ray-space
local-twistor bundle comparisons. -/
def j6CompBundleMap {ι κ : Type}
    (idx₁ : ι → κ) (f₁ : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (B₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (B₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (i : ι) (w : Fin 5 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  B₂ (idx₁ i) (f₁ i w) * B₁ i w

/-- Optical point-plane pencil fiber `K_{[a:b]}` embedded into the curved descended fiber
`(𝒯_{LT,ray})_γ` via the curved-sky evaluation trivialization `Ex` of Theorem J.2. -/
def j6TransportedPencilPlane (Ex : Matrix (Fin 4) (Fin 4) ℂ)
    (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.map (Matrix.toLin' Ex) (j4PencilKer μ a b)

/-- Standard sky-covering finite slit-projective root calibration atlas on an independently
admitted operator object `O` at the marked fiber `x_s 0 = 0` (matching the exact applicability
hypotheses of `T_h_4c2c_fixed_mark_root_chart_selected_counit_v1`). -/
def J6SkyCoveringRootAtlas {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (x_s : MPt → MPt)
    {rs : MPt → ι → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs) : Prop :=
  x_s 0 = 0 ∧
  (∀ a, (0 : MPt) ∈ Cs.X a → ∀ W, IsOpen W → W ⊆ Cs.V a →
    (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
      opModIsAnalytic 0 (h1SymbolCone W) (Cs.standard a 0 v)) ∧
    (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
      opModEqOn (h1SymbolCone W) (Cs.standard a 0 (opModSmul b v))
        (opModSmul b (Cs.standard a 0 v)))) ∧
  (∀ a b (q : ℂ × ℂ), ∃ c : α, (0 : MPt) ∈ Cs.X c ∧
    let τ := O.modPatch (Cs.index c)
    (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
    let w := p1p1Coord (a, b) τ q
    (![w.1, w.2] : H3ModQ) ∈ Cs.V c) ∧
  Cs.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0

/-- Local slit-projective root calibration covering the marked sky of `O` at `x 0 = 0` with
chosen local straightenings (matching `T_h_4_direct_fixed_rooted_counit_v1`). -/
def J6HasLocalRootedCalibration {ι α : Type}
    (O : IndependentOperatorTuple ι) (x : MPt → MPt)
    (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ => O) x) : Prop :=
  x 0 = 0 ∧
  (∀ a, (0 : MPt) ∈ R_old.X a →
    ∃ (q₀ : ℂ × ℂ) (V : Set H3ModQ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
      (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
      R_old.V a ⊆ V ∧
      H1ChosenStraighteningV1 O 0 (R_old.index a) q₀ V rZ rTheta phase straight
        (R_old.standard a 0) inv) ∧
  (∀ a b (q : ℂ × ℂ), ∃ c, (0 : MPt) ∈ R_old.X c ∧
    let τ := O.modPatch (R_old.index c)
    (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
    let w := p1p1Coord (a, b) τ q
    (![w.1, w.2] : H3ModQ) ∈ R_old.V c) ∧
  R_old.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0

/-- Simultaneous output diagram package `𝒫(O)` on an independently admitted operator object `O`
and its germ-unique recovered marked Einstein metric `gE = ℛ(O)` (Theorem J.6, manuscript L5271–5289,
zero division by `Λ`): simultaneously binds on the SAME `(O, Λ, e0, beta0, gE)`:
1. Operator admission, Definition I.2 infinity admission, compact point object, non-neutralized
   actual associators `J3ActualOpAssociators`, germ-unique Einstein metric `gE`;
2. Calibrated parallel normal tractor `I`, vanishing J.1 defect, arbitrary-tractor-section
   sky/null/full parallelism equivalence, affine slice `H(I, v) = 1`, and parallel optical
   functional identification `V_γ^* ≃ ℰ_{J,γ}` (`J4IsParallelOpticalFunctional`);
3. Rank-4/rank-2 infinity pair `(I_cov, I_contra)` matching J.7 and `JetAlgebra M` minors;
4. Actual curved descended rank-4 local-twistor bundle `𝒯_{LT,ray}` (`J2IsDescendedLTBundleCocycle`
   solving `j6EinsteinLTConn Λ gE`), infinity-pair transport invariance, curved-sky evaluation
   trivialization `Ex`, descended flag `ℓ ⊂ h` (`ℓ ⊗ Ann(h) ≃ ℒ⁻¹`), and curved transported
   optical pencil `j6TransportedPencilPlane`;
5. Complete-sky gluing uniqueness, calibrated optical companion `t_c = σ τ_ray` with `X/σ ↔ ε/σ`
   evaluation (`j4Wronskian`, `j4AffineEvalOnBasis`), and moving affine transitions. -/
def J6SimultaneousOutputDiagram (Λ : ℂ) {ι : Type}
    (O : IndependentOperatorTuple ι) (gE : MetricField) : Prop :=
  let C := opToCalibratedAffine O
  let D := i2OfOperator O
  IsIndependentOperatorObjectV2 Λ O ∧
  I2IsAdmittedProjectiveInfinity Λ D ∧
  I2IsCompactPointObject O ∧
  J3ActualOpAssociators O ∧
  CalibratedAffineRecovers C gE ∧
  (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] gE) ∧
  IsMarkedEinsteinGerm Λ gE ∧
  normalProlongationLambda gE (fun _ => 1) 0 = Λ ∧
  (∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = O.e0 →
    let gAux := normalRescaledMetric gE ω
    let I := normalProlongationI gAux ω
    I3IsCalibratedParallelNormalTractor Λ gAux I O.e0 O.beta0 ∧
    normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
    (∀ᶠ x in 𝓝 (0 : Point),
      (∀ v : Point, j1NormalTractorDefect gAux ω x v = 0) ∧
      (∀ a b : Index, j1TraceFreeHessSchouten gAux ω x a b = 0) ∧
      (∀ s : Point → Fin 6 → ℂ,
        (J2IsSkyRayParallelAt C gAux s x ↔ J2IsNullRayParallelAt gAux s x) ∧
        (J2IsNullRayParallelAt gAux s x ↔ ∀ v : Point, normalTractorD gAux s x v = 0)) ∧
      normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ ∧
      i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) =
        i3InfinityCov (Λ / 6)) ∧
    (∀ (η : ℂ → Point) (Dom : Set ℂ),
      IsOpen Dom →
      (∀ t ∈ Dom,
        (∀ a b : Index, AnalyticAt ℂ (fun y => gAux y a b) (η t)) ∧
        (∀ᶠ y in 𝓝 (η t), ∀ a b : Index, gAux y a b = gAux y b a) ∧
        (gAux (η t)).det ≠ 0 ∧
        AnalyticAt ℂ ω (η t) ∧ ω (η t) ≠ 0 ∧
        DifferentiableAt ℂ η t ∧ deriv η t ≠ 0 ∧
        metricPair (gAux (η t)) (deriv η t) (deriv η t) = 0 ∧
        HasDerivAt (deriv η) (-christoffelAction gAux (η t) (deriv η t) (deriv η t)) t) →
      (∀ t ∈ Dom,
        trFormAt (gAux (η t)) (I (η t)) trX = ω (η t) ∧
        trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t)) = deriv (fun s => ω (η s)) t ∧
        j4EvalSlicePt (ω (η t)) ∈ j4AffineSlice (gAux (η t)) (I (η t)) (deriv η t)) ∧
      ((∀ t ∈ Dom, ∀ v : Point, normalTractorD gAux I (η t) v = 0) →
        let κ : ℂ → ℂ := fun t => metricPair (normalSchouten gAux (η t)) (deriv η t) (deriv η t)
        let lam : ℂ → Fin 2 → ℂ := fun t =>
          ![trFormAt (gAux (η t)) (I (η t)) trX,
            trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t))]
        J4IsParallelOpticalFunctional κ Dom lam ∧
        IsRayOpticalSolution κ Dom (fun t => ω (η t)) ∧
        ∀ t ∈ Dom, opticalCauchyJet (fun s => ω (η s)) t = lam t))) ∧
  (i3InfinityCov (Λ / 6) = j7InfinityCov (Λ / 6) ∧
   i3InfinityContra (Λ / 6) = j7InfinityContra (Λ / 6) ∧
   i3InfinityCov (Λ / 6) * i3InfinityContra (Λ / 6) = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
   2 * i3Pfaffian4 (i3InfinityCov (Λ / 6)) = -Λ / 3 ∧
   (Λ ≠ 0 →
     Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 4 ∧
     Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityContra (Λ / 6)))) = 4) ∧
   (Λ = 0 →
     Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧
     Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityContra (Λ / 6)))) = 2) ∧
   (∀ M : ℕ,
     let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
     let KM := i3InfinityCovOver (Amplitude.JetAlgebra M) cM
     let KM' := i3InfinityContraOver (Amplitude.JetAlgebra M) cM
     KM * KM' = cM • (1 : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M)) ∧
     2 * i3Pfaffian4Over KM = (-Λ / 3 : ℂ) • Amplitude.parameter M ∧
     (KM.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1)) ∧
  -- Coupled curved descended local-twistor bundle 𝒯_{LT,ray}, ray-intrinsic flag ℓ ⊂ h,
  -- ℓ ⊗ Ann(h) ≃ ℒ⁻¹, infinity-pair parallel transport invariance, and curved transported
  -- optical pencil on gE in the radial orthonormal frame F
  (∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData gE F γ ρ₀ r K Tm ∧
      IsRadialFrameOn gE ρ₀ F ∧
      IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        let w' := φ i j w
        let κ_i := p1Spinor i.1 (w 3)
        let π_i := p1Spinor i.2 (w 4)
        let κ_j := p1Spinor j.1 (w' 3)
        let π_j := p1Spinor j.2 (w' 4)
        (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = hitSpeed F γ Tm e φ i j w ∧
          (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧
          Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
        (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) =
          (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) =
          (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) =
          (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
        j3PullbackTwoForm (T_LT i j w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6) ∧
        ∀ v : MPt,
          j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i))
            (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v =
          (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
      ∀ x : Point, ‖x‖ < r / 5 →
        let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
          let br := skyBranch F γ Tm r x (a, b) z
          P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2
        let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
        let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
        (∀ a b : Bool, ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let br := skyBranch F γ Tm r x (a, b) z
          let w := br.1
          let s_x := br.2.1
          let κ_w := p1Spinor a (w 3)
          let π_w := p1Spinor b (w 4)
          let μ := i3SolderMat (nullDir (a, b) z)
          (Ex a b z).det = 1 ∧
          ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0 ∧
          (Matrix.toLin' (Ex a b z) '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (Ex a b z) '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((Ex a b z)⁻¹).transpose ''
              (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
          ℓ_x a b z ∈ j2FlagLine π_w ∧
          α_x a b z ∈ j2FlagAnnLine κ_w ∧
          j3PullbackTwoForm (Ex a b z) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (Ex a b z) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6) ∧
          (∀ v : MPt, j2FlagLinePairing (ℓ_x a b z) (α_x a b z) v =
            s_x * rayKodModel κ_w π_w v) ∧
          ∀ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            Module.finrank ℂ (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) = 2 ∧
            (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ : Set (Fin 4 → ℂ)) =
              (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (Ex a b z)
                (j4PencilMat μ c₁ c₂))) : Set (Fin 4 → ℂ)) ∧
            j2FlagLine π_w ≤ j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ∧
            j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ≤ j2FlagHyperplane κ_w) ∧
        (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
          P1P1Same a b z a' b' z' →
          let w := (skyBranch F γ Tm r x (a, b) z).1
          w ∈ O_hit (a, b) (a', b') ∧
          T_LT (a, b) (a', b') w * Ex a b z = Ex a' b' z' ∧
          ∀ (μ : Matrix (Fin 2) (Fin 2) ℂ) (c₁ c₂ : ℂ),
            Submodule.map (Matrix.toLin' (T_LT (a, b) (a', b') w))
              (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) =
              j6TransportedPencilPlane (Ex a' b' z') μ c₁ c₂) ∧
        (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let w := (skyBranch F γ Tm r x (false, b) z).1
          (T_LT (false, b) (true, b) w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧
          Matrix.vecMul (α_x false b z) (T_LT (false, b) (true, b) w)⁻¹ =
            z.1 • α_x true b (z.1⁻¹, z.2)) ∧
        (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let w := (skyBranch F γ Tm r x (a, false) z).1
          (T_LT (a, false) (a, true) w).mulVec (ℓ_x a false z) =
            z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧
          Matrix.vecMul (α_x a false z) (T_LT (a, false) (a, true) w)⁻¹ =
            α_x a true (z.1, z.2⁻¹))) ∧
  -- Complete-sky gluing uniqueness, calibrated optical companion X/σ ↔ ε/σ evaluation, and transitions
  ((∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ,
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
             ∀ u ∈ Metric.ball u0 δ,
               let t_c : ℂ → ℂ := fun s => sigma s * tauRay s
               sigma u ≠ 0 ∧
               deriv tauRay u = (sigma u)⁻¹ ^ 2 ∧
               iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
               iteratedDeriv 2 t_c u + kappa u * t_c u = 0 ∧
               j4Wronskian sigma t_c u = 1 ∧
               j4AffineEvalOnBasis sigma t_c u 1 0 = 1 ∧
               j4AffineEvalOnBasis sigma t_c u 0 1 = tauRay u) ∧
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
        t_j u / σ_j u = (C.c i j y)⁻¹ * (t_i u / σ_i u) + C.a i j y))

/-- Independently defined canonical diagram `Can(gE)` of a marked Einstein germ `gE`
(Theorem J.6, manuscript L5271): canonical ray geometry `S_can`, chartwise-compatible calibrated
affine realization `C_can`, enriched direct operator quantization `Q_can` with
`h4HasOrder0SymbolLaw` and Darboux contact form, canonical slit-root atlas `A_can`, and
simultaneous output package recovering the exact same `gE` and `Λ`. -/
def J6CanonicalModel (Λ : ℂ) (gE : MetricField)
    {κ_can : Type} [Fintype κ_can] {n_can : ℕ}
    (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
    (Q_can : IndependentOperatorTuple (Fin n_can))
    (h_can_to : CalibratedAffineHom κ_can (Fin n_can))
    (h_can_from : CalibratedAffineHom (Fin n_can) κ_can) : Prop :=
  let C_Q := opToCalibratedAffine Q_can
  let keep_can : MPt → Fin n_can → H3ModQ → Prop :=
    fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom 0 i
  IsRayObjectT Λ S_can ∧
  RayRecoversT S_can gE ∧
  IsCanonicalRayOf Λ gE S_can ∧
  IsCalibratedAffineObject Λ C_can ∧
  CalibratedAffineRecovers C_can gE ∧
  (match S_can with
   | (_, O, phi, alpha, c, Q, _, _, _, _, _) =>
     C_can.phi = phi ∧ C_can.alpha = alpha ∧ C_can.c = c ∧
     (∀ ab1 ab2 z, C_can.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
     (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C_can.Q x ab1 ab2 z) (Q x ab1 ab2 z))) ∧
  IsIndependentOperatorObjectV2 Λ Q_can ∧
  h4HasOrder0SymbolLaw Q_can ∧
  h4IsDarbouxCalibratedAffine C_Q ∧
  Q_can.e0 = C_can.e0 ∧ Q_can.beta0 = C_can.beta0 ∧
  h_can_to.base = id ∧ h_can_from.base = id ∧
  IsCalibratedAffineComparison C_can C_Q h_can_to ∧
  IsCalibratedAffineComparison C_Q C_can h_can_from ∧
  CalibratedAffineComparisonGermEq C_can C_can
    (h4CompAffHom C_Q h_can_to h_can_from) (idCalibratedAffineHom C_can) ∧
  CalibratedAffineComparisonGermEq C_Q C_Q
    (h4CompAffHom C_can h_can_from h_can_to) (idCalibratedAffineHom C_Q) ∧
  J6SimultaneousOutputDiagram Λ Q_can gE ∧
  ∃ A_can : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_can)
      (fun _ : MPt => Q_can) (fun _ => (0 : MPt)) keep_can,
    J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can

/-- Simultaneous comparison `β_O = Q(θ_O) ∘ ρ_O : 𝒫(O) ≃ Can(ℛ(O))` on an independently admitted
operator object `O` with sky-covering root calibration `Cs` (Theorem J.6, manuscript L5280–5289):
couples `𝒫(O)` and `Can(ℛ(O))` over the SAME marked Einstein germ `gE = ℛ(O)` and numerical `Λ`
via the mutually inverse calibrated classical comparison `θ_O : F(O) ≃ C_can`, the H.4 actual counit
`ρ_O : O ≃ Q(F(O))`, the exact lifted comparison `Q(θ_O) ≈ h_can_to ∘ θ_O ∘ h_FO_from`, and the
actual rooted physical operator/module comparison `β_O ≈ Q(θ_O) ∘ ρ_O : O ≃ Q_can` with exact
`h4CompAffHom` composition and roundtrip equations. -/
def J6SimultaneousBetaComparison (Λ : ℂ) {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (x_s : MPt → MPt)
    {rs : MPt → ι → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs)
    (gE : MetricField) : Prop :=
  let C := opToCalibratedAffine O
  J6SimultaneousOutputDiagram Λ O gE ∧
  ∃ (κ_can : Type) (_ : Fintype κ_can) (n_FO n_can : ℕ)
    (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
    (Q_FO : IndependentOperatorTuple (Fin n_FO))
    (Q_can : IndependentOperatorTuple (Fin n_can))
    (h_FO_to : CalibratedAffineHom ι (Fin n_FO)) (h_FO_from : CalibratedAffineHom (Fin n_FO) ι)
    (h_theta : CalibratedAffineHom ι κ_can) (h_thetaInv : CalibratedAffineHom κ_can ι)
    (h_can_to : CalibratedAffineHom κ_can (Fin n_can)) (h_can_from : CalibratedAffineHom (Fin n_can) κ_can)
    (h_Qtheta : CalibratedAffineHom (Fin n_FO) (Fin n_can))
    (h_QthetaInv : CalibratedAffineHom (Fin n_can) (Fin n_FO))
    (h_beta : CalibratedAffineHom ι (Fin n_can)) (h_betaInv : CalibratedAffineHom (Fin n_can) ι),
    let C_FO := opToCalibratedAffine Q_FO
    let C_Qcan := opToCalibratedAffine Q_can
    let keep_FO : MPt → Fin n_FO → H3ModQ → Prop :=
      fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_FO.modDom 0 i
    let keep_can : MPt → Fin n_can → H3ModQ → Prop :=
      fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom 0 i
    -- Canonical target Can(ℛ(O)) and intermediate direct quantization Q(F(O))
    J6CanonicalModel Λ gE S_can C_can Q_can h_can_to h_can_from ∧
    IsIndependentOperatorObjectV2 Λ Q_FO ∧
    h4HasOrder0SymbolLaw Q_FO ∧
    Q_FO.e0 = O.e0 ∧ Q_FO.beta0 = O.beta0 ∧
    CalibratedAffineRecovers C_FO gE ∧
    -- Exact calibrated comparisons and h4CompAffHom factorizations/roundtrips
    IsCalibratedAffineComparison C C_FO h_FO_to ∧ h_FO_to.base = id ∧
    IsCalibratedAffineComparison C_FO C h_FO_from ∧ h_FO_from.base = id ∧
    CalibratedAffineComparisonGermEq C C
      (h4CompAffHom C_FO h_FO_to h_FO_from) (idCalibratedAffineHom C) ∧
    CalibratedAffineComparisonGermEq C_FO C_FO
      (h4CompAffHom C h_FO_from h_FO_to) (idCalibratedAffineHom C_FO) ∧
    IsCalibratedAffineComparison C C_can h_theta ∧ h_theta.base = id ∧
    IsCalibratedAffineComparison C_can C h_thetaInv ∧ h_thetaInv.base = id ∧
    CalibratedAffineComparisonGermEq C C
      (h4CompAffHom C_can h_theta h_thetaInv) (idCalibratedAffineHom C) ∧
    CalibratedAffineComparisonGermEq C_can C_can
      (h4CompAffHom C h_thetaInv h_theta) (idCalibratedAffineHom C_can) ∧
    IsCalibratedAffineComparison C_FO C_Qcan h_Qtheta ∧ h_Qtheta.base =ᶠ[𝓝 (0 : MPt)] id ∧
    IsCalibratedAffineComparison C_Qcan C_FO h_QthetaInv ∧ h_QthetaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
    CalibratedAffineComparisonGermEq C_FO C_Qcan h_Qtheta
      (h4CompAffHom C_can (h4CompAffHom C h_FO_from h_theta) h_can_to) ∧
    CalibratedAffineComparisonGermEq C_FO C_FO
      (h4CompAffHom C_Qcan h_Qtheta h_QthetaInv) (idCalibratedAffineHom C_FO) ∧
    CalibratedAffineComparisonGermEq C_Qcan C_Qcan
      (h4CompAffHom C_FO h_QthetaInv h_Qtheta) (idCalibratedAffineHom C_Qcan) ∧
    IsCalibratedAffineComparison C C_Qcan h_beta ∧ h_beta.base =ᶠ[𝓝 (0 : MPt)] id ∧
    IsCalibratedAffineComparison C_Qcan C h_betaInv ∧ h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
    CalibratedAffineComparisonGermEq C C_Qcan h_beta (h4CompAffHom C_FO h_FO_to h_Qtheta) ∧
    CalibratedAffineComparisonGermEq C C
      (h4CompAffHom C_Qcan h_beta h_betaInv) (idCalibratedAffineHom C) ∧
    CalibratedAffineComparisonGermEq C_Qcan C_Qcan
      (h4CompAffHom C h_betaInv h_beta) (idCalibratedAffineHom C_Qcan) ∧
    -- Actual rooted physical operator/module comparisons ρ_O, Q(θ_O), and β_O = Q(θ_O) ∘ ρ_O
    ∃ (A_FO : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_FO)
        (fun _ : MPt => Q_FO) (fun _ => (0 : MPt)) keep_FO)
      (A_can : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_can)
        (fun _ : MPt => Q_can) (fun _ => (0 : MPt)) keep_can),
      J6SkyCoveringRootAtlas Q_FO (fun _ => (0 : MPt)) A_FO ∧
      J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can ∧
      h4FixedRootChartSelectedPhysicalCounitV1 Λ O Q_FO 1 (fun _ => 1) id id
        h_FO_to h_FO_from x_s (fun _ => (0 : MPt)) Cs A_FO ∧
      h4FixedRootChartSelectedPhysicalCounitV1 Λ Q_FO Q_can 1 (fun _ => 1) id id
        h_Qtheta h_QthetaInv (fun _ => (0 : MPt)) (fun _ => (0 : MPt)) A_FO A_can ∧
      h4FixedRootChartSelectedPhysicalCounitV1 Λ O Q_can 1 (fun _ => 1) id id
        h_beta h_betaInv x_s (fun _ => (0 : MPt)) Cs A_can

/-! ### 3. Naturality Square `β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}` -/

/-- Simultaneous naturality of the diagram comparisons, curved local-twistor bundle intertwining,
flag, infinity-pair, and optical point-plane pencil under a rooted physical operator comparison
`comp : O₁ → O₂` (`eq:gg-simultaneous-naturality`, manuscript L5302–5309):
1. Induces the physical arrow `(comp.affHom, comp.spin)` and physical spin-isometry `ℛ(f) : g₁ → g₂`;
2. Commuting naturality square `β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}` on canonical models
   `Can(g₁), Can(g₂)` via exact `h4CompAffHom` physical full-spin arrows;
3. Curved descended `𝒯_{LT,ray}` bundle intertwining via `J6MovingBundleComparison` for moving
   holomorphic `SL_4(ℂ)` gauge frames `B i w = P_LT₂ (Φ y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁)`
   with `S_Q₂` holomorphically pinned on an open ball `Metric.ball 0 r_Q` connecting `0` to `Φ 0`
   and anchored at `L = j3InducedLTMatrix comp`;
4. Full-spin equivariance of `i3FullLTConn`, ray ODEs, flag `ℓ ⊂ h` & pairing, optical pencil
   `j4PencilKer`, and infinity pair `(I_cov, I_contra)`. -/
def J6SimultaneousNaturality (Λ : ℂ) {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (g₁ g₂ : MetricField) (ρ' : ℝ)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (comp : OpPhysicalComparison ι κ) : Prop :=
  let L := j3InducedLTMatrix comp
  let C_O₁ := opToCalibratedAffine O₁
  let C_O₂ := opToCalibratedAffine O₂
  IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin ∧
  IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin ∧
  -- Naturality commutation square β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}
  (∃ (κ_can₁ : Type) (_ : Fintype κ_can₁) (n_can₁ : ℕ)
      (S_can₁ : RayTuple κ_can₁) (C_can₁ : CalibratedAffineTuple κ_can₁)
      (Q_can₁ : IndependentOperatorTuple (Fin n_can₁))
      (h_can_to₁ : CalibratedAffineHom κ_can₁ (Fin n_can₁))
      (h_can_from₁ : CalibratedAffineHom (Fin n_can₁) κ_can₁)
      (κ_can₂ : Type) (_ : Fintype κ_can₂) (n_can₂ : ℕ)
      (S_can₂ : RayTuple κ_can₂) (C_can₂ : CalibratedAffineTuple κ_can₂)
      (Q_can₂ : IndependentOperatorTuple (Fin n_can₂))
      (h_can_to₂ : CalibratedAffineHom κ_can₂ (Fin n_can₂))
      (h_can_from₂ : CalibratedAffineHom (Fin n_can₂) κ_can₂)
      (h_beta₁ : CalibratedAffineHom ι (Fin n_can₁))
      (h_betaInv₁ : CalibratedAffineHom (Fin n_can₁) ι)
      (h_beta₂ : CalibratedAffineHom κ (Fin n_can₂))
      (h_betaInv₂ : CalibratedAffineHom (Fin n_can₂) κ)
      (h_CanRf : CalibratedAffineHom (Fin n_can₁) (Fin n_can₂)),
      let C_Qcan₁ := opToCalibratedAffine Q_can₁
      let C_Qcan₂ := opToCalibratedAffine Q_can₂
      J6CanonicalModel Λ g₁ S_can₁ C_can₁ Q_can₁ h_can_to₁ h_can_from₁ ∧
      J6CanonicalModel Λ g₂ S_can₂ C_can₂ Q_can₂ h_can_to₂ h_can_from₂ ∧
      IsCalibratedAffineComparison C_O₁ C_Qcan₁ h_beta₁ ∧ h_beta₁.base = id ∧
      IsCalibratedAffineComparison C_Qcan₁ C_O₁ h_betaInv₁ ∧ h_betaInv₁.base = id ∧
      CalibratedAffineComparisonGermEq C_O₁ C_O₁
        (h4CompAffHom C_Qcan₁ h_beta₁ h_betaInv₁) (idCalibratedAffineHom C_O₁) ∧
      CalibratedAffineComparisonGermEq C_Qcan₁ C_Qcan₁
        (h4CompAffHom C_O₁ h_betaInv₁ h_beta₁) (idCalibratedAffineHom C_Qcan₁) ∧
      IsCalibratedAffineComparison C_O₂ C_Qcan₂ h_beta₂ ∧ h_beta₂.base = id ∧
      IsCalibratedAffineComparison C_Qcan₂ C_O₂ h_betaInv₂ ∧ h_betaInv₂.base = id ∧
      CalibratedAffineComparisonGermEq C_O₂ C_O₂
        (h4CompAffHom C_Qcan₂ h_beta₂ h_betaInv₂) (idCalibratedAffineHom C_O₂) ∧
      CalibratedAffineComparisonGermEq C_Qcan₂ C_Qcan₂
        (h4CompAffHom C_O₂ h_betaInv₂ h_beta₂) (idCalibratedAffineHom C_Qcan₂) ∧
      IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂ h_CanRf comp.spin ∧
      h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
      IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂
        (h4CompAffHom C_O₂ comp.affHom h_beta₂) comp.spin ∧
      IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂
        (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf) comp.spin ∧
      CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
        (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin)
        (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin)) ∧
  -- Genuine curved descended 𝒯_{LT,ray} bundle naturality between g₁ and g₂ along comp.affHom.base
  (∃ (F₁ : Point → Matrix Index Index ℂ) (γ₁ : Point → Point → ℂ → Point)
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
      (i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) = L ∧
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
      (∀ i, ∀ w ∈ U₁' i,
        let y₁ := hitBase i.1 w
        let k₁ := canonDir F₁ i.1 w
        let w₂ := f_ray i w
        ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
          (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
          (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧
            comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
          canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
          B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
          (y₁ = 0 →
            B i w = P_LT₂ (comp.affHom.base 0) k₂ τ *
              i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * L ∧
            (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = L))) ∧
      (∀ i j, ∀ w ∈ O_hit₁' i j,
        f_ray i w ∈ O_hit₂ i.2 j.2 ∧
        f_ray j (φ₁' i j w) = φ₂_hit i.2 j.2 (f_ray i w)) ∧
      J6MovingBundleComparison U₁' O_hit₁' φ₁' T_LT₁' T_LT₂ Prod.snd f_ray B ∧
      (∀ i, ∀ w ∈ U₁' i,
        j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6))) ∧
  -- Full-spin local-twistor connection, ODE, flag, pencil, and infinity-pair equivariance
  L.det = 1 ∧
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
  (∀ (k : Point) (a b : ℂ),
    Matrix.toLin' L '' (j4PencilKer (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
      (j4PencilKer (i3SolderMat (FullSpinGroup.vectorAction comp.spin k)) a b : Set (Fin 4 → ℂ))) ∧
  j3PullbackTwoForm L (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
  j3PushforwardContraTwoForm L (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6)

/-! ### 4. Source-Side Simultaneous Comparison `α_A = Can(η_A) ∘ β_{𝒮_op A}` & Square-Zero Extension -/

/-- Highest square-zero linear extension of the D.5 source obstruction inverse
`c(v) = -L_m(a(v)) + ι_m(Z(v))` over an arbitrary `ℂ`-vector space `V` (representing a highest
square-zero Artin ideal `𝔧` with `𝔪 𝔧 = 0`, Proposition J.5 / Theorem J.6). -/
def J6GeneralSquareZeroCorrection (m : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : V →ₗ[ℂ] D5Q m) (Z : V →ₗ[ℂ] D5W m) : Prop :=
  (∀ v : V, d5SymbolD m (a v) = 0) →
    ∃! c : V →ₗ[ℂ] D5C m,
      (∀ v : V, d5Obstruction m (c v) = -(a v) ∧ d5Record m (c v) = Z v) ∧
      ∀ v : V, c v = -d5L m (a v) + d5Iota m (Z v)

/-- Source-side simultaneous comparison `α_A = Can(η_A) ∘ β_{𝒮_op A} : 𝒫(O_A) ≃ Can(g_A)`
(Theorem J.6, manuscript L5282–5284, L5311–5314): given an admitted source-generated operator
object `O_A` (recovering `g_read = ℛ(O_A)`) with sky-covering root atlas `Cs` and a canonical
source marked Einstein germ `g_A` sharing the same two complete free curvature records and
numerical `Λ`, supplies the marked comparison `η_A : g_read ≃ g_A`, canonical models
`Can(g_read)` and `Can(g_A)`, exact `h4CompAffHom` factorization `h_alpha ≈ h_CanEta ∘ h_beta`
and mutual-inverse roundtrips, and actual rooted physical operator/module comparisons. -/
def J6SourceSideAlphaComparison (Λ : ℂ) {ι α : Type} [Fintype α]
    (O_A : IndependentOperatorTuple ι) (x_s : MPt → MPt)
    {rs : MPt → ι → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) x_s rs)
    (g_read g_A : MetricField) : Prop :=
  let C_A_op := opToCalibratedAffine O_A
  J6SimultaneousOutputDiagram Λ O_A g_read ∧
  germPlusRecord Λ g_read = germPlusRecord Λ g_A ∧
  germMinusRecord Λ g_read = germMinusRecord Λ g_A ∧
  ∃ (η_A : MPt → MPt),
    IsFixedMarkIsometryVia η_A g_read g_A ∧
    ∃ (κ_read : Type) (_ : Fintype κ_read) (n_read : ℕ)
      (S_read : RayTuple κ_read) (C_read : CalibratedAffineTuple κ_read)
      (Q_read : IndependentOperatorTuple (Fin n_read))
      (h_read_to : CalibratedAffineHom κ_read (Fin n_read))
      (h_read_from : CalibratedAffineHom (Fin n_read) κ_read)
      (κ_gA : Type) (_ : Fintype κ_gA) (n_gA : ℕ)
      (S_gA : RayTuple κ_gA) (C_gA : CalibratedAffineTuple κ_gA)
      (Q_gA : IndependentOperatorTuple (Fin n_gA))
      (h_gA_to : CalibratedAffineHom κ_gA (Fin n_gA))
      (h_gA_from : CalibratedAffineHom (Fin n_gA) κ_gA)
      (h_beta : CalibratedAffineHom ι (Fin n_read))
      (h_betaInv : CalibratedAffineHom (Fin n_read) ι)
      (h_CanEta : CalibratedAffineHom (Fin n_read) (Fin n_gA))
      (h_CanEtaInv : CalibratedAffineHom (Fin n_gA) (Fin n_read))
      (h_alpha : CalibratedAffineHom ι (Fin n_gA))
      (h_alphaInv : CalibratedAffineHom (Fin n_gA) ι),
      let C_Qread := opToCalibratedAffine Q_read
      let C_QgA := opToCalibratedAffine Q_gA
      let keep_read : MPt → Fin n_read → H3ModQ → Prop :=
        fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_read.modDom 0 i
      let keep_gA : MPt → Fin n_gA → H3ModQ → Prop :=
        fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_gA.modDom 0 i
      J6CanonicalModel Λ g_read S_read C_read Q_read h_read_to h_read_from ∧
      J6CanonicalModel Λ g_A S_gA C_gA Q_gA h_gA_to h_gA_from ∧
      IsCalibratedAffineComparison C_A_op C_Qread h_beta ∧ h_beta.base =ᶠ[𝓝 (0 : MPt)] id ∧
      IsCalibratedAffineComparison C_Qread C_A_op h_betaInv ∧ h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
      CalibratedAffineComparisonGermEq C_A_op C_A_op
        (h4CompAffHom C_Qread h_beta h_betaInv) (idCalibratedAffineHom C_A_op) ∧
      CalibratedAffineComparisonGermEq C_Qread C_Qread
        (h4CompAffHom C_A_op h_betaInv h_beta) (idCalibratedAffineHom C_Qread) ∧
      IsCalibratedAffineComparison C_Qread C_QgA h_CanEta ∧ h_CanEta.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
      IsCalibratedAffineComparison C_QgA C_Qread h_CanEtaInv ∧
      (h_CanEtaInv.base ∘ h_CanEta.base) =ᶠ[𝓝 (0 : MPt)] id ∧
      (h_CanEta.base ∘ h_CanEtaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
      CalibratedAffineComparisonGermEq C_Qread C_Qread
        (h4CompAffHom C_QgA h_CanEta h_CanEtaInv) (idCalibratedAffineHom C_Qread) ∧
      CalibratedAffineComparisonGermEq C_QgA C_QgA
        (h4CompAffHom C_Qread h_CanEtaInv h_CanEta) (idCalibratedAffineHom C_QgA) ∧
      IsCalibratedAffineComparison C_A_op C_QgA h_alpha ∧ h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
      IsCalibratedAffineComparison C_QgA C_A_op h_alphaInv ∧
      (h_alphaInv.base ∘ h_alpha.base) =ᶠ[𝓝 (0 : MPt)] id ∧
      (h_alpha.base ∘ h_alphaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
      CalibratedAffineComparisonGermEq C_A_op C_QgA h_alpha (h4CompAffHom C_Qread h_beta h_CanEta) ∧
      CalibratedAffineComparisonGermEq C_A_op C_A_op
        (h4CompAffHom C_QgA h_alpha h_alphaInv) (idCalibratedAffineHom C_A_op) ∧
      CalibratedAffineComparisonGermEq C_QgA C_QgA
        (h4CompAffHom C_A_op h_alphaInv h_alpha) (idCalibratedAffineHom C_QgA) ∧
      ∃ (A_read : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_read)
          (fun _ : MPt => Q_read) (fun _ => (0 : MPt)) keep_read)
        (A_gA : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_gA)
          (fun _ : MPt => Q_gA) (fun _ => (0 : MPt)) keep_gA),
        J6SkyCoveringRootAtlas Q_read (fun _ => (0 : MPt)) A_read ∧
        J6SkyCoveringRootAtlas Q_gA (fun _ => (0 : MPt)) A_gA ∧
        h4FixedRootChartSelectedPhysicalCounitV1 Λ O_A Q_read 1 (fun _ => 1) id id
          h_beta h_betaInv x_s (fun _ => (0 : MPt)) Cs A_read ∧
        h4FixedRootChartSelectedPhysicalCounitV1 Λ Q_read Q_gA 1 (fun _ => 1) id id
          h_CanEta h_CanEtaInv (fun _ => (0 : MPt)) (fun _ => (0 : MPt)) A_read A_gA ∧
        h4FixedRootChartSelectedPhysicalCounitV1 Λ O_A Q_gA 1 (fun _ => 1) id id
          h_alpha h_alphaInv x_s (fun _ => (0 : MPt)) Cs A_gA

/-! ### 5. Typed Coupled Lorentz Compatibility (`J_LT` + Curved `𝒯_{LT,ray}` + `Z_U`) -/

/-- Curved descended ray-space local-twistor cocycle duality: two descended `SL_4(ℂ)` cocycles
`T₁, T₂` paired along chart swap `σ_ch` and ray-space antiholomorphic involution `ι_ray` preserve
the Hermitian form `H_LT`, so `J_LT : (𝒯_{LT,ray})_y → (𝒯_{LT,ray}^*)_{ι(y)}` descends globally
across ray-space overlaps. -/
def J6CurvedLorentzPairedCocycle {ι : Type}
    (O₁ : ι → ι → Set (Fin 5 → ℂ))
    (T₁ T₂ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (σ_ch : ι → ι) (ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ)) : Prop :=
  ∀ i j, ∀ w ∈ O₁ i j,
    (T₁ i j w).conjTranspose * j7HermitianH * T₂ (σ_ch i) (σ_ch j) (ι_ray w) = j7HermitianH

/-- Typed coupled Lorentz antilinear duality naturality for a rooted physical comparison `comp`
and numerical `Λ` (valid for ALL `Λ : ℂ` including `Λ = 0`, Theorem J.6 / Proposition J.7,
manuscript L5286, L5318, L5328–5366): intertwines `J_LT` with `L(comp.spin)` and
`L(spinConj comp.spin)`, preserves real Lorentz self-duality, retains the central `(-1, -1)`
sign `-1` on both `𝒯_LT` and `𝒯_LT^*`, exchanges `ℓ ↔ Ann(h)`, `U_X ↔ Ann(U_{X†})`, and
`I_cov ↔ I_contra`, and commutes with finite-jet Schwarz reflection `j7JetConj M`. -/
def J6LorentzDualityNaturality (Λ : ℂ) {ι κ : Type} (comp : OpPhysicalComparison ι κ) : Prop :=
  let L := j3InducedLTMatrix comp
  let L_conj := i3FullSpinMatrix (spinConj comp.spin)
  j7HermitianH.conjTranspose = j7HermitianH ∧
  j7HermitianH * j7HermitianH = 1 ∧
  L = j7FullSpinMatrix comp.spin ∧
  L.conjTranspose * j7HermitianH * L_conj = j7HermitianH ∧
  (∀ Z : Fin 4 → ℂ,
    j7AntilinearDual (L.mulVec Z) = Matrix.vecMul (j7AntilinearDual Z) L_conj⁻¹) ∧
  (IsRealLorentzSpin comp.spin → L.conjTranspose * j7HermitianH * L = j7HermitianH) ∧
  (∀ Z : Fin 4 → ℂ,
    j7AntilinearDual ((i3FullSpinMatrix FullSpinGroup.central).mulVec Z) = -j7AntilinearDual Z ∧
    Matrix.vecMul (j7AntilinearDual Z)
      (i3FullSpinMatrix (spinConj FullSpinGroup.central)⁻¹) = -j7AntilinearDual Z) ∧
  (∀ π : Fin 2 → ℂ, j7AntilinearDual (j1Vec4 0 π) = j1Vec4 (fun i => star (π i)) 0) ∧
  (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
    j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X.conjTranspose) ∧
  j7HermitianH⁻¹ * (i3InfinityCov (Λ / 6)).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose =
    i3InfinityContra (star (Λ / 6)) ∧
  (∀ M : ℕ,
    let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
    j7HermitianHOver (Amplitude.JetAlgebra M) *
        j7JetMatConj M (i3InfinityCovOver (Amplitude.JetAlgebra M) cM) *
        (j7HermitianHOver (Amplitude.JetAlgebra M)).transpose =
      i3InfinityContraOver (Amplitude.JetAlgebra M) (j7JetConj M cM))

end ProjectiveTwistorEinsteinGerms.Cards

end
