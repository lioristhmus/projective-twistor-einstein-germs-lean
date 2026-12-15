module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar2_ordinary_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar3_arrows_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4b_family_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4c_reality_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_complete_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_geometric_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Theorem 9.12: Unified Projective Gravitational Correspondence (`T_9_12_main_correspondence_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 18 registered `D_*` cards
and 7 pinned Mathlib modules) formalizing **Theorem 9.12** of fixed manuscript v1.1
(the v1.1 manuscript, L2011–2026) and assembling the results of Theorem J.6
through ONE unified natural family of comparisons `β_O = Q(θ_O) ∘ ρ_O` and
`α_A = Can(η_A) ∘ β_{𝒮_op A}` on ONE single shared `(P, pick)` (`IsP59RepairPresentation P`,
`pick : SameRootedSourceSelection P`), uniformly for all `Λ : ℂ` (including `Λ = 0`, zero division
by `Λ` or Weyl determinants, zero legacy symbol-law predicates, zero raw frame-generator hypotheses):

1. **Assertion (1)**: Same two unrestricted original classes acting by skew order-1 analytic
   operators (`f1SkewLift`) in one F.1 half-density primitive (no dual-twistor input), nonzero mixed
   principal brackets (`F_{-6} = 24/ζ`), lower-order Moyal commutators (`N = 3`), mixed two-wave
   defect/repair, bilateral weight `+2` / `-6` Čech residue records, finite/analytic nonlinear gluing,
   six flat scale normalizations (`+12 γ`) & arbitrary-order `Λ`-normalization, unconditional highest
   square-zero Artin ideal correction `J6GeneralSquareZeroCorrection`, certified §5 trial-stage J.1 /
   D.9 / H.5 defect-correction coupling & single-`P` filtration preservation, convergent prescribed
   representatives & radial spin-frame lift of Theorem 6.3 (`HasSinglePRoundTrip P`), AND directly
   wired source-side simultaneous comparisons `α_A = Can(η_A) ∘ β_{𝒮_op A}` (with unpacked rooted
   counit legs & operator-level 2-isomorphisms) on `O_A = (pick.operator ...).tuple`.
2. **Assertion (2)**: Complete compact point-module family (H.3 complete 4D moving three-edge family
   & full null Segre quadric, H.3 compact jet/Gevrey gluing, Lemma D.1 5-clause total normal
   cohomology & 4-grid uniqueness, complete-sky cone `𝒬̂`, Schur lemma, G.4 framing), pre-admission
   normal spin transport & conformal tractor splitting (Prop. J.1), rank-4 raywise local-twistor
   bundle `𝒯_{LT,ray}` with volume & flag `ℓ ⊂ h` (`ℓ ⊗ Ann(h) ≃ ℒ⁻¹`, curved ODE cocycle,
   simultaneous output diagram `𝒫(O)`, `β_O = Q(θ_O) ∘ ρ_O`, moving-frame gauge ODE, and off-origin
   `B i w` covariance of `ℓ ⊂ h`, curved optical pencil `j6TransportedPencilPlane`, & `(I_cov, I_contra)`
   from `T_j_6d` Part 3), and optical two-plane `V_γ`, exterior-square matrices `ℱ_spin(X)` /
   `ℱ_spin(D_k X)`, optical point planes `K_{x,γ} = ker ℱ_spin(X(x))`, & completed projective pencil
   `ℙ¹(R)` over any local commutative `ℂ`-algebra `R` (incl. `JetAlgebra M`).
3. **Assertion (3)**: Genuine pre-admission raywise descent equivalence on `J2IsRegularAffineDomain`
   (Einstein admission = independent holomorphic projective-extension predicate ⇔ sky/null/full
   parallel descent of that same selected infinity form, plus Prop. I.3 converse, round-trip, & flat
   `12C` test), same torsor/root-selected infinity pair `(I_cov, I_contra)` (all `Λ : ℂ` incl.
   `Λ = 0` complementary rank-2 splitting & `JetAlgebra M` minors), optical evaluation `V_γ^* ≃ ℰ_{J,γ}`,
   Wronskian `W = 1`, stored clock `t = f(u)`, affine slice `H(I, v) = 1`, compact evaluation
   `X/σ ↔ ε/σ`, sky gluing, moving affine transitions, and finite jets `j^N(t_i / σ_i)`.
4. **Assertion (4)**: Full Theorem 2.4 single-`P` correspondence & both actual Theorem 9.10 inverse
   comparisons `𝒟_op 𝒮_op = 1` and `𝒮_op 𝒟_op ≃ 1` on the whole independently defined domains,
   DIRECTLY feeding the actual unpacked counit comparisons `cTo : 𝒮_op 𝒟_op Q → Q` & `cFrom` into
   `T_j_6` Part III `J6SimultaneousNaturality` and `T_j_6d` Part 2d (explicit 2-isomorphisms) &
   Part 3 (off-origin curved `B i w` covariance), exact operator/module comparison equations
   `J6ActualOpModComparisonRep` retaining non-neutralized `C^s`/`C^t` & `J6NormalizedRepComparison`,
   normalized 2-iso identity shadow & sky-covering uniqueness, and physical point/full-spin Hom
   classes (rooted assembly, faithfulness, unitary intertwiner, literal composition/associativity,
   unconditional moving full-spin arrow lift, nested & cross-refinement descent, explicit
   cross-refinement physical Hom-quotient `Equiv` bijection `e : QRootedOpRef ≃ QCalAff`, central
   Spin `(-1, -1)` separation in both quotients & `(-1, -1) ↦ -1_4 ≠ 1_4`, universal direct
   quantizer `Q(C)`, universal fixed-mark rooted counit, and constructive operator-level counit
   quotient isomorphism `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`).
5. **Assertion (5) — Simultaneous Footer**: Recovery of every marked local analytic Einstein germ
   (all Weyl/Petrov types and every `Λ : ℂ` incl. `Λ = 0` Minkowski limit) with wired `α_A`, typed
   coupled Lorentz restriction combining BOTH curved antilinear duality
   `J_LT : (𝒯_{LT,ray})_y → (𝒯_{LT,ray}^*)_{ι(y)}` (`T_j_7` + `T_j_6` Part V + unconditional
   `T_j_6d` Part 1 across all `Λ : ℝ` incl. `0` + ruling-swap witness) AND H.4 Card 2B/2C
   (`IsRootedOpRealStructureV1` equivalence, `O_flat` inhabitation, anchored global existence
   lifts via `T_h_4c2d_anchored_real_structure_lift_v1` with `h4SameOriginalRootSliceV1`,
   `h4EndpointKeepsRootAtlasV1`, full conjugate-atlas compatibility, & strict `s ≠ 1` rigidity,
   plus simultaneous source-to-curved-duality & anchored operator-real-structure lift on `(P, pick)`),
   and bounded holomorphic families (`H1BoundedIndependentFamilyRelativeV1`, prescribed root-sheaf lift,
   conditioned finite diagrams, moving three-edge family & compact-parameter jet/Gevrey gluing, & `JetAlgebra M`).

Scope notes:
- Includes the 1-conjunct `T_d_1_artin_sky_constancy_v1` in Assertion (2a).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix TensorProduct

/-- Theorem 9.12 (fixed manuscript v1.1, L2011–2026): unified projective gravitational
correspondence on ONE shared `(P, pick)` and ONE unified natural family of comparisons
`β_O = Q(θ_O) ∘ ρ_O` and `α_A = Can(η_A) ∘ β_{𝒮_op A}` across all `Λ : ℂ` (including `Λ = 0`)
and all Weyl types. -/
def D_9_12_v1_payload_at_v1 (P : GenerationPresentation) (pick : SameRootedSourceSelection P) : Prop :=
  let g3Semi : Set F1PhasePt → Set G1ModPt → Set G1ModPt → (F1ZSym → F1ZSym) →
      (G1ModForm → G1ModForm) → Prop :=
    fun U_src W_src W_tgt φ τ =>
      (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
      (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
      (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
        g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
      (∀ d c f, g1ModIsAnalytic d W_src f →
        g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
      (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
        g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))
  let SkyCoversOp : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ → (ι → κ → Set F1PhasePt) → Prop :=
    fun O₁ O₂ c₁ c₂ W =>
      ∀ (i : _) (j : _) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O₁.Q 0 ab1 ab2 z
        let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
        AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
        atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i →
        atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
        atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j →
        atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
        f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W i j
  let SkyCoversIso : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ → (ι → κ → Set F1PhasePt) → Prop :=
    fun O₁ O₂ c₁ c₂ W_eq =>
      (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
        W_eq i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j) ∧
      SkyCoversOp O₁ O₂ c₁ c₂ W_eq
  let SkyCoversOv : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ →
      ι → ι → κ → κ → Set F1PhasePt → Prop :=
    fun O₁ O₂ c₁ c₂ i₁ i₂ j₁ j₂ W_ov =>
      IsOpen W_ov ∧ f1IsConic W_ov ∧
      W_ov ⊆ opCompDov O₁ O₂ c₁.affHom i₁ i₂ j₁ j₂ ∩ opCompDov O₁ O₂ c₂.affHom i₁ i₂ j₁ j₂ ∧
      ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O₁.Q 0 ab1 ab2 z
        let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
        AtlasInChart O₁.OY p i₁ → AtlasInChart O₁.OY p i₂ →
        AtlasInChart O₂.OY p' j₁ → AtlasInChart O₂.OY p' j₂ →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
        f1ContactToPhase (atlasCoord O₂.phiY p' j₁) t' ∈ W_ov
  let ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
    fun w => ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]
  let CurvedLorentzRealPackage : ℝ → MetricField → Prop := fun Λ g =>
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData g F γ ρ₀ r K Tm ∧ IsRadialFrameOn g ρ₀ F ∧ IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn (Λ : ℂ) g F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov ((Λ : ℂ) / 6)) = i3InfinityCov ((Λ : ℂ) / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra ((Λ : ℂ) / 6)) =
            i3InfinityContra ((Λ : ℂ) / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ y : Point, ‖y‖ < ρ₀ →
        g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) ∧
        F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y)) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
        γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) =
          LorentzWavePair.sigma (γ x k t) ∧
        (P_LT x k (star t)).conjTranspose * j7HermitianH *
          P_LT (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t = j7HermitianH) ∧
      (∀ (x k : Point) (t : ℝ), ‖x‖ < r → ‖k‖ < K → ‖(t : ℂ)‖ < Tm →
        LorentzWavePair.sigma x = x → LorentzWavePair.sigma k = k →
        (P_LT x k (t : ℂ)).conjTranspose * j7HermitianH * P_LT x k (t : ℂ) = j7HermitianH) ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ι_ray w ∈ O_hit i.swap j.swap ∧
        φ i.swap j.swap (ι_ray w) = ι_ray (φ i j w) ∧
        hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = star (hitTime F γ Tm e φ i j w)) ∧
      J6CurvedLorentzPairedCocycle O_hit T_LT T_LT Prod.swap ι_ray ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ∀ Z : Fin 4 → ℂ,
          j7AntilinearDual ((T_LT i j w).mulVec Z) =
            Matrix.vecMul (j7AntilinearDual Z) (T_LT i.swap j.swap (ι_ray w))⁻¹ ∧
          j7AntilinearDualComp (j7AntilinearDual Z) = Z)
  let UnpackedCounitRoundtrip : ℂ → ∀ {m n : ℕ}, IndependentOperatorTuple (Fin m) →
      IndependentOperatorTuple (Fin n) → OpPhysicalComparison (Fin m) (Fin n) →
      OpPhysicalComparison (Fin n) (Fin m) → Prop :=
    fun Lam {m n} O₁ O₂ cTo cFrom =>
      let CO₁' := opToCalibratedAffine O₁
      let CO₂' := opToCalibratedAffine O₂
      ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
        (outer : Fin p → Fin m) (mid : Fin p → Fin n)
        (W : Fin m → Set P9Pt) (Z : Fin n → Set P9Pt)
        (P Q : Fin m → Fin n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
        (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
        let cR : OpPhysicalComparison (Fin p) (Fin p) :=
          ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
            fun a b q => cFrom.kOp (mid b) (outer b) (cTo.kOp (outer a) (mid b) q), TR,
            fun a b v => cFrom.FMod (mid b) (outer b) (cTo.FMod (outer a) (mid b) v)⟩
        let cS : OpPhysicalComparison (Fin p) (Fin p) :=
          ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
            fun a b q => cTo.kOp (outer b) (mid b) (cFrom.kOp (mid a) (outer b) q), TS,
            fun a b v => cTo.FMod (outer b) (mid b) (cFrom.FMod (mid a) (outer b) v)⟩
        IsOpFiniteRefinementV2 O₁ R outer ∧ IsOpFiniteRefinementV2 O₂ S mid ∧
        IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
        IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
        IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
        ((∀ b c, h4IsRoundtripUnitOnV1
            (h4RoundtripPhaseSideV1 O₁ O₂ cTo.affHom cFrom.affHom W b c ∩
              opCompPhaseMap O₂ cFrom.affHom c b ⁻¹'
                h4RoundtripPhaseSideV1 O₂ O₁ cFrom.affHom cTo.affHom Z c b)
            (cFrom.kOp c b ∘ cTo.kOp b c) (P b c) ∧
            h4IsRoundtripUnitOnV1
            (h4RoundtripPhaseSideV1 O₂ O₁ cFrom.affHom cTo.affHom Z c b ∩
              opCompPhaseMap O₁ cTo.affHom b c ⁻¹'
                h4RoundtripPhaseSideV1 O₁ O₂ cTo.affHom cFrom.affHom W b c)
            (cTo.kOp b c ∘ cFrom.kOp c b) (Q b c)) ∧
          IsOpPhysicalComparisonV2 R R 1 (fun _ => 1) id id (h4IdOpComparison R 1) ∧
          IsOpPhysicalComparisonV2 S S 1 (fun _ => 1) id id (h4IdOpComparison S 1) ∧
          IsOpPhysicalComparisonV2 R R 1 (fun _ => 1) id id cR ∧
          IsOpPhysicalComparisonV2 S S 1 (fun _ => 1) id id cS ∧
          OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
          OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
          (∀ a b, UR a b = f1ZProd 0 0
            (cFrom.kOp (mid b) (outer b) (f1ZProd 0 0
              (f1ZAdjoint 0 (O₂.COp (mid b) (mid b) (mid b)))
              (f1ZAdjoint 0 (cTo.TOp (outer b) (outer a) (mid b) (mid b)))))
            (P (outer b) (mid b))) ∧
          (∀ a b, US a b = f1ZProd 0 0
            (cTo.kOp (outer b) (mid b) (f1ZProd 0 0
              (f1ZAdjoint 0 (O₁.COp (outer b) (outer b) (outer b)))
              (f1ZAdjoint 0 (cFrom.TOp (mid b) (mid a) (outer b) (outer b)))))
            (Q (outer b) (mid b)))) ∧
        OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) cR ∧
        OpPhysicalHomEquivV2 S S (h4IdOpComparison S 1) cS ∧
        j3RelativeLTMatrix (h4IdOpComparison R 1) cR = 1 ∧
        j3RelativeLTMatrix (h4IdOpComparison S 1) cS = 1
  let UnpackedCounitLeg : ∀ {ι κ : Type}, ℂ → IndependentOperatorTuple ι →
      IndependentOperatorTuple κ → CalibratedAffineHom ι κ → CalibratedAffineHom κ ι → Prop :=
    fun {ι κ} Lam O1 O2 h g =>
      let C := opToCalibratedAffine O1
      let D := opToCalibratedAffine O2
      ∃ (m₀ n₀ : ℕ) (ref₁ : Fin m₀ → ι) (ref₂ : Fin n₀ → κ)
        (U₁ : Fin m₀ → Set P9Pt) (U₂ : Fin n₀ → Set P9Pt)
        (R₁ : H4C2cChosenRefinement Lam O1 ref₁ U₁) (R₂ : H4C2cChosenRefinement Lam O2 ref₂ U₂),
        let CO₁ := opToCalibratedAffine R₁.object
        let CO₂ := opToCalibratedAffine R₂.object
        let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
        let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
        IsCalibratedAffineComparison CO₁ CO₂ h₀ ∧ IsCalibratedAffineComparison CO₂ CO₁ g₀ ∧
        h₀.base = h.base ∧ g₀.base = g.base ∧
        ∃ (m n : ℕ) (ref1 : Fin m → Fin m₀) (ref2 : Fin n → Fin n₀)
          (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
          (R1 : H4C2cChosenRefinement Lam R₁.object ref1 U1)
          (R2 : H4C2cChosenRefinement Lam R₂.object ref2 U2)
          (γ' δ' : Type) (fγ' : Fintype γ') (fδ' : Fintype δ'),
          letI := fγ'
          letI := fδ'
          let retain1 : MPt → Fin m → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom 0 a
          let retain2 : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom 0 a
          ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
            (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
            (cTo : OpPhysicalComparison (Fin m) (Fin n))
            (cFrom : OpPhysicalComparison (Fin n) (Fin m))
            (hTo0 : cTo.affHom.base 0 = 0) (hFrom0 : cFrom.affHom.base 0 = 0),
            let CO₁' := opToCalibratedAffine R1.object
            let CO₂' := opToCalibratedAffine R2.object
            IsOpFiniteRefinementV2 R₁.object R1.object ref1 ∧
            IsOpFiniteRefinementV2 R₂.object R2.object ref2 ∧
            h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
            cTo.spin = 1 ∧ cFrom.spin = 1 ∧
            cTo.affHom.base = h₀.base ∧ cFrom.affHom.base = g₀.base ∧
            IsCalibratedAffineComparison CO₁' CO₂' cTo.affHom ∧
            IsCalibratedAffineComparison CO₂' CO₁' cFrom.affHom ∧
            CalibratedAffinePhysicalArrowGermEq CO₁' CO₂'
              (cTo.affHom, 1) (h4CompAffHom CO₂ (h4CompAffHom CO₁ R1.fromHom h₀) R2.toHom, 1) ∧
            CalibratedAffinePhysicalArrowGermEq CO₂' CO₁'
              (cFrom.affHom, 1) (h4CompAffHom CO₁ (h4CompAffHom CO₂ R2.fromHom g₀) R1.toHom, 1) ∧
            CalibratedAffineComparisonGermEq CO₁' CO₁'
              (h4CompAffHom CO₂' cTo.affHom cFrom.affHom) (idCalibratedAffineHom CO₁') ∧
            CalibratedAffineComparisonGermEq CO₂' CO₂'
              (h4CompAffHom CO₁' cFrom.affHom cTo.affHom) (idCalibratedAffineHom CO₂') ∧
            IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id cTo N1 (hTo0.symm ▸ N2) ∧
            IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id cFrom N2 (hFrom0.symm ▸ N1) ∧
            UnpackedCounitRoundtrip Lam R1.object R2.object cTo cFrom
  let UnpackedBeta2Iso : ℂ → ∀ {ι : Type}, IndependentOperatorTuple ι → MetricField → Prop :=
    fun Λ {ι} O gE =>
      let C := opToCalibratedAffine O
      ∃ (κ_can : Type) (_ : Fintype κ_can) (n_FO n_can : ℕ)
        (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
        (Q_FO : IndependentOperatorTuple (Fin n_FO)) (Q_can : IndependentOperatorTuple (Fin n_can))
        (h_FO_to : CalibratedAffineHom ι (Fin n_FO)) (h_FO_from : CalibratedAffineHom (Fin n_FO) ι)
        (h_theta : CalibratedAffineHom ι κ_can) (h_thetaInv : CalibratedAffineHom κ_can ι)
        (h_can_to : CalibratedAffineHom κ_can (Fin n_can)) (h_can_from : CalibratedAffineHom (Fin n_can) κ_can)
        (h_Qtheta : CalibratedAffineHom (Fin n_FO) (Fin n_can)) (h_QthetaInv : CalibratedAffineHom (Fin n_can) (Fin n_FO))
        (h_beta : CalibratedAffineHom ι (Fin n_can)) (h_betaInv : CalibratedAffineHom (Fin n_can) ι),
        let C_FO := opToCalibratedAffine Q_FO; let C_Qcan := opToCalibratedAffine Q_can
        J6CanonicalModel Λ gE S_can C_can Q_can h_can_to h_can_from ∧
        IsIndependentOperatorObjectV2 Λ Q_FO ∧ Q_FO.e0 = O.e0 ∧ Q_FO.beta0 = O.beta0 ∧ CalibratedAffineRecovers C_FO gE ∧
        IsCalibratedAffineComparison C C_FO h_FO_to ∧ h_FO_to.base = id ∧
        IsCalibratedAffineComparison C_FO C h_FO_from ∧ h_FO_from.base = id ∧
        CalibratedAffineComparisonGermEq C C (h4CompAffHom C_FO h_FO_to h_FO_from) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_FO C_FO (h4CompAffHom C h_FO_from h_FO_to) (idCalibratedAffineHom C_FO) ∧
        IsCalibratedAffineComparison C C_can h_theta ∧ h_theta.base = id ∧
        IsCalibratedAffineComparison C_can C h_thetaInv ∧ h_thetaInv.base = id ∧
        CalibratedAffineComparisonGermEq C C (h4CompAffHom C_can h_theta h_thetaInv) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_can C_can (h4CompAffHom C h_thetaInv h_theta) (idCalibratedAffineHom C_can) ∧
        IsCalibratedAffineComparison C_FO C_Qcan h_Qtheta ∧ h_Qtheta.base =ᶠ[𝓝 (0 : MPt)] id ∧
        IsCalibratedAffineComparison C_Qcan C_FO h_QthetaInv ∧ h_QthetaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq C_FO C_Qcan h_Qtheta (h4CompAffHom C_can (h4CompAffHom C h_FO_from h_theta) h_can_to) ∧
        CalibratedAffineComparisonGermEq C_FO C_FO (h4CompAffHom C_Qcan h_Qtheta h_QthetaInv) (idCalibratedAffineHom C_FO) ∧
        CalibratedAffineComparisonGermEq C_Qcan C_Qcan (h4CompAffHom C_FO h_QthetaInv h_Qtheta) (idCalibratedAffineHom C_Qcan) ∧
        IsCalibratedAffineComparison C C_Qcan h_beta ∧ h_beta.base =ᶠ[𝓝 (0 : MPt)] id ∧
        IsCalibratedAffineComparison C_Qcan C h_betaInv ∧ h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq C C_Qcan h_beta (h4CompAffHom C_FO h_FO_to h_Qtheta) ∧
        CalibratedAffineComparisonGermEq C C (h4CompAffHom C_Qcan h_beta h_betaInv) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_Qcan C_Qcan (h4CompAffHom C h_betaInv h_beta) (idCalibratedAffineHom C_Qcan) ∧
        UnpackedCounitLeg Λ O Q_FO h_FO_to h_FO_from ∧
        UnpackedCounitLeg Λ Q_FO Q_can h_Qtheta h_QthetaInv ∧
        UnpackedCounitLeg Λ O Q_can h_beta h_betaInv ∧
        ∀ {α' β' : Type} [Fintype α'] [Fintype β'] {rs' : MPt → ι → H3ModQ → Prop} {rt' : MPt → Fin n_can → H3ModQ → Prop}
          (c_comp c_dir : OpPhysicalComparison ι (Fin n_can))
          (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O) (fun _ => (0 : MPt)) rs')
          (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_can) (fun _ => c_comp.affHom.base 0) rt')
          (Ct_dir : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_can) (fun _ => c_dir.affHom.base 0) rt'),
          h4RootSliceStandardAtV1 Ct_comp → (∀ h0 : c_comp.affHom.base 0 = c_dir.affHom.base 0, h0 ▸ Ct_comp = Ct_dir) →
          IsRootedOpPhysicalComparisonV1 O Q_can 1 (fun _ => 1) id id c_comp Cs' Ct_comp →
          IsRootedOpPhysicalComparisonV1 O Q_can 1 (fun _ => 1) id id c_dir Cs' Ct_dir →
          CalibratedAffinePhysicalArrowGermEq C C_Qcan (c_comp.affHom, c_comp.spin) (h4CompAffHom C_FO h_FO_to h_Qtheta, 1) →
          CalibratedAffinePhysicalArrowGermEq C C_Qcan (c_dir.affHom, c_dir.spin) (h_beta, 1) →
          ∃ P_u : ι → Fin n_can → F1ZSym,
            OpNormalizedCompIsoV2 O Q_can c_comp c_dir P_u ∧ OpPhysicalHomEquivV2 O Q_can c_comp c_dir ∧ j3RelativeLTMatrix c_comp c_dir = 1 ∧
            (∀ P' : ι → Fin n_can → F1ZSym, OpNormalizedCompIsoV2 O Q_can c_comp c_dir P' →
              ∃ W_eq : ι → Fin n_can → Set F1PhasePt, SkyCoversIso O Q_can c_comp c_dir W_eq ∧ ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P_u i j)) ∧
            (∀ (i₁ i₂ : ι) (j₁ j₂ : Fin n_can) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
              c_comp.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
              ∃ W_ov : Set F1PhasePt, SkyCoversOv O Q_can c_comp c_dir i₁ i₂ j₁ j₂ W_ov ∧
                J6NormalizedRepComparison W_ov (Q_can.phiOp j₁ j₂) (c_dir.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P_u i₁ j₁) (P_u i₂ j₂))
  let UnpackedAlpha2Iso : ℂ → ∀ {ι : Type}, IndependentOperatorTuple ι → MetricField → MetricField → Prop :=
    fun Λ {ι} O_A g_read g_A =>
      let C_A_op := opToCalibratedAffine O_A
      ∃ (η_A : MPt → MPt), IsFixedMarkIsometryVia η_A g_read g_A ∧
        ∃ (κ_read : Type) (_ : Fintype κ_read) (n_read : ℕ)
          (S_read : RayTuple κ_read) (C_read : CalibratedAffineTuple κ_read) (Q_read : IndependentOperatorTuple (Fin n_read))
          (h_read_to : CalibratedAffineHom κ_read (Fin n_read)) (h_read_from : CalibratedAffineHom (Fin n_read) κ_read)
          (κ_gA : Type) (_ : Fintype κ_gA) (n_gA : ℕ)
          (S_gA : RayTuple κ_gA) (C_gA : CalibratedAffineTuple κ_gA) (Q_gA : IndependentOperatorTuple (Fin n_gA))
          (h_gA_to : CalibratedAffineHom κ_gA (Fin n_gA)) (h_gA_from : CalibratedAffineHom (Fin n_gA) κ_gA)
          (h_beta : CalibratedAffineHom ι (Fin n_read)) (h_betaInv : CalibratedAffineHom (Fin n_read) ι)
          (h_CanEta : CalibratedAffineHom (Fin n_read) (Fin n_gA)) (h_CanEtaInv : CalibratedAffineHom (Fin n_gA) (Fin n_read))
          (h_alpha : CalibratedAffineHom ι (Fin n_gA)) (h_alphaInv : CalibratedAffineHom (Fin n_gA) ι),
          let C_Qread := opToCalibratedAffine Q_read; let C_QgA := opToCalibratedAffine Q_gA
          J6CanonicalModel Λ g_read S_read C_read Q_read h_read_to h_read_from ∧
          J6CanonicalModel Λ g_A S_gA C_gA Q_gA h_gA_to h_gA_from ∧
          IsCalibratedAffineComparison C_A_op C_Qread h_beta ∧ h_beta.base =ᶠ[𝓝 (0 : MPt)] id ∧
          IsCalibratedAffineComparison C_Qread C_A_op h_betaInv ∧ h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_A_op C_A_op (h4CompAffHom C_Qread h_beta h_betaInv) (idCalibratedAffineHom C_A_op) ∧
          CalibratedAffineComparisonGermEq C_Qread C_Qread (h4CompAffHom C_A_op h_betaInv h_beta) (idCalibratedAffineHom C_Qread) ∧
          IsCalibratedAffineComparison C_Qread C_QgA h_CanEta ∧ h_CanEta.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
          IsCalibratedAffineComparison C_QgA C_Qread h_CanEtaInv ∧
          (h_CanEtaInv.base ∘ h_CanEta.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h_CanEta.base ∘ h_CanEtaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_Qread C_Qread (h4CompAffHom C_QgA h_CanEta h_CanEtaInv) (idCalibratedAffineHom C_Qread) ∧
          CalibratedAffineComparisonGermEq C_QgA C_QgA (h4CompAffHom C_Qread h_CanEtaInv h_CanEta) (idCalibratedAffineHom C_QgA) ∧
          IsCalibratedAffineComparison C_A_op C_QgA h_alpha ∧ h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
          IsCalibratedAffineComparison C_QgA C_A_op h_alphaInv ∧
          (h_alphaInv.base ∘ h_alpha.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h_alpha.base ∘ h_alphaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_A_op C_QgA h_alpha (h4CompAffHom C_Qread h_beta h_CanEta) ∧
          CalibratedAffineComparisonGermEq C_A_op C_A_op (h4CompAffHom C_QgA h_alpha h_alphaInv) (idCalibratedAffineHom C_A_op) ∧
          CalibratedAffineComparisonGermEq C_QgA C_QgA (h4CompAffHom C_A_op h_alphaInv h_alpha) (idCalibratedAffineHom C_QgA) ∧
          UnpackedCounitLeg Λ O_A Q_read h_beta h_betaInv ∧
          UnpackedCounitLeg Λ Q_read Q_gA h_CanEta h_CanEtaInv ∧
          UnpackedCounitLeg Λ O_A Q_gA h_alpha h_alphaInv ∧
          ∀ {α' β' : Type} [Fintype α'] [Fintype β'] {rs' : MPt → ι → H3ModQ → Prop} {rt' : MPt → Fin n_gA → H3ModQ → Prop}
            (c_comp c_dir : OpPhysicalComparison ι (Fin n_gA))
            (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O_A) (fun _ => (0 : MPt)) rs')
            (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_gA) (fun _ => c_comp.affHom.base 0) rt')
            (Ct_dir : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_gA) (fun _ => c_dir.affHom.base 0) rt'),
            h4RootSliceStandardAtV1 Ct_comp → (∀ h0 : c_comp.affHom.base 0 = c_dir.affHom.base 0, h0 ▸ Ct_comp = Ct_dir) →
            IsRootedOpPhysicalComparisonV1 O_A Q_gA 1 (fun _ => 1) id id c_comp Cs' Ct_comp →
            IsRootedOpPhysicalComparisonV1 O_A Q_gA 1 (fun _ => 1) id id c_dir Cs' Ct_dir →
            CalibratedAffinePhysicalArrowGermEq C_A_op C_QgA (c_comp.affHom, c_comp.spin) (h4CompAffHom C_Qread h_beta h_CanEta, 1) →
            CalibratedAffinePhysicalArrowGermEq C_A_op C_QgA (c_dir.affHom, c_dir.spin) (h_alpha, 1) →
            ∃ P_u : ι → Fin n_gA → F1ZSym,
              OpNormalizedCompIsoV2 O_A Q_gA c_comp c_dir P_u ∧ OpPhysicalHomEquivV2 O_A Q_gA c_comp c_dir ∧ j3RelativeLTMatrix c_comp c_dir = 1 ∧
              (∀ P' : ι → Fin n_gA → F1ZSym, OpNormalizedCompIsoV2 O_A Q_gA c_comp c_dir P' →
                ∃ W_eq : ι → Fin n_gA → Set F1PhasePt, SkyCoversIso O_A Q_gA c_comp c_dir W_eq ∧ ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P_u i j)) ∧
              (∀ (i₁ i₂ : ι) (j₁ j₂ : Fin n_gA) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
                c_comp.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
                ∃ W_ov : Set F1PhasePt, SkyCoversOv O_A Q_gA c_comp c_dir i₁ i₂ j₁ j₂ W_ov ∧
                  J6NormalizedRepComparison W_ov (Q_gA.phiOp j₁ j₂) (c_dir.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P_u i₁ j₁) (P_u i₂ j₂))
  let UnpackedNatSquare2Iso : ℂ → ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      MetricField → MetricField → ℝ → (Point → Matrix Index Index ℂ) → (Point → Point) → (Point → Point) →
      OpPhysicalComparison ι κ → Prop :=
    fun Λ {ι κ} O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp =>
      let C_O₁ := opToCalibratedAffine O₁; let C_O₂ := opToCalibratedAffine O₂
      ∃ (κ_can₁ : Type) (_ : Fintype κ_can₁) (n_can₁ : ℕ)
        (S_can₁ : RayTuple κ_can₁) (C_can₁ : CalibratedAffineTuple κ_can₁) (Q_can₁ : IndependentOperatorTuple (Fin n_can₁))
        (h_can_to₁ : CalibratedAffineHom κ_can₁ (Fin n_can₁)) (h_can_from₁ : CalibratedAffineHom (Fin n_can₁) κ_can₁)
        (κ_can₂ : Type) (_ : Fintype κ_can₂) (n_can₂ : ℕ)
        (S_can₂ : RayTuple κ_can₂) (C_can₂ : CalibratedAffineTuple κ_can₂) (Q_can₂ : IndependentOperatorTuple (Fin n_can₂))
        (h_can_to₂ : CalibratedAffineHom κ_can₂ (Fin n_can₂)) (h_can_from₂ : CalibratedAffineHom (Fin n_can₂) κ_can₂)
        (h_beta₁ : CalibratedAffineHom ι (Fin n_can₁)) (h_betaInv₁ : CalibratedAffineHom (Fin n_can₁) ι)
        (h_beta₂ : CalibratedAffineHom κ (Fin n_can₂)) (h_betaInv₂ : CalibratedAffineHom (Fin n_can₂) κ)
        (h_CanRf : CalibratedAffineHom (Fin n_can₁) (Fin n_can₂)),
        let C_Qcan₁ := opToCalibratedAffine Q_can₁; let C_Qcan₂ := opToCalibratedAffine Q_can₂
        (J6CanonicalModel Λ g₁ S_can₁ C_can₁ Q_can₁ h_can_to₁ h_can_from₁ ∧
          J6CanonicalModel Λ g₂ S_can₂ C_can₂ Q_can₂ h_can_to₂ h_can_from₂ ∧
          IsCalibratedAffineComparison C_O₁ C_Qcan₁ h_beta₁ ∧ h_beta₁.base = id ∧
          IsCalibratedAffineComparison C_Qcan₁ C_O₁ h_betaInv₁ ∧ h_betaInv₁.base = id ∧
          CalibratedAffineComparisonGermEq C_O₁ C_O₁ (h4CompAffHom C_Qcan₁ h_beta₁ h_betaInv₁) (idCalibratedAffineHom C_O₁) ∧
          CalibratedAffineComparisonGermEq C_Qcan₁ C_Qcan₁ (h4CompAffHom C_O₁ h_betaInv₁ h_beta₁) (idCalibratedAffineHom C_Qcan₁) ∧
          IsCalibratedAffineComparison C_O₂ C_Qcan₂ h_beta₂ ∧ h_beta₂.base = id ∧
          IsCalibratedAffineComparison C_Qcan₂ C_O₂ h_betaInv₂ ∧ h_betaInv₂.base = id ∧
          CalibratedAffineComparisonGermEq C_O₂ C_O₂ (h4CompAffHom C_Qcan₂ h_beta₂ h_betaInv₂) (idCalibratedAffineHom C_O₂) ∧
          CalibratedAffineComparisonGermEq C_Qcan₂ C_Qcan₂ (h4CompAffHom C_O₂ h_betaInv₂ h_beta₂) (idCalibratedAffineHom C_Qcan₂) ∧
          IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂ h_CanRf comp.spin ∧
          h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
          IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂ (h4CompAffHom C_O₂ comp.affHom h_beta₂) comp.spin ∧
          IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂ (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf) comp.spin ∧
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
            (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin) (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin)) ∧
        h4HasLocalSkyModuleDataV1 Q_can₂ 0 ∧
        ∀ {α β : Type} [Fintype α] [Fintype β] {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → Fin n_can₂ → H3ModQ → Prop}
          (c_top c_bot : OpPhysicalComparison ι (Fin n_can₂))
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
          (Ct_top : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Q_can₂) (fun _ => c_top.affHom.base 0) rt)
          (Ct_bot : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Q_can₂) (fun _ => c_bot.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 Q_can₂ (c_top.affHom.base 0) → h4RootSliceStandardAtV1 Ct_top →
          (∀ h0 : c_top.affHom.base 0 = c_bot.affHom.base 0, h0 ▸ Ct_top = Ct_bot) →
          IsRootedOpPhysicalComparisonV1 O₁ Q_can₂ ρ' E₂ φ₂ ψ₂ c_top Cs Ct_top →
          IsRootedOpPhysicalComparisonV1 O₁ Q_can₂ ρ' E₂ φ₂ ψ₂ c_bot Cs Ct_bot →
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂ (c_top.affHom, c_top.spin) (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin) →
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂ (c_bot.affHom, c_bot.spin) (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin) →
          ∃ P_u : ι → Fin n_can₂ → F1ZSym,
            OpNormalizedCompIsoV2 O₁ Q_can₂ c_top c_bot P_u ∧ OpPhysicalHomEquivV2 O₁ Q_can₂ c_top c_bot ∧
            c_top.spin = comp.spin ∧ c_bot.spin = comp.spin ∧
            j3InducedLTMatrix c_top = j3InducedLTMatrix comp ∧ j3InducedLTMatrix c_bot = j3InducedLTMatrix comp ∧
            j3RelativeLTMatrix c_top c_bot = 1 ∧
            (∀ P' : ι → Fin n_can₂ → F1ZSym, OpNormalizedCompIsoV2 O₁ Q_can₂ c_top c_bot P' →
              ∃ W_eq : ι → Fin n_can₂ → Set F1PhasePt, SkyCoversIso O₁ Q_can₂ c_top c_bot W_eq ∧ ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P_u i j)) ∧
            (∀ (i₁ i₂ : ι) (j₁ j₂ : Fin n_can₂) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
              c_top.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
              ∃ W_ov : Set F1PhasePt, SkyCoversOv O₁ Q_can₂ c_top c_bot i₁ i₂ j₁ j₂ W_ov ∧
                J6NormalizedRepComparison W_ov (Q_can₂.phiOp j₁ j₂) (c_bot.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P_u i₁ j₁) (P_u i₂ j₂)) ∧
            (∀ c_flip : OpPhysicalComparison ι (Fin n_can₂), c_flip.spin = FullSpinGroup.central * comp.spin →
              c_flip.spin ≠ c_top.spin ∧ j3RelativeLTMatrix c_top c_flip = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
              ¬ OpPhysicalHomEquivV2 O₁ Q_can₂ c_top c_flip)
  let OffOriginMovingFlagPencilCov : ℂ → ∀ {ι κ : Type},
      MetricField → MetricField → (Point → Matrix Index Index ℂ) → (Point → Point) → (Point → Point) →
      OpPhysicalComparison ι κ → Prop :=
    fun Λ {_ _} g₁ g₂ E₂ φ₂ ψ₂ comp =>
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
        let φ₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) → (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
          fun i j w => φ₁ i.1 j.1 w
        let O_hit₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) → Set (Fin 5 → ℂ) :=
          fun i j => {w | w ∈ U₁' i ∧ w ∈ O_hit₁ i.1 j.1 ∧ φ₁ i.1 j.1 w ∈ U₁' j}
        let T_LT₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
          fun i j w => T_LT₁ i.1 j.1 w
        IsHitFlowData g₁ F₁ γ₁ ρ₁ r₁ K₁ T₁ ∧ IsRadialFrameOn g₁ ρ₁ F₁ ∧ IsHitTransition F₁ γ₁ T₁ r₁ e φ₁ ∧
        (∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
          J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁) (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t)) ∧
        J2IsDescendedLTBundleCocycle U₁ O_hit₁ φ₁ T_LT₁ ∧
        IsHitFlowData g₂ F₂ γ₂ ρ₂ r₂ K₂ T₂ ∧ IsRadialFrameOn g₂ ρ₂ F₂ ∧ IsHitTransition F₂ γ₂ T₂ r₂ e φ₂_hit ∧
        (∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
          J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂) (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t)) ∧
        J2IsDescendedLTBundleCocycle U₂ O_hit₂ φ₂_hit T_LT₂ ∧
        0 < r_Q ∧ r_Q ≤ r₂ / 5 ∧ ‖comp.affHom.base 0‖ < r_Q ∧ S_Q₂ 0 = 1 ∧
        (∀ a b : Fin 2, DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
          DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q)) ∧
        (∀ y : Point, ‖y‖ < r_Q → φ₂ (ψ₂ y) = y ∧
          FullSpinGroup.vectorMatrix (S_Q₂ y) = (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y))) ∧
        S_Φ 0 = S_Q₂ (comp.affHom.base 0) * comp.spin ∧
        (i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) = j3InducedLTMatrix comp ∧
        (∀ a b : Fin 2, DifferentiableOn ℂ (fun y => (S_Φ y).1.val a b) (Metric.ball (0 : Point) r₁) ∧
          DifferentiableOn ℂ (fun y => (S_Φ y).2.val a b) (Metric.ball (0 : Point) r₁)) ∧
        (∀ y : Point, ‖y‖ < r₁ → ‖comp.affHom.base y‖ < r₂ / 5 ∧
          FullSpinGroup.vectorMatrix (S_Φ y) = (F₂ (comp.affHom.base y))⁻¹ * ActualNonlinearMetricPullback.jacobian comp.affHom.base y * F₁ y) ∧
        (∀ i, IsOpen (U₁' i) ∧ U₁' i ⊆ U₁ i.1 ∧ DifferentiableOn ℂ (f_ray i) (U₁' i) ∧ Set.MapsTo (f_ray i) (U₁' i) (U₂ i.2)) ∧
        (∀ (c₁ : Bool × Bool) (z : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          ∃ c₂ : Bool × Bool, (![0, 0, 0, z.1, z.2] : Fin 5 → ℂ) ∈ U₁' (c₁, c₂)) ∧
        (∀ i j, ∀ w ∈ O_hit₁' i j, f_ray i w ∈ O_hit₂ i.2 j.2 ∧ f_ray j (φ₁' i j w) = φ₂_hit i.2 j.2 (f_ray i w)) ∧
        J6MovingBundleComparison U₁' O_hit₁' φ₁' T_LT₁' T_LT₂ Prod.snd f_ray B ∧
        ∀ i, ∀ w ∈ U₁' i,
          let y₁ := hitBase i.1 w; let k₁ := canonDir F₁ i.1 w; let w₂ := f_ray i w
          let κ₁ := p1Spinor i.1.1 (w 3); let π₁ := p1Spinor i.1.2 (w 4)
          let κ₂ := p1Spinor i.2.1 (w₂ 3); let π₂ := p1Spinor i.2.2 (w₂ 4)
          let μ₁ := i3SolderMat (nullDir i.1 (hitDir w)); let μ₂ := i3SolderMat (nullDir i.2 (hitDir w₂))
          ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
            (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
            (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧ comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
            canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
            B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
            (y₁ = 0 → B i w = P_LT₂ (comp.affHom.base 0) k₂ τ * i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * j3InducedLTMatrix comp ∧
              (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = j3InducedLTMatrix comp)) ∧
            (B i w).det = 1 ∧
            (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam * s ∧
              (B i w).mulVec (j2FlagVec π₁) = β • j2FlagVec π₂ ∧
              Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹ = α • j2FlagCovec κ₂) ∧
            (Matrix.toLin' (B i w) '' (j2FlagLine π₁ : Set (Fin 4 → ℂ)) = (j2FlagLine π₂ : Set (Fin 4 → ℂ))) ∧
            (Matrix.toLin' (B i w) '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) = (j2FlagHyperplane κ₂ : Set (Fin 4 → ℂ))) ∧
            (Matrix.toLin' ((B i w)⁻¹).transpose '' (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ)) = (j2FlagAnnLine κ₂ : Set (Fin 4 → ℂ))) ∧
            (∀ v : MPt, j2FlagLinePairing ((B i w).mulVec (j2FlagVec π₁)) (Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹) v = (lam * s) * rayKodModel κ₂ π₂ v) ∧
            (∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
                j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ) (i3SolderMat (FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)))) a b ∧
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
                j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ) (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a (lam * b) ∧
              Module.finrank ℂ (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b)) = 2 ∧
              (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) : Set (Fin 4 → ℂ)) =
                (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (B i w) (j4PencilMat μ₁ a b))) : Set (Fin 4 → ℂ)) ∧
              j2FlagLine π₂ ≤ Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ∧
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ≤ j2FlagHyperplane κ₂ ∧
              ∃ a' b' : ℂ, (a' ≠ 0 ∨ b' ≠ 0) ∧
                Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) = j6TransportedPencilPlane 1 μ₂ a' b' ∧
                ∀ a'' b'' : ℂ, (a'' ≠ 0 ∨ b'' ≠ 0) →
                  j6TransportedPencilPlane 1 μ₂ a'' b'' = j6TransportedPencilPlane 1 μ₂ a' b' →
                  ∃ u : ℂˣ, a'' = (u : ℂ) * a' ∧ b'' = (u : ℂ) * b') ∧
            (∀ (Ex₁ : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ μ a b) = j6TransportedPencilPlane (B i w * Ex₁) μ a b) ∧
            (∀ (Ex₁ Ex₂ : Matrix (Fin 4) (Fin 4) ℂ) (S : FullSpinGroup.Spin) (v : Point) (a b : ℂ),
              B i w * Ex₁ = Ex₂ * i3FullSpinMatrix S →
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ (i3SolderMat v) a b) =
                j6TransportedPencilPlane Ex₂ (i3SolderMat (FullSpinGroup.vectorAction S v)) a b) ∧
            j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
            j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6) ∧
            (Λ = 0 → Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧
              Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2) ∧
            (Λ ≠ 0 → Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 4) ∧
            ∀ M : ℕ,
              let BM : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) := (B i w).map (algebraMap ℂ (Amplitude.JetAlgebra M))
              let BM_inv : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) := (B i w)⁻¹.map (algebraMap ℂ (Amplitude.JetAlgebra M))
              let cM₀ : Amplitude.JetAlgebra M := algebraMap ℂ (Amplitude.JetAlgebra M) (Λ / 6)
              let LM : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) := (i3FullSpinMatrix (S_Φ y₁)).map (algebraMap ℂ (Amplitude.JetAlgebra M))
              let LM_inv : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) := (i3FullSpinMatrix (S_Φ y₁)⁻¹).map (algebraMap ℂ (Amplitude.JetAlgebra M))
              let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
              BM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ * BM_inv = i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ ∧
              BM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ * BM.transpose = i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ ∧
              LM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM * LM_inv = i3InfinityCovOver (Amplitude.JetAlgebra M) cM ∧
              LM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM * LM.transpose = i3InfinityContraOver (Amplitude.JetAlgebra M) cM
  let UnpackedCounitNatDiag : ℂ → ∀ {m n : ℕ} {γ' δ' : Type} [Fintype γ'] [Fintype δ'],
      (O₁ : IndependentOperatorTuple (Fin m)) → (O₂ : IndependentOperatorTuple (Fin n)) →
      ∀ {r1 : MPt → Fin m → H3ModQ → Prop} {r2 : MPt → Fin n → H3ModQ → Prop},
      H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => O₁) (fun _ => (0 : MPt)) r1 →
      H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => O₂) (fun _ => (0 : MPt)) r2 →
      (cTo : OpPhysicalComparison (Fin m) (Fin n)) → (cFrom : OpPhysicalComparison (Fin n) (Fin m)) →
      cTo.affHom.base 0 = 0 → cFrom.affHom.base 0 = 0 → Prop :=
    fun Λ {_ _ _ _} _ _ O₁ O₂ {_ _} N1 N2 cTo cFrom hTo0 hFrom0 =>
      ∃ (g₁ g₂ hN₁ hN₂ : MetricField) (ρ₁' ρ₂' : ℝ)
        (E₁ E₂ : Point → Matrix Index Index ℂ) (φ₁ ψ₁ φ₂ ψ₂ : Point → Point),
        IsCanonicalNormalChartOf Λ g₁ hN₁ ρ₁' E₁ φ₁ ψ₁ ∧
        IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂' E₂ φ₂ ψ₂ ∧
        IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ₂' E₂ φ₂ ψ₂ cTo N1 (hTo0.symm ▸ N2) ∧
        IsRootedOpPhysicalComparisonV1 O₂ O₁ ρ₁' E₁ φ₁ ψ₁ cFrom N2 (hFrom0.symm ▸ N1) ∧
        J6SimultaneousOutputDiagram Λ O₁ g₁ ∧ J6SimultaneousOutputDiagram Λ O₂ g₂ ∧
        J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ₂' E₂ φ₂ ψ₂ cTo ∧
        J6SimultaneousNaturality Λ O₂ O₁ g₂ g₁ ρ₁' E₁ φ₁ ψ₁ cFrom ∧
        UnpackedNatSquare2Iso Λ O₁ O₂ g₁ g₂ ρ₂' E₂ φ₂ ψ₂ cTo ∧
        UnpackedNatSquare2Iso Λ O₂ O₁ g₂ g₁ ρ₁' E₁ φ₁ ψ₁ cFrom ∧
        OffOriginMovingFlagPencilCov Λ g₁ g₂ E₂ φ₂ ψ₂ cTo ∧
        OffOriginMovingFlagPencilCov Λ g₂ g₁ E₁ φ₁ ψ₁ cFrom
  let UnpackedCounitNatLeg : ∀ {ι κ : Type}, ℂ → IndependentOperatorTuple ι →
      IndependentOperatorTuple κ → CalibratedAffineHom ι κ → CalibratedAffineHom κ ι → Prop :=
    fun {ι κ} Lam O1 O2 h g =>
      let C := opToCalibratedAffine O1
      let D := opToCalibratedAffine O2
      ∃ (m₀ n₀ : ℕ) (ref₁ : Fin m₀ → ι) (ref₂ : Fin n₀ → κ)
        (U₁ : Fin m₀ → Set P9Pt) (U₂ : Fin n₀ → Set P9Pt)
        (R₁ : H4C2cChosenRefinement Lam O1 ref₁ U₁) (R₂ : H4C2cChosenRefinement Lam O2 ref₂ U₂),
        let CO₁ := opToCalibratedAffine R₁.object
        let CO₂ := opToCalibratedAffine R₂.object
        let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
        let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
        IsCalibratedAffineComparison CO₁ CO₂ h₀ ∧ IsCalibratedAffineComparison CO₂ CO₁ g₀ ∧
        h₀.base = h.base ∧ g₀.base = g.base ∧
        ∃ (m n : ℕ) (ref1 : Fin m → Fin m₀) (ref2 : Fin n → Fin n₀)
          (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
          (R1 : H4C2cChosenRefinement Lam R₁.object ref1 U1)
          (R2 : H4C2cChosenRefinement Lam R₂.object ref2 U2)
          (γ' δ' : Type) (fγ' : Fintype γ') (fδ' : Fintype δ'),
          letI := fγ'
          letI := fδ'
          let retain1 : MPt → Fin m → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom 0 a
          let retain2 : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom 0 a
          ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
            (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
            (cTo : OpPhysicalComparison (Fin m) (Fin n))
            (cFrom : OpPhysicalComparison (Fin n) (Fin m))
            (hTo0 : cTo.affHom.base 0 = 0) (hFrom0 : cFrom.affHom.base 0 = 0),
            let CO₁' := opToCalibratedAffine R1.object
            let CO₂' := opToCalibratedAffine R2.object
            IsIndependentOperatorObjectV2 Lam R1.object ∧ IsIndependentOperatorObjectV2 Lam R2.object ∧
            IsOpFiniteRefinementV2 O1 R₁.object ref₁ ∧ IsOpFiniteRefinementV2 R₁.object R1.object ref1 ∧
            IsOpFiniteRefinementV2 O2 R₂.object ref₂ ∧ IsOpFiniteRefinementV2 R₂.object R2.object ref2 ∧
            h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
            cTo.spin = 1 ∧ cFrom.spin = 1 ∧
            cTo.affHom.base = h₀.base ∧ cFrom.affHom.base = g₀.base ∧
            IsCalibratedAffineComparison CO₁' CO₂' cTo.affHom ∧
            IsCalibratedAffineComparison CO₂' CO₁' cFrom.affHom ∧
            CalibratedAffinePhysicalArrowGermEq CO₁' CO₂'
              (cTo.affHom, 1) (h4CompAffHom CO₂ (h4CompAffHom CO₁ R1.fromHom h₀) R2.toHom, 1) ∧
            CalibratedAffinePhysicalArrowGermEq CO₂' CO₁'
              (cFrom.affHom, 1) (h4CompAffHom CO₁ (h4CompAffHom CO₂ R2.fromHom g₀) R1.toHom, 1) ∧
            CalibratedAffineComparisonGermEq CO₁' CO₁'
              (h4CompAffHom CO₂' cTo.affHom cFrom.affHom) (idCalibratedAffineHom CO₁') ∧
            CalibratedAffineComparisonGermEq CO₂' CO₂'
              (h4CompAffHom CO₁' cFrom.affHom cTo.affHom) (idCalibratedAffineHom CO₂') ∧
            IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id cTo N1 (hTo0.symm ▸ N2) ∧
            IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id cFrom N2 (hFrom0.symm ▸ N1) ∧
            UnpackedCounitRoundtrip Lam R1.object R2.object cTo cFrom ∧
            UnpackedCounitNatDiag Lam R1.object R2.object N1 N2 cTo cFrom hTo0 hFrom0
  let RealizesWithAlphaVia : ∀ (P : GenerationPresentation), SameRootedSourceSelection P → ℂ → MetricField → ℝ → ℝ → Prop :=
    fun P pick Λ h δ ρ_in =>
      ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
        let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
        let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
        ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 Λ out.tuple ∧
          J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
          ∃ g g_read : MetricField,
            CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧
            normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
            germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h ∧
            FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
            g =ᶠ[𝓝 (0 : Point)] g_read ∧
            J6SourceSideAlphaComparison Λ out.tuple (fun _ => (0 : MPt)) out.root g_read h ∧
            UnpackedAlpha2Iso Λ out.tuple g_read h
  show Prop from
    IsP59RepairPresentation P ∧
    -- =========================================================================
    -- ASSERTION (1): Original classes, nonlinear source operations, six scale
    -- normalizations, Theorem 6.3 representatives, & wired α_A = Can(η_A) ∘ β_{𝒮_op A}
    -- =========================================================================
    (-- (1a) Unrestricted original classes & nonlinear source operations in one F.1 skew order-1 model
     (((∀ (V : Set F1Coord) (F : F1Coord → ℂ), IsOpen V → AnalyticOnNhd ℂ F V →
          let U : Set F1PhasePt := {q ∈ f1ConicSector | q.1 ∈ V}
          f1IsHomog 1 U (f1PosSourceSym F) ∧ (∀ q ∈ U, f1PosSourceSym F q = f1HomLift (p9PosLift F) q) ∧
          f1DropIsAnalytic 1 U (f1SkewLift (f1PosSourceSym F)) ∧
          (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift (f1PosSourceSym F)) k q.1 q.2 = -f1SkewLift (f1PosSourceSym F) k q.1 q.2) ∧
          ∀ W : Set P9Pt, IsOpen W → MapsTo p9PosChart W V → IsP95PrProjectible W (p81ContactVector (p9PosLift F))) ∧
       (∀ (Uarr : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
          let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
          f1IsHomog 1 S (f1NegSourceMode Uarr r a j) ∧ ∀ q ∈ S, f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q) ∧
       (∀ (V : Set P9Pt) (h k : P9Pt → ℂ), IsOpen V → AnalyticOnNhd ℂ h V → AnalyticOnNhd ℂ k V →
          ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ V →
            f1Principal 1 (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h))) (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) q = f1HomLift (p9Bracket h k) q) ∧
       (CechNormalArray (-6) p95NegArray ∧ (∀ (w : CechFiber) (ζ : ℂ), ζ ≠ 0 → cechNormalSeries (-6) p95NegArray (w, ζ) = 24 / ζ) ∧
        (∀ y : P9Base, y 2 ≠ 0 → derivedDualClass p95NegArray (![y 0, y 1], y 2) = p95NegWitness y) ∧
        (let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
         (∀ q ∈ S, f1NegSourcePartialSum p95NegArray 0 q = f1NegExampleSym q ∧ f1HomLift (p9NegLift p95NegWitness) q = f1NegExampleSym q) ∧
         f1DropIsAnalytic 1 S (f1SkewLift f1NegExampleSym) ∧ ∀ k, ∀ q ∈ S, f1DropAdjoint (f1SkewLift f1NegExampleSym) k q.1 q.2 = -f1SkewLift f1NegExampleSym k q.1 q.2) ∧
        ∀ U : Set P9Pt, IsOpen U → U.Nonempty → U ⊆ p9Overlap →
          let hPlus := p9PosLift p95NegWitness; let hMinus := p9NegLift p95NegWitness
          hPlus ∈ p9PosLiftSpace U ∧ hMinus ∈ p9NegLiftSpace U ∧ p9Bracket hPlus hMinus ∉ p9LiftSum U ∧
          (∃ x ∈ U, x 2 * x 4 * x 0 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3) ≠ 0) ∧
          IsP95PrProjectible U (p81ContactVector hPlus) ∧ ¬ IsP95PrProjectible U (p81ContactVector hMinus) ∧ ¬ IsP95PrProjectible U (fun x => -p81ContactVector hMinus x) ∧
          ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ U → f1HomLift hMinus q = f1NegExampleSym q ∧
            f1Principal 1 (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift hPlus))) (f1OfDrop 1 (f1SkewLift (f1HomLift hMinus)))) q = f1HomLift (p9Bracket hPlus hMinus) q)) ∧
      (((∀ (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ),
          let g := p92TwoWaveMetric R t s f q; let gInv := p92TwoWaveInv R t s f q
          g * gInv = 1 ∧ g.det = 1 ∧ p92Scalar g gInv = 0 ∧
          (∀ b c : Index, p92Ricci g gInv b c = if b = p92X ∧ c = p92X then p92Half R * MvPolynomial.C (t * s) * p92EvalCoord R p92X q * p92EvalCoord R p92U f.derivative.derivative else 0) ∧
          p92Ricci (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q) = 0 ∧ p92Ricci (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q) = 0 ∧
          (∀ a' b' c' d', p92ReadMinus (p92Curv (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q)) a' b' c' d' = 0) ∧
          (∀ a b c d, p92ReadPlus (p92Curv (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q)) a b c d = 0)) ∧
        (let gA := p92TwoWaveMetric P92DualRing p92T p92S p92F3 p92Q2; let gAInv := p92TwoWaveInv P92DualRing p92T p92S p92F3 p92Q2
         let Hts : P92Poly P92DualRing := MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing p92RepairH
         let gRep := p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts; let gRepInv := p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts
         p92T * p92S ≠ 0 ∧ p92SchoutenTF gA gAInv = (MvPolynomial.C (p92T * p92S) : P92Poly P92DualRing) • p92LiftTensor P92DualRing p92A5 ∧
         d5Div p92A5 = 0 ∧ (∀ phi : D5Poly, d5Hess0 phi ≠ p92A5) ∧
         (∃ hA5 : p92A5 ∈ d5SymTF (5 - 2), Submodule.Quotient.mk ⟨p92A5, hA5⟩ ≠ (0 : D5Q 5)) ∧
         d5Trace p92RepairTensor = 0 ∧ d5Div p92RepairTensor = 0 ∧ gRep * gRepInv = 1 ∧ gRep.det = 1 ∧ p92Ricci gRep gRepInv = 0 ∧ p92Scalar gRep gRepInv = 0)) ∧
       ((∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∃ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U ∧
           ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧ ∃ aN aS : CechPt → ℂ, DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧ DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
             ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => cechNormalTerm 2 (residuePlusArray U) n p) (F p - cechDiff 2 aN aS p)) ∧
        (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U →
           (∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderPlus U) ∧ ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n => cechNormalTerm 2 (residuePlusArray U) n p) (residueEncoderPlus U p)) ∧
           ∀ U' : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U' → ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, CechCohomologous 2 δ₁ ρ₁ (residueEncoderPlus U) δ₂ ρ₂ (residueEncoderPlus U') → U = U') ∧
        (∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∃ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U ∧
           ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧ ∃ aN aS : CechPt → ℂ, DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧ DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
             ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => cechNormalTerm (-6) (residueMinusArray U) n p) (F p - cechDiff (-6) aN aS p)) ∧
        (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U →
           (∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderMinus U) ∧ ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n => cechNormalTerm (-6) (residueMinusArray U) n p) (residueEncoderMinus U p)) ∧
           ∀ U' : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U' → ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, CechCohomologous (-6) δ₁ ρ₁ (residueEncoderMinus U) δ₂ ρ₂ (residueEncoderMinus U') → U = U'))) ∧
      ((∀ (ι : Type) (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt) (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
          (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Hlog : ι → ι → ℕ → F1PhasePt → ℂ),
          f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 → (∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k)) →
          (∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0) → (∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0) →
          (∀ (N : ℕ) (i j k : ι) (a : Fin 3), let H_N := fun u v q => ∑ r ∈ Finset.range (N + 1), (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
            let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • 1
            ∀ q ∈ O3 i j k, f1JetClassicalExp N (H_N i j) (f1JetClassicalExp N (f1JetExtendScalar N (E0 i j) (H_N j k)) (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) →
          ∀ N : ℕ, let H_N := fun u v q => ∑ r ∈ Finset.range (N + 1), (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
            let B_N := fun u v => f1JetOfCoeffs N fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
            let B_hi := fun u v => f1JetOfCoeffs (N + 1) fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
            f1IsFiniteCoherentDescent N U O O3 O4 (fun u v => f1FiniteOverlapMap N (φ0 u v) (B_N u v)) (fun u v w => f1FiniteTripleUnit N (φ0 u v) (B_N u v) (B_N v w) (B_N u w)) (fun u v => f1FiniteClassicalAction N (E0 u v) (H_N u v)) ∧
            (∀ i j, f1JetIsUnitary N N (O i j) (f1JetExp N (B_N i j))) ∧
            ∀ i j k, f1JetEqOn N (O3 i j k) (f1JetTrunc N (f1FiniteTripleUnit (N + 1) (φ0 i j) (B_hi i j) (B_hi j k) (B_hi i k))) (f1FiniteTripleUnit N (φ0 i j) (B_N i j) (B_N j k) (B_N i k))) ∧
       (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool) (U : ι → Set F1PhasePt)
          (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt) (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
          (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt),
          f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ →
          let B_fwd := fun i j a μ => f1OfDrop 1 (f1SkewLift (H i j a μ))
          let φ := fun i j a μ => f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ) (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
          let B_act := fun i j a μ => f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ) (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
          let E_cl := fun i j a μ => f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
          let C := fun i j k a μ => f4NegUnitZ (fun τ => f4TripleGen (φ i j τ μ 1) (φ j k τ μ 1) (φ k i τ μ 1) (B_act i j τ μ) (B_act j k τ μ) (B_act i k τ μ)) a
          (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧ f4IsAnalyticRelativeDescent R_a Ω_μ U O_par O O3_par O3 O4 φ0 φ B_act C E_cl ∧
          ∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ G : F1ZSym, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
            f1FirstUnitClass (O i j) (φ i j a μ 0 G) ∧ ∀ q ∈ O i j, f1UnitLog (φ i j a μ 0 G) q = E_cl i j a μ (f1UnitLog G) q) ∧
       (∀ (N : ℕ) (R_a : ℝ) (U : Set F1PhasePt) (B : ℂ → F1ZSym), 0 < R_a → U ⊆ f1ConicSector → f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) U B →
          (∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn U (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a))) →
          let b := fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
          (∀ t : ℂ, f1JetIsUnitary N N U (f4FiniteFundUnitAt N b t)) ∧
          ∃ X_N : F1JetSym N, (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_N)) ∧ f1JetInIdeal N U X_N ∧ f1JetEqOn N U (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧ f1JetEqOn N U (f1JetExp N X_N) (f4FiniteFundUnit N b)) ∧
       (∃ (H_an : ℂ → F1PhasePt → ℂ) (H_old : ℕ → F1PhasePt → ℂ),
          AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => H_an x.1 x.2) (Metric.ball (0 : ℂ) 2 ×ˢ f1ConicSector) ∧
          (∀ a ∈ Metric.ball (0 : ℂ) 2, f1IsHomog 1 f1ConicSector (H_an a)) ∧ (∀ r, 1 ≤ r → r ≤ 3 → AnalyticOnNhd ℂ (H_old r) f1ConicSector ∧ f1IsHomog 1 f1ConicSector (H_old r)) ∧
          let B_an := fun a => f1OfDrop 1 (f1SkewLift (H_an a)); let B_old := f1JetOfCoeffs 3 fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (H_old r))
          let W := f4FiniteEquivUnit 3 (f4FiniteFundUnit 3 fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0) B_old
          f1JetIsNormalizedUnit 3 f1ConicSector W ∧ f1JetIsUnitary 3 0 f1ConicSector W ∧ ∃ q ∈ f1ConicSector, f1JetCoeff 3 3 W (-1) q.1 q.2 ≠ 0) ∧
       (∀ (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym), IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
          (∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V → f1IsStructuredLocalAuto V ψ) →
          ∃ P_u : F1ZSym, f1ZIsFormalAnalytic 0 U P_u ∧ f1FirstUnitClass U P_u ∧ f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P_u) P_u) f1ZOne ∧ f1ZEqOn U (f1ZProd 0 0 P_u (f1ZAdjoint 0 P_u)) f1ZOne ∧
            (∀ m A, f1ZIsFormalAnalytic m U A → f1ZEqOn U (ψ A) (f1ZProd m 0 (f1ZProd 0 m P_u A) (f1ZAdjoint 0 P_u))) ∧ (∀ G, f1ZIsFormalAnalytic 0 U G → f1FirstUnitClass U G → f1ModFNeg2 U (ψ G) G)))) ∧
     -- (1b) Six flat scale normalizations, order-(N+1) Λ-normalization, unconditional square-zero extension,
     --      certified §5 trial J.1/D.9/H.5 defect-correction coupling, Lemma I.1, & single-P filtration
     (((∀ (U : Set MPt) (f : MPt → ℂ), IsOpen U → IsConnected U → (0 : MPt) ∈ U → AnalyticOnNhd ℂ f U →
          ((∀ x ∈ U, ∀ a b : Index, j5FlatHess0 f x a b = 0) ↔ ∃ (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ), ∀ x ∈ U, f x = j5FlatScaleMode a b γ x)) ∧
       (∀ (U : Set MPt) (a₁ a₂ : ℂ) (b₁ b₂ : MPt →L[ℂ] ℂ) (γ₁ γ₂ : ℂ), IsOpen U → (0 : MPt) ∈ U →
          (∀ x ∈ U, j5FlatScaleMode a₁ b₁ γ₁ x = j5FlatScaleMode a₂ b₂ γ₂ x) → a₁ = a₂ ∧ b₁ = b₂ ∧ γ₁ = γ₂) ∧
       (∀ x : MPt, normalLaplacian (fun _ => FixedTangent.metric) j5FlatQuad x = 8) ∧
       (∀ (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt), normalLaplacian (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) x = 8 * γ ∧
          normalProlongationI (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) x = trVec (j5FlatScaleMode a b γ x) (j5FlatSharp b + (2 * γ) • x) (-2 * γ) ∧
          ∀ v : MPt, j1NormalTractorDefect (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) x v = 0) ∧
       (∀ (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ), normalProlongationI (fun _ => FixedTangent.metric) (j5FlatScaleMode a b γ) 0 = j5FlatTractorInit a b γ ∧
          (∀ t : ℂ, normalProlongationLambda (fun _ => FixedTangent.metric) (fun x => 1 + t * j5FlatScaleMode a b γ x) 0 =
            12 * γ * t + t ^ 2 * (12 * a * γ - 3 * metricPair FixedTangent.metric (j5FlatSharp b) (j5FlatSharp b))) ∧
          deriv (fun t : ℂ => normalProlongationLambda (fun _ => FixedTangent.metric) (fun x => 1 + t * j5FlatScaleMode a b γ x) 0) 0 = 12 * γ) ∧
       (∀ (a₀ : ℂ) (b₀ : MPt →L[ℂ] ℂ) (dLam : ℂ), ∃! p : ℂ × (MPt →L[ℂ] ℂ) × ℂ,
          j5FlatScaleMode p.1 p.2.1 p.2.2 0 = a₀ ∧ fderiv ℂ (j5FlatScaleMode p.1 p.2.1 p.2.2) 0 = b₀ ∧
          deriv (fun t : ℂ => normalProlongationLambda (fun _ => FixedTangent.metric) (fun x => 1 + t * j5FlatScaleMode p.1 p.2.1 p.2.2 x) 0) 0 = dLam)) ∧
      ((∀ {U : Set MPt}, IsOpen U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField} (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ),
          (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) → (∀ x ∈ U, ∀ i j : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 i j) (0, x)) →
          (∀ x ∈ U, d₁ 0 x = 1) → (∀ x ∈ U, A 0 x = FixedTangent.metric) →
          let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * j5FlatScaleMode a b γ x
          let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x; let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
          (∀ x ∈ U, ∀ i j : Index, jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x i j) = jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x i j)) ∧
          (∀ x ∈ U, jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) = jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
            ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) = 12 * γ)) ∧
       (∀ {U : Set MPt}, IsOpen U → (0 : MPt) ∈ U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField} (lamTarget : ℂ),
          (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) → (∀ x ∈ U, ∀ i j : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 i j) (0, x)) →
          (∀ x ∈ U, d₁ 0 x = 1) → (∀ x ∈ U, A 0 x = FixedTangent.metric) →
          let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x; let lamStar : ℂ := ampTaylorCoeff (fun ε => generationEinsteinTrace (g₁ ε) 0) (N + 1)
          let γ : ℂ := (lamTarget - lamStar) / 12; let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * (γ * j5FlatQuad x)
          let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
          (∀ x ∈ U, ∀ i j : Index, jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x i j) = jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x i j)) ∧
          ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) 0) (N + 1) = lamTarget)) ∧
      (∀ {k : ℕ} (P₀ : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
          HasNonCircularSec5TrialStageAt P₀ a E N p →
          let C := E.trial N p; let R := E.trialReadout N p; let R' := strictTrialRebundle C R; let L := R'.lift; let g_trial := R.lift.rawMetric
          (∃ r_pt : ℝ, 0 < r_pt ∧
            (∀ x ∈ Metric.ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a₁ b₁ : Index,
              j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1) 0 = 0 ∧
              j1LowerMu (g_trial ε x) (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) b₁ = generationTraceFreeSchouten (g_trial ε) x a₁ b₁ ∧
              j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1) 5 = -(1 / 4 : ℂ) * coordPartial a₁ (normalSchoutenTrace (g_trial ε)) x) ∧
            (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ m : Index,
              ampTaylorCoeff (fun ε => trMu (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) m) (N + 1) =
                ∑ b : Index, FixedTangent.metricInverse m b * ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b) (N + 1)) ∧
            (∀ n : ℕ, let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial (n + 2)
              ∀ a₁ b₁ : Index, ∀ v : MPt, MvPolynomial.eval v (A_m.1 a₁ b₁) =
                ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => j1LowerMu (g_trial ε (t • v)) (j1NormalTractorDefect (g_trial ε) (fun _ => 1) (t • v) (Pi.single a₁ 1)) b₁) n) (N + 1))) ∧
          (∀ i j : K5Chart, ∀ z ∈ C.overlap i j,
            (∀ᶠ ε in 𝓝 (0 : ℂ), let φ := h5TrialPointMap L ε i j; let si := h5TrialState L ε j; let sj := h5TrialState L ε i; let B := finiteSourceOpticalMatrix L ε i j; let T := p57Adapt φ si sj B z
              pI1TrialDefect φ si sj B z = finiteSourceOpticalDefect L ε i j z ∧ pI1AdaptedDefect φ si sj B z = ![1, 0] - T.mulVec ![1, 0] ∧ pI1AdaptedDefect φ si sj B z = ![1 - T 0 0, -T 1 0]) ∧
            ∀ b : Fin 2, jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧ (-1 / 2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N + 1) = trialActualDefectAtOrder N R' i j z b) ∧
          (∃ R_rad : ℝ, 1 < R_rad ∧
            (∀ m : ℕ, h5TrialClockCochain C R R_rad m = trialActualDefectCochain N R' m ∧ h5TrialClockCochain C R R_rad m = h5D9Cochain C R R_rad m) ∧
            (∀ n : ℕ, let m := n + 2; let r_m := h5D9Cochain C R R_rad m; let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
              ∃ (hr : WKernelZ1 R_rad m r_m) (E_iso : WWeightedH1 R_rad m ≃ₗ[ℂ] D5Q m),
                let cls : D5Q m := E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R_rad m))
                (∀ (r : wKernelCocycles R_rad m) (A : d5SymTF n) (u : WChart0), WConnects R_rad m r A.1 u → E_iso (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
                WConnects R_rad m (⟨r_m, hr⟩ : wKernelCocycles R_rad m) A_m.1 (wTrialPrimitive A_m.1) ∧
                cls = Submodule.Quotient.mk A_m ∧ cls = (E.stage (N + 1) p).opticalClass m ∧ d5SymbolD m cls = 0 ∧
                ∀ Z : D5W m, d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧ d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
                  ∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z → c = -d5L m cls + d5Iota m Z) ∧
            H5D9CorrectionAt P₀ a E N p R_rad (h5D9Cochain C R R_rad))) ∧
      (∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (a : V →ₗ[ℂ] D5Q (n + 2)) (Z : V →ₗ[ℂ] D5W (n + 2)),
          J6GeneralSquareZeroCorrection (n + 2) a Z) ∧
      ((∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (c : Zj → Rˣ) (z : Zj),
          (B z).det = (c z : R) → (pI1TrialDefect phi si sj B z = 0 ↔ IsPI1CalibratedAffineReduction phi si sj B c z)) ∧
       (∀ (R Zi Zj Zk : Type) [CommRing R] (phi : Zj → Zi) (psi : Zk → Zj) (si : Zi → P57State R) (sj : Zj → P57State R) (sk : Zk → P57State R)
          (Bij : Zj → P57Matrix R) (Bjk Bik : Zk → P57Matrix R) (cij : Zj → Rˣ) (cjk : Zk → Rˣ) (z : Zk),
          let w := psi z; let cik : Zk → Rˣ := fun u => cij (psi u) * cjk u
          Bik z = Bij w * Bjk z → pI1TrialDefect phi si sj Bij w = 0 → pI1TrialDefect psi sj sk Bjk z = 0 → (Bij w).det = (cij w : R) → (Bjk z).det = (cjk z : R) →
          pI1TrialDefect (phi ∘ psi) si sk Bik z = 0 ∧ (Bik z).det = (cik z : R) ∧ IsPI1CalibratedAffineReduction (phi ∘ psi) si sk Bik cik z ∧
          pI1AffineShift (phi ∘ psi) si sk Bik cik z = pI1AffineShift phi si sj Bij cij w + (↑(cij w)⁻¹ : R) * pI1AffineShift psi sj sk Bjk cjk z ∧
          ∀ tau : R, p57AffineMap phi cij (pI1AffineShift phi si sj Bij cij) (p57AffineMap psi cjk (pI1AffineShift psi sj sk Bjk cjk) (z, tau)) =
            p57AffineMap (phi ∘ psi) cik (pI1AffineShift (phi ∘ psi) si sk Bik cik) (z, tau)) ∧
       (∀ (R : Type) [CommRing R] (u0 : Rˣ) (n : R), IsNilpotent n → IsUnit ((u0 : R) + n)) ∧
       (∃ B : Unit → P57Matrix P92DualRing, let s0 : Unit → P57State P92DualRing := fun _ => (1, 0)
          (B ()).det = 1 ∧ B () = (1 : P57Matrix P92DualRing) + !![0, 0; p92T * p92S, 0] ∧ pI1AdaptedDefect id s0 s0 B () ≠ 0 ∧ ¬ IsPI1CalibratedAffineReduction id s0 s0 B (fun _ => 1) ())) ∧
      ((∀ (U : Set P9Pt), IsOpen U → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ f g : P9Pt → ℂ, f ∈ k5Ideal U a → g ∈ k5Ideal U b → p9Bracket f g ∈ k5Ideal U (a + b - 1)) ∧
       (∀ (m : ℕ), 2 ≤ m → ∀ (h : D5C m) (i j : K5Chart) (U : Set P9Pt), IsOpen U → AnalyticOnNhd ℂ (P.liftCorrection m h i j) U → P.liftCorrection m h i j ∈ k5Ideal U (m + 1)) ∧
       (∀ {r s R₀ δ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
          ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → ∀ (d : ℕ) (r₁ r₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
            (∀ i j k, DifferentiableOn ℂ (r₁ i j k) (ft13TripleTube δ R₀ i j k)) → (∀ i j k, DifferentiableOn ℂ (r₂ i j k) (ft13TripleTube δ R₀ i j k)) →
            (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₁ i j k w‖ ≤ M₁) → (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₂ i j k w‖ ≤ M₂) →
            ft13IsK5CocycleOn δ R₀ r₁ → ft13IsK5CocycleOn δ R₀ r₂ → (∀ i j k, (fun z => r₁ i j k z - r₂ i j k z) ∈ k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)) →
            ∀ i j, (fun z => P.repair r₁ i j z - P.repair r₂ i j z) ∈ k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)))) ∧
     -- (1c) Convergent prescribed representatives & radial spin-frame lift of Theorem 6.3 on P
     (HasSinglePRoundTrip P ∧
      ((∀ {k : ℕ} {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {F_norm : FiniteGenerationNormalization k}, IsFullFiniteSourceNormalizationV2 P a E F_norm →
          ∀ N p, p ∈ F_norm.nearby → ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow), IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F_norm.domain N p) L A (E.readout N p) →
            ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (rSpin : ℝ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix), 0 < rSpin ∧ rSpin ≤ A.chartRadius ∧ IsInitializedRadialSpinFrameOn (L.metric ε) rSpin (A.frame ε) Sp Sm ∧
              ∀ r : ℝ, 0 < r → r ≤ rSpin → RayTupleEqOnDomain r (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε) (spinInducedFrame (L.metric ε) Sp Sm) (A.geodesic ε) (A.parallelTractor ε) r A.timeRadius)
                (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε) (A.frame ε) (A.geodesic ε) (A.parallelTractor ε) r A.timeRadius)) ∧
       (∀ {k : ℕ} {a : GenerationInput k} {Tb Tin : ℝ} {W : CartanGenerationWitness k}, IsGenerationInput a → IsProp61AnalyticWitness P a Tb Tin W →
          ∀ K : Set (GenerationParam k), IsCompact K → K ⊆ a.base →
            ∃ (Ω : Set (GenerationParam k × ℂ)) (rSpin : ℝ) (Sp Sm : (GenerationParam k × ℂ) × Point → SpinConnectionAlgebra.SpinMatrix),
              IsOpen Ω ∧ K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧ Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧ 0 < rSpin ∧ rSpin ≤ W.chartRadius ∧
              (∀ i j, AnalyticOnNhd ℂ (fun v => Sp v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧ (∀ i j, AnalyticOnNhd ℂ (fun v => Sm v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
              ∀ p ε, (p, ε) ∈ Ω → IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε) (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) ∧
                ∀ r : ℝ, 0 < r → r ≤ rSpin → RayTupleEqOnDomain r (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) (spinInducedFrame (W.metric p ε) (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x))) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)
                  (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)) ∧
       (∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix) (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (rSpin r T : ℝ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart),
          IsInitializedRadialSpinFrameOn g rSpin F Sp Sm → 0 < r → r ≤ rSpin → let physSpin := generationRayTupleWithFrame P Λ g (spinInducedFrame g Sp Sm) γ A r T; let physF := generationRayTupleWithFrame P Λ g F γ A r T
          IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart) → (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, storedEval Y true x ∈ Metric.ball (0 : MPt) r) →
          (IsLaunchChartNormalization P D Y physSpin normalized ↔ IsLaunchChartNormalization P D Y physF normalized) ∧
          (IsPushedForwardSkies D Y physSpin normalized ↔ IsPushedForwardSkies D Y physF normalized) ∧
          (IsConjugateNormalizedOverlaps D Y physSpin normalized ↔ IsConjugateNormalizedOverlaps D Y physF normalized)))) ∧
     -- (1d) Directly wired source-side simultaneous comparison α_A = Can(η_A) ∘ β_{𝒮_op A} on O_A = pick.operator ...
     ((∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
          (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
          (p : GenerationParam k) (hp : p ∈ pick.domain a ha u v),
          let out := pick.operator a ha u v p hp
          IsIndependentOperatorObjectV2 (a.label p) out.tuple ∧
          J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
          (∃ g_beta : MetricField,
            J6SimultaneousOutputDiagram (a.label p) out.tuple g_beta ∧
            J6SimultaneousBetaComparison (a.label p) out.tuple (fun _ => (0 : MPt)) out.root g_beta ∧
            UnpackedBeta2Iso (a.label p) out.tuple g_beta) ∧
          ∀ g_A : MetricField,
            IsMarkedEinsteinGerm (a.label p) g_A →
            germPlusRecord (a.label p) g_A = generationPlus (a.input p) →
            germMinusRecord (a.label p) g_A = generationMinus (a.input p) →
            ∃ g_read : MetricField,
              J6SourceSideAlphaComparison (a.label p) out.tuple (fun _ => (0 : MPt)) out.root g_read g_A ∧
              UnpackedAlpha2Iso (a.label p) out.tuple g_read g_A) ∧
      (∀ (Λ : ℂ) (ι α : Type) [Fintype α] (O_A : IndependentOperatorTuple ι) (x_s : MPt → MPt)
          {rs : MPt → ι → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) x_s rs) (g_A : MetricField),
          IsIndependentOperatorObjectV2 Λ O_A → J6SkyCoveringRootAtlas O_A x_s Cs → IsMarkedEinsteinGerm Λ g_A →
          (∀ g_read : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O_A) g_read →
            germPlusRecord Λ g_read = germPlusRecord Λ g_A ∧ germMinusRecord Λ g_read = germMinusRecord Λ g_A) →
          ∃ g_read : MetricField, J6SourceSideAlphaComparison Λ O_A x_s Cs g_read g_A ∧ UnpackedAlpha2Iso Λ O_A g_read g_A))) ∧
    -- =========================================================================
    -- ASSERTION (2): Complete compact point-module family (H.3/D.1/G.4),
    -- rank-4 raywise local-twistor bundle 𝒯_{LT,ray} with volume & flag ℓ ⊂ h
    -- (incl. curved ODE cocycle & off-origin B i w covariance), and optical
    -- point planes K_{x,γ} = ker ℱ_spin(X(x))
    -- =========================================================================
    (-- (2a) Complete compact point-module family (H.3 / D.1 / G.4)
     (((∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Lam O →
          I2IsCompactPointObject O ∧
          (∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
            ∀ x ∈ W₀, ∀ (Rcal : H1GradedRootCalibrationV1 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι),
              x ∈ Rcal.base → (∀ a, AtlasInChart O.OY (O.Q x β.1 β.2 (u 0, u 1)) (I a)) →
              (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
              (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0, u 1), (1 : ℂ)) ∈ O.modDom x (I a)) → ∀ R : ℝ, 1 < R →
              ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)) (U X Parent : Fin 3 → Set F1PhasePt)
                (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
                (F FInv : Fin 3 → OpModSec → OpModSec) (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
                (frame : Fin 3 → MPt × H3ModQ → ℂ) (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
                (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q) (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
                (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ) (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q)
                (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
                let ψ := fun a b t μ => (Clock a).L t μ ∘ ((Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv) ∘ (Clock b).K t μ
                let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t, μ, q))
                let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
                let raw := fun a b t μ d f => g2TangentEvol (fun v => f1ZSub (B a v μ) (ψ a b v μ (B b v μ))) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) (opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))) t
                let oldAngle := fun a z v => p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
                let root := fun a b z q => let w := (G a).U (z, q); O.rootTrans (I a) (I b) z β.1 β.2 (w 0, w 1) * frame b (z, ((G b).point z w).2.1) / frame a (z, q)
                let τ := fun a b t μ d f => g1ModSmul (root a b (x + t • μ) (((G a).point (x + t • μ) u).2.1) / g3LeadingCoeff (raw a b t μ 0) (((G a).point (x + t • μ) u).2.1, 1)) (raw a b t μ d f)
                IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
                (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a) ∧ IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ h4ReferenceSkyPhaseV1 0 1 ∈ U a ∧
                  IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧ 0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ h4ReferenceSkyPhaseV1 0 1 ∈ Nphase a ∧
                  Nphase a ⊆ Parent a ∧ Nphase a ⊆ U a ∧ g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
                Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧ IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
                (∀ a, let χstd := fun q : H3ModQ => let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
                  let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
                  IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧ IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧ OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
                  h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧ h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
                  (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧ (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
                (∀ a b : Fin 3, a < b → IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
                  ∀ μ ∈ Ω, g2IsTangentConeFlow (Metric.ball (0 : ℂ) r) (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b) (fun v => f1ZSub (B a v μ) (ψ a b v μ (B b v μ))) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ)) ∧
                ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Ω, let z := x + t • μ
                  z ∈ Rcal.base ∧
                  (∀ a, ((G a).point z u).2.1 ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
                    ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧ frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) * (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
                  f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
                  (∀ m P_sym, f1ZIsAnalytic m (Nphase 2) P_sym → f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P_sym)) (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P_sym)) (f1ZAdjoint 0 (C t μ)))) ∧
                  (∀ a b : Fin 3, a < b → (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧ g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
                    (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter b)) f → g1ModIsAnalytic d (g1ConeDom (Vouter a)) (τ a b t μ d f)) ∧
                    ∀ m d P_sym f, f1ZIsAnalytic m (Nphase b) P_sym → g1ModIsAnalytic d (g1ConeDom (Vouter b)) f →
                      g1ModEqOn (g1ConeDom (Vouter a)) (τ a b t μ (m + d) (g1Act m P_sym f)) (g1Act m (ψ a b t μ P_sym) (τ a b t μ d f))) ∧
                  ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f → g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f)) (g3ActDeg0 (C t μ) (τ 0 2 t μ d f)))) ∧
       (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (D_t : Set ℂ) (K_param : Set E) (W_op : Set F1PhasePt) (W_mod : Set G1ModPt) (m : ℤ)
          (F_op G_op : ℂ × E → F1ZSym) (F_mod G_mod : ℂ × E → G1ModForm) (ι : Type) (Ω_chart : ι → Set E),
          IsOpen D_t → IsCompact K_param → IsOpen W_op → f1IsConic W_op → IsOpen W_mod → (∀ α : ι, IsOpen (Ω_chart α)) → K_param ⊆ ⋃ α : ι, Ω_chart α →
          (∀ α : ι, f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op F_op ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op G_op ∧ (∀ x ∈ D_t ×ˢ Ω_chart α, f1ZEqOn W_op (F_op x) (G_op x)) ∧
            (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
            (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
            (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
              (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW F_mod M A) ∧ (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW G_mod M A)) ∧
            (∀ x ∈ D_t ×ˢ Ω_chart α, g1ModEqOn W_mod (F_mod x) (G_mod x))) →
          ∃ s : Finset ι, let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
            IsOpen Ω_cov ∧ K_param ⊆ Ω_cov ∧
            f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op F_op ∧
            f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op G_op ∧
            (∀ x ∈ D_t ×ˢ Ω_cov, f1ZEqOn W_op (F_op x) (G_op x)) ∧
            (∀ (Kt : Set ℂ) (KW : Set F1PhasePt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_op →
              (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (F_op x)) M A) ∧
              (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (G_op x)) M A)) ∧
            (∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_op →
              let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => F_op z.1 d z.2.1 z.2.2
              let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => G_op z.1 d z.2.1 z.2.2
              h5JetEq N p fL fR ∧
              ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧ iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
            (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
            (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
            (∀ x ∈ D_t ×ˢ Ω_cov, g1ModEqOn W_mod (F_mod x) (G_mod x)) ∧
            (∀ (Kt : Set ℂ) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod →
              (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW F_mod M A) ∧
              (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW G_mod M A)) ∧
            (∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_mod →
              let fL : (ℂ × E) × G1ModPt → ℂ := fun z => F_mod z.1 r z.2.1 z.2.2
              let fR : (ℂ × E) × G1ModPt → ℂ := fun z => G_mod z.1 r z.2.1 z.2.2
              h5JetEq N p fL fR ∧
              ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧ iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p))) ∧
      ((∀ {ι : Type} (seed : RawCentralContactSeed ι) (pol : RawCentralPolarization seed),
          (∀ l : RawCentralContactValues ι, l ∈ pol.contactH0 ↔ seed.IsContactH0 l) ∧ (∃ eL : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0, ∀ v, (eL v).val = pol.contactValue v) ∧
          ∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
            let q := fun y => atlasCoord seed.phi (seed.sky a b y) A; let d := (fderiv ℂ q z).toLinearMap; let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
            Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
            (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
            (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ pol.contactValue v a b z A = 0 ∧ ∀ t : ℂ × ℂ, fderiv ℂ (fun y => pol.contactValue v a b y A) z t = 0) ∧
            ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧ (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
              ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ), ∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t, identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
       (∀ (d : ℕ) (R : ℝ) (S₀ : Set (Fin (4 + d) → ℂ)) (f : (Fin (4 + d) → ℂ) → P1P1Chart → ℂ × ℂ → (Fin d → ℂ)),
          1 < R → IsOpen S₀ → (∀ z ∈ S₀, ∀ k : Fin d, IsP1P1Cochain0 R (fun σ p => f z σ p k) ∧ IsP1P1Cocycle0 0 0 R (fun σ p => f z σ p k)) →
          let π := fun z => f z (false, false) (0, 0)
          (∀ z ∈ S₀, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f z σ p = π z) ∧ ∀ σ₀ : P1P1Chart, ∀ p₀ ∈ p1p1ChartDomain R, AnalyticOnNhd ℂ (fun z => f z σ₀ p₀) S₀ → AnalyticOnNhd ℂ π S₀) ∧
       (∀ {F Y_tot : Type} (d : ℕ) (S₀ : Set (Fin (4 + d) → ℂ)) (p : F → (Fin (4 + d) → ℂ)) (e : F → Y_tot) (b : Y_tot → (Fin d → ℂ)) (s : (Fin (4 + d) → ℂ) → F),
          IsOpen S₀ → (0 : Fin (4 + d) → ℂ) ∈ S₀ → (∀ z ∈ S₀, p (s z) = z) → (∀ w₁ w₂ : F, p w₁ ∈ S₀ → p w₁ = p w₂ → b (e w₁) = b (e w₂)) →
          b (e (s 0)) = 0 → AnalyticOnNhd ℂ (fun z => b (e (s z))) S₀ → Function.Surjective (fderiv ℂ (fun z => b (e (s z))) 0) →
          ∃ (π : (Fin (4 + d) → ℂ) → (Fin d → ℂ)) (U_S : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (U_tot : Set (Fin (4 + d) → ℂ))
            (Ψ : (Fin 4 → ℂ) × (Fin d → ℂ) → (Fin (4 + d) → ℂ)) (ΨInv : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
            AnalyticOnNhd ℂ π S₀ ∧ (∀ w : F, p w ∈ S₀ → b (e w) = π (p w)) ∧ IsOpen U_S ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S ∧
            IsOpen U_tot ∧ (0 : Fin (4 + d) → ℂ) ∈ U_tot ∧ U_tot ⊆ S₀ ∧ AnalyticOnNhd ℂ Ψ U_S ∧ AnalyticOnNhd ℂ ΨInv U_tot ∧
            (∀ xb ∈ U_S, Ψ xb ∈ U_tot ∧ ΨInv (Ψ xb) = xb ∧ π (Ψ xb) = xb.2) ∧ (∀ z ∈ U_tot, ΨInv z ∈ U_S ∧ Ψ (ΨInv z) = z)) ∧
       ((∀ (d : ℕ) (R R' : ℝ) (ET : H3TotalNormalExt d), 1 < R' → R' < R → IsH3TotalNormalExt d R ET →
           (∀ b : Fin d → ℂ, ∃ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 v3 (fun k _ _ => b k)) ∧
           (∀ (v1b v2b v3b : P1P1Chart → ℂ × ℂ → ℂ) (b : Fin d → ℂ), IsH3TotalNormalSection d R ET v1b v2b v3b (fun k _ _ => b k) →
             ∀ c : Fin 4 → ℂ, let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
               ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
           (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalSection d R ET v1 v2 v3 w → ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
           (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ) (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalSection d R ET v1 v2 v3 w → IsH3TotalNormalSection d R ET v1' v2' v3' w' →
             (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
             (∃! c : Fin 4 → ℂ, let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
               ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
             ((∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) → ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p)) ∧
           (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw → IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw)) ∧
        (∀ (d : ℕ) (rho zeta : ℂ), (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧ (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔ ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
           (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧ ∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔ ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0)))) ∧
       (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ) (G : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (ℂ × ℂ) → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
          rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det → let evalGrid := fun xb : (Fin 4 → ℂ) × (Fin d → ℂ) => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
          AnalyticAt ℂ evalGrid (0, 0) → HasFDerivAt (fun x : Fin 4 → ℂ => evalGrid (x, 0)) (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
          ∀ (k : ℕ) (c₁ c₂ : (Fin k → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)), c₁ 0 = (0, 0) → c₂ 0 = (0, 0) → ContinuousAt c₁ 0 → ContinuousAt c₂ 0 →
            (∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (c₁ t).2 = (c₂ t).2 ∧ evalGrid (c₁ t) = evalGrid (c₂ t)) → c₁ =ᶠ[𝓝 (0 : Fin k → ℂ)] c₂)) ∧
      (((∀ g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ, f1IsConeLocalSystem g → ∃ h, f1IsConeLocalSystemIso g f1TrivialConeLocalSystem h) ∧
        (∀ (I₀ : F1ConeCoverIdx) (q₀ : F1QuadricPt) (v₀ : ℂ) (h : F1ConeCoverIdx → F1QuadricPt → ℂ),
           q₀ ∈ f1SkyConeSlitDom I₀ → f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h → f1PreservesConeFrame I₀ q₀ v₀ h → ∀ I, ∀ x ∈ f1SkyConeSlitDom I, h I x = 1) ∧
        ¬ f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle (-1))) ∧
       ((∀ (V : Set G1Q) (rZ rTheta : ℝ) (T : G1ModForm → G1ModForm), IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
           g3Semi (g1Tube V rZ rTheta) (g1ConeDom V) (g1ConeDom V) id T → ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d (g1ConeDom V) f → g1ModEqOn (g1ConeDom V) (T f) (g1ModSmul c f)) ∧
        (∃ (C : F1ZSym) (φij φjk φik : F1ZSym → F1ZSym) (τij τjk τik : G1ModForm → G1ModForm), let U := g1Tube Set.univ 1 1; let W := g1ConeDom Set.univ
           f1ZIsAnalytic 0 U C ∧ f1FirstUnitClass U C ∧ f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
           (∀ m P_sym, f1ZIsAnalytic m U P_sym → f1ZEqOn U (φij (φjk P_sym)) (f1ZProd m 0 (f1ZProd 0 m C (φik P_sym)) (f1ZAdjoint 0 C))) ∧
           g3Semi U W W φij τij ∧ g3Semi U W W φjk τjk ∧ g3Semi U W W φik τik ∧ g3SatisfiesTripleEq W W C τij τjk τik ∧
           ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ ∧ (∀ f, g3InOrderZeroLattice W f → g3Gr0EqOn W (τij (τjk f)) (τik f)) ∧ τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1) ∧
        (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S), IsOpen S →
           (∀ g, g4IsRelConeLocalSystem S g → ∃ h, g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem h) ∧
           ∀ (g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v₁ v₂ : E_S → ℂ),
             g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ → g4IsWholeParamFrame S I_σ σ v₁ → g4IsWholeParamFrame S I_σ σ v₂ → (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, I_σ s' = I_σ s) →
             (∃ h, g4IsRelConeLocalSystemIso S g₁ g₂ h ∧ g4PreservesWholeFrame S I_σ σ v₁ v₂ h) ∧
             ∀ h₁ h₂, g4IsRelConeLocalSystemIso S g₁ g₂ h₁ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₁ → g4IsRelConeLocalSystemIso S g₁ g₂ h₂ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₂ →
               ∀ s ∈ S, ∀ I, ∀ x ∈ f1SkyConeSlitDom I, h₁ s I x = h₂ s I x) ∧
        (∃ h : ℂ → F1ConeCoverIdx → F1QuadricPt → ℂ, g4IsRelConeLocalSystemIso Set.univ g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem h ∧
           g4PreservesSinglePointFrame (0 : ℂ) ((false, false), false) f1CalibratedConePt 1 h ∧ h 1 ((false, false), false) f1CalibratedConePt ≠ 1))) ∧
       ((∀ {ι I X A : Type} [TopologicalSpace X]
            [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
            (seed : RawCentralContactSeed ι)
            (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
            (P : D1AdaptedGraphCharts H Q),
            D1RawSkyAdaptedComparison seed P →
            ∀ (residue : A →ₐ[ℂ] ℂ),
              IsNilpotent (RingHom.ker residue.toRingHom) →
              ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
                D1EmbeddedSkyArtinDeform H P residue J →
                ∃ e : A ≃+* H.ArtinQuotientSections A J isOpen_univ,
                  ∀ (a : A) (x : (Set.univ : Set X)),
                    (e a).val x = Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] (1 : H.Stalk x.1))) ∧
        -- (2) Unique functorial constant Artin passive vector for global holomorphic functions on `X`
        (∀ {ι I X : Type} [TopologicalSpace X]
            (seed : RawCentralContactSeed ι)
            (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
            (P : D1AdaptedGraphCharts H Q),
            D1RawSkyAdaptedComparison seed P →
            ∀ (d : ℕ) (b : Fin d → H.Representatives Set.univ),
              (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
                  (residue : A →ₐ[ℂ] ℂ),
                  IsNilpotent (RingHom.ker residue.toRingHom) →
                  ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
                    D1EmbeddedSkyArtinDeform H P residue J →
                    ∃! bA : Fin d → A,
                      ∀ (k : Fin d) (x : X),
                        Ideal.Quotient.mk (J x)
                            ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                          Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) ∧
              (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
                  (residue : A →ₐ[ℂ] ℂ),
                  IsNilpotent (RingHom.ker residue.toRingHom) →
                  ∀ (J : ∀ x : X, Ideal (H.ArtinStalk A x)) (bA : Fin d → A),
                    D1EmbeddedSkyArtinDeform H P residue J →
                    (∀ (k : Fin d) (x : X),
                      Ideal.Quotient.mk (J x)
                          ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                        Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
                    ∀ (k : Fin d) (x : X), x ∈ Q → residue (bA k) = (b k).val x) ∧
              (∀ (A A' : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
                  [CommRing A'] [Algebra ℂ A'] [Module.Finite ℂ A']
                  (residue : A →ₐ[ℂ] ℂ) (reduce : A' →ₐ[ℂ] A),
                  IsNilpotent (RingHom.ker residue.toRingHom) →
                  IsNilpotent (RingHom.ker (residue.comp reduce).toRingHom) →
                  ∀ (J₀ : ∀ x : X, Ideal (H.ArtinStalk A x))
                    (J₁ : ∀ x : X, Ideal (H.ArtinStalk A' x))
                    (bA : Fin d → A) (bA' : Fin d → A'),
                    D1EmbeddedSkyArtinDeform H P residue J₀ →
                    D1EmbeddedSkyArtinDeform H P (residue.comp reduce) J₁ →
                    D1ArtinDeformBaseChange H reduce J₁ = J₀ →
                    (∀ (k : Fin d) (x : X),
                      Ideal.Quotient.mk (J₀ x)
                          ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                        Ideal.Quotient.mk (J₀ x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
                    (∀ (k : Fin d) (x : X),
                      Ideal.Quotient.mk (J₁ x)
                          ((1 : A') ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                        Ideal.Quotient.mk (J₁ x) (bA' k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
                    ∀ k : Fin d, reduce (bA' k) = bA k)))) ∧
     -- (2b) Pre-admission normal spin transport (Prop J.1), raywise local-twistor bundle 𝒯_{LT,ray} with
     --      volume & flag ℓ ⊂ h (Thm J.2), simultaneous output diagram 𝒫(O), β_O = Q(θ_O) ∘ ρ_O, moving-frame
     --      gauge ODE, & off-origin B i w covariance (T_j_6d Part 3)
     ((((∀ (g : MetricField) (Ω : Point → ℂ) (x : Point) (s₁ s₂ : Fin 6 → ℂ), (∀ i j, g x i j = g x j i) → Ω x ≠ 0 →
           trFormAt (normalRescaledMetric g Ω x) (normalTractorScaleChange g Ω x s₁) (normalTractorScaleChange g Ω x s₂) = trFormAt (g x) s₁ s₂) ∧
        (∀ (g : MetricField) (ω : Point → ℂ) (x : Point) (s s₁ s₂ : Fin 6 → ℂ), (g x).det ≠ 0 → (∀ i j, g x i j = g x j i) → DifferentiableAt ℂ ω x →
           j1ConfSplitting g ω x s 0 = Complex.exp (ω x) * s 0 ∧
           (∀ b : Index, j1LowerMu (j1ConfMetric g ω x) (j1ConfSplitting g ω x s) b = Complex.exp (ω x) * (j1LowerMu (g x) s b + s 0 * coordPartial b ω x)) ∧
           j1ConfSplitting g ω x s 5 = (Complex.exp (ω x))⁻¹ * (s 5 - metricPair (g x) (j1ConfUpsilon g ω x) (trMu s) - (s 0 / 2) * metricPair (g x) (j1ConfUpsilon g ω x) (j1ConfUpsilon g ω x)) ∧
           trFormAt (j1ConfMetric g ω x) (j1ConfSplitting g ω x s₁) (j1ConfSplitting g ω x s₂) = trFormAt (g x) s₁ s₂) ∧
        (∀ (g : MetricField) (ω : Point → ℂ) (x : Point), (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ ω x →
           ∀ b c : Index, normalSchouten (j1ConfMetric g ω) x b c = normalSchouten g x b c - normalHessian g ω x b c + coordPartial b ω x * coordPartial c ω x - (1 / 2 : ℂ) * metricPair (g x) (j1ConfUpsilon g ω x) (j1ConfUpsilon g ω x) * g x b c) ∧
        (∀ (g : MetricField) (Ω : Point → ℂ) (s : Point → Fin 6 → ℂ) (x : Point), (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ Ω x → Ω x ≠ 0 → AnalyticAt ℂ s x →
           ∀ v : Point, normalTractorD (normalRescaledMetric g Ω) (fun y => normalTractorScaleChange g Ω y (s y)) x v = normalTractorScaleChange g Ω x (normalTractorD g s x v)) ∧
        (∀ (g : MetricField) (ω : Point → ℂ) (s : Point → Fin 6 → ℂ) (x : Point), (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ ω x → AnalyticAt ℂ s x →
           ∀ v : Point, normalTractorD (j1ConfMetric g ω) (fun y => j1ConfSplitting g ω y (s y)) x v = j1ConfSplitting g ω x (normalTractorD g s x v))) ∧
       ((∀ (c : ℂ) (θ_v : Matrix (Fin 2) (Fin 2) ℂ), j1SpinConnBlock (c • θ_v) θ_v = j1Block4 0 (Complex.I • θ_v) ((c * Complex.I) • j1Adj2 θ_v) 0) ∧
        (∀ (u v : Point), j1SpinMetricPair (j1PointToMat u) (j1PointToMat v) = metricPair FixedTangent.metric u v) ∧
        (∀ (P_m : Matrix Index Index ℂ) (v μ : Point), (∀ i j, P_m i j = P_m j i) → j1SpinMetricPair (j1PointToMat ((FixedTangent.metric⁻¹ * P_m).mulVec v)) (j1PointToMat μ) = metricPair P_m v μ) ∧
        (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ), (j1ExteriorSquareMap σ μ ρ).transpose = -j1ExteriorSquareMap σ μ ρ ∧
           2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) = 2 * σ * ρ + j1SpinMetricPair μ μ ∧
           2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) = trFormAt FixedTangent.metric (trVec σ (j1MatToPoint μ) ρ) (trVec σ (j1MatToPoint μ) ρ) ∧
           (j1ExteriorSquareMap σ μ ρ).det = (j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ)) ^ 2) ∧
        (∀ (σ₁ σ₂ ρ₁ ρ₂ : ℂ) (μ₁ μ₂ : Matrix (Fin 2) (Fin 2) ℂ), j1ExteriorSquareMap σ₁ μ₁ ρ₁ = j1ExteriorSquareMap σ₂ μ₂ ρ₂ ↔ σ₁ = σ₂ ∧ μ₁ = μ₂ ∧ ρ₁ = ρ₂) ∧
        (∀ (U V P_v_sharp θ_v μ dμ : Matrix (Fin 2) (Fin 2) ℂ) (σ ρ dσ dρ : ℂ), U.trace = 0 → V.trace = 0 →
           (j1FullSpinConn U V P_v_sharp θ_v).trace = 0 ∧
           j1ExteriorSquareMap dσ dμ dρ + j1ExteriorConnAction (j1FullSpinConn U V P_v_sharp θ_v) (j1ExteriorSquareMap σ μ ρ) =
             j1ExteriorSquareMap (dσ - j1SpinMetricPair θ_v μ) (dμ + U * μ + μ * V.transpose + σ • P_v_sharp + ρ • θ_v) (dρ - j1SpinMetricPair P_v_sharp μ))) ∧
       (∀ (g : MetricField) (σ : Point → ℂ) (x : Point), (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) → AnalyticAt ℂ σ x →
          (∀ v : Point, j1NormalTractorDefect g σ x v 0 = 0) ∧
          (∀ a m : Index, trMu (j1NormalTractorDefect g σ x (Pi.single a 1)) m = j1RaisedDefect g σ x a m) ∧
          (∀ (v : Point) (m : Index), trMu (j1NormalTractorDefect g σ x v) m = ∑ a : Index, v a * j1RaisedDefect g σ x a m) ∧
          (∀ a b : Index, j1LowerMu (g x) (j1NormalTractorDefect g σ x (Pi.single a 1)) b = j1TraceFreeHessSchouten g σ x a b ∧ j1TraceFreeHessSchouten g σ x a b = j1TraceFreeHessSchouten g σ x b a) ∧
          ((∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * j1TraceFreeHessSchouten g σ x a b) = 0) ∧
          (∀ a : Index, j1DefectCovDiv g σ x a = -3 * j1NormalTractorDefect g σ x (Pi.single a 1) 5 ∧ j1NormalTractorDefect g σ x (Pi.single a 1) 5 = -(1 / 3 : ℂ) * j1DefectCovDiv g σ x a) ∧
          (∀ v : Point, j1NormalTractorDefect g σ x v 5 = -(1 / 3 : ℂ) * ∑ a : Index, v a * j1DefectCovDiv g σ x a) ∧
          (∀ a b : Index, j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1) 0 = 0 ∧
            j1LowerMu (g x) (j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1)) b = generationTraceFreeSchouten g x a b ∧
            j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1) 5 = -(1 / 4 : ℂ) * coordPartial a (normalSchoutenTrace g) x) ∧
          ((∀ v : Point, j1NormalTractorDefect g σ x v = 0) → ∀ a b : Index, j1TraceFreeHessSchouten g σ x a b = 0) ∧
          ((∀ᶠ y in 𝓝 x, ∀ v : Point, j1NormalTractorDefect g σ y v = 0) ↔ (∀ᶠ y in 𝓝 x, ∀ a b : Index, j1TraceFreeHessSchouten g σ y a b = 0)) ∧
          trFormAt (g x) (normalProlongationI g σ x) (normalProlongationI g σ x) = -(normalProlongationLambda g σ x) / 3 ∧
          (σ x ≠ 0 → normalTractorScaleChange g (fun y => (σ y)⁻¹) x (normalProlongationI g σ x) = trI (normalProlongationLambda g σ x) ∧
            ∀ b c : Index, generationTraceFreeSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c = (σ x)⁻¹ * j1TraceFreeHessSchouten g σ x b c))) ∧
      (((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q0 : E) (Γ : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ),
           (∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ p i j) (q0, (0 : ℂ))) →
           ∃ (G : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r : ℝ), J2IsHolomorphicRayTransport q0 r Γ G ∧
             ((∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, (Γ p).trace = 0) → ∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, (G p).det = 1) ∧
             ∀ (G' : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r' : ℝ), J2IsHolomorphicRayTransport q0 r' Γ G' →
               (∀ p ∈ Metric.ball (q0, (0 : ℂ)) (min r r'), (Γ p).trace = 0) → ∀ p ∈ Metric.ball (q0, (0 : ℂ)) (min r r'), G' p = G p) ∧
        (∀ (D : Set ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ), IsOpen D → Convex ℝ D → J2IsRayMatrixODEOn D Γ G → (∀ t ∈ D, (Γ t).trace = 0) →
           let P_tr : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s t => G t * (G s)⁻¹
           (∀ t ∈ D, (G t).det = 1 ∧ G t * (G t)⁻¹ = 1 ∧ (G t)⁻¹ * G t = 1) ∧ (∀ s ∈ D, J2IsRayMatrixODEFrom D s Γ (fun t => P_tr s t)) ∧
           (∀ s ∈ D, ∀ t ∈ D, (P_tr s t).det = 1 ∧ P_tr t s * P_tr s t = 1) ∧ (∀ s₁ ∈ D, ∀ s₂ ∈ D, ∀ s₃ ∈ D, P_tr s₂ s₃ * P_tr s₁ s₂ = P_tr s₁ s₃) ∧
           (∀ s0 ∈ D, ∀ H : ℂ → Matrix (Fin 4) (Fin 4) ℂ, J2IsRayMatrixODEFrom D s0 Γ H → ∀ t ∈ D, H t = P_tr s0 t) ∧
           (∀ s : ℂ → Fin 4 → ℂ, J2IsRayParallelVec D Γ s ↔ ∀ t ∈ D, s t = (G t).mulVec (s 0)) ∧
           (∀ α : ℂ → Fin 4 → ℂ, J2IsRayParallelCovec D Γ α ↔ ∀ t ∈ D, α t = Matrix.vecMul (α 0) (G t)⁻¹) ∧
           (∀ K : ℂ → Matrix (Fin 4) (Fin 4) ℂ, J2IsRayParallelTwoForm D Γ K ↔ ∀ t ∈ D, K t = ((G t)⁻¹).transpose * K 0 * (G t)⁻¹) ∧
           (∀ (s α : ℂ → Fin 4 → ℂ), J2IsRayParallelVec D Γ s → J2IsRayParallelCovec D Γ α → ∀ t ∈ D, dotProduct (α t) (s t) = dotProduct (α 0) (s 0))) ∧
        (∀ (D₁ D₂ : Set ℂ) (Γ₁ Γ₂ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t0 a : ℂ), Convex ℝ D₁ → IsOpen D₂ → Convex ℝ D₂ → (0 : ℂ) ∈ D₂ → t0 ∈ D₁ →
           (∀ s ∈ D₂, t0 + a * s ∈ D₁) → J2IsRayMatrixODEOn D₁ Γ₁ G₁ → (∀ t ∈ D₁, (Γ₁ t).trace = 0) → (∀ s ∈ D₂, Γ₂ s = a • Γ₁ (t0 + a * s)) →
           let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s => G₁ (t0 + a * s) * (G₁ t0)⁻¹
           J2IsRayMatrixODEOn D₂ Γ₂ G₂ ∧ (∀ s ∈ D₂, (Γ₂ s).trace = 0 ∧ (G₂ s).det = 1) ∧
           ∀ H : ℂ → Matrix (Fin 4) (Fin 4) ℂ, J2IsRayMatrixODEOn D₂ Γ₂ H → ∀ s ∈ D₂, H s = G₂ s ∧ H s * G₁ t0 = G₁ (t0 + a * s)) ∧
        (∀ (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ), SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree V → (i3FullLTConn c U V θ).trace = 0) ∧
        (∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ₀ R K T r Tm : ℝ)
           (ι : Type) (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
           (A_LT : Point → Point → Matrix (Fin 4) (Fin 4) ℂ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (L_F : Point → Matrix (Fin 4) (Fin 4) ℂ),
           IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
           (∀ y : Point, ‖y‖ < ρ₀ → ∀ v : Point, (A_LT y v).trace = 0 ∧ ∀ a : ℂ, A_LT y (a • v) = a • A_LT y v) →
           (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b) (flowDom R K T)) →
           (∀ x k : Point, ‖x‖ < R → ‖k‖ < K → J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T) (fun t => A_LT (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t)) →
           (∀ a b : Fin 4, DifferentiableOn ℂ (fun y => L_F y a b) (Metric.ball (0 : Point) R)) → (∀ y : Point, ‖y‖ < R → (L_F y).det = 1) →
           let U : ι → Set (Fin 5 → ℂ) := fun i => canonChart r (e i); let O : ι → ι → Set (Fin 5 → ℂ) := fun i j => hitOverlap F γ Tm r (e i) (e j)
           let T_LT := j2RayLTTransition L_F F γ P_LT Tm e φ
           (∀ (x k : Point) (τ a : ℂ), ‖x‖ < R → ‖k‖ < K → ‖τ‖ < T → ‖γ x k τ‖ < R → ‖a • deriv (γ x k) τ‖ < K →
             (P_LT x k τ).det = 1 ∧ ∀ s : ℂ, ‖s‖ < T → ‖τ + a * s‖ < T → P_LT (γ x k τ) (a • deriv (γ x k) τ) s * P_LT x k τ = P_LT x k (τ + a * s)) ∧
           J2IsDescendedLTBundleCocycle U O φ T_LT ∧
           (∀ x : Point, ‖x‖ < r / 5 →
             let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z => let br := skyBranch F γ Tm r x (a, b) z; (L_F (hitBase (a, b) br.1))⁻¹ * P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2 * L_F x
             let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z => (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
             let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z => Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
             (∀ a b : Bool, (∀ p q : Fin 4, DifferentiableOn ℂ (fun z => Ex a b z p q) {z : ℂ × ℂ | ‖z.1‖ < 5 / 4 ∧ ‖z.2‖ < 5 / 4}) ∧
               ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → (Ex a b z).det = 1 ∧ LinearIndependent ℂ (fun m : Fin 4 => (Ex a b z).mulVec (j2SkyTrivialBasis m a b z)) ∧ ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0) ∧
             (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 → P1P1Same a b z a' b' z' →
               let i := e.symm (a, b); let j := e.symm (a', b'); let w := (skyBranch F γ Tm r x (a, b) z).1; let w' := (skyBranch F γ Tm r x (a', b') z').1
               w ∈ O i j ∧ φ i j w = w' ∧ T_LT i j w * Ex a b z = Ex a' b' z' ∧ ∀ Z : Fin 4 → ℂ, (T_LT i j w).mulVec ((Ex a b z).mulVec Z) = (Ex a' b' z').mulVec Z) ∧
             (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
               let i := e.symm (false, b); let j := e.symm (true, b); let w := (skyBranch F γ Tm r x (false, b) z).1
               (T_LT i j w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧ Matrix.vecMul (α_x false b z) (T_LT i j w)⁻¹ = z.1 • α_x true b (z.1⁻¹, z.2)) ∧
             (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
               let i := e.symm (a, false); let j := e.symm (a, true); let w := (skyBranch F γ Tm r x (a, false) z).1
               (T_LT i j w).mulVec (ℓ_x a false z) = z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧ Matrix.vecMul (α_x a false z) (T_LT i j w)⁻¹ = α_x a true (z.1, z.2⁻¹))) ∧
           (∀ (i j : ι) (w : Fin 5 → ℂ), w ∈ O i j →
             let y_i := hitBase (e i) w; let k_i := canonDir F (e i) w; let η := γ y_i k_i; let τ := hitTime F γ Tm e φ i j w; let s := hitSpeed F γ Tm e φ i j w
             let κ_i := p1Spinor (e i).1 (w 3); let π_i := p1Spinor (e i).2 (w 4); let κ_j := p1Spinor (e j).1 ((φ i j w) 3); let π_j := p1Spinor (e j).2 ((φ i j w) 4)
             ∀ (D : Set ℂ) (c : ℂ) (U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
               IsOpen D → Convex ℝ D → τ ∈ D → J2IsSpinorParallelOn D U_s V_s κ π → κ 0 = κ_i → π 0 = π_i →
               j2NullSolder (κ τ) (π τ) = s • j2NullSolder κ_j π_j →
               J2IsRayMatrixODEOn D (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t))) (fun t => (L_F (η t))⁻¹ * P_LT y_i k_i t * L_F y_i) →
               (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧ (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧ Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
               (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) = (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
               (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) = (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
               (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) = (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
               j3PullbackTwoForm (T_LT i j w) (i3InfinityCov c) = i3InfinityCov c ∧ j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra c) = i3InfinityContra c ∧
               ∀ v : MPt, j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i)) (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v = (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
           (∀ (x : Point) (a b : Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
             let br := skyBranch F γ Tm r x (a, b) z; let w := br.1; let s_x := br.2.1; let τ_x := br.2.2; let k_x := (F x).mulVec (nullDir (a, b) z); let η_x := γ x k_x
             let Ex_ab := (L_F (hitBase (a, b) w))⁻¹ * P_LT x k_x τ_x * L_F x; let κ_w := p1Spinor a (w 3); let π_w := p1Spinor b (w 4)
             ∀ (D : Set ℂ) (c : ℂ) (U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
               IsOpen D → Convex ℝ D → τ_x ∈ D → J2IsSpinorParallelOn D U_s V_s κ π → κ 0 = p1Spinor a z.1 → π 0 = p1Spinor b z.2 →
               j2NullSolder (κ τ_x) (π τ_x) = s_x • j2NullSolder κ_w π_w →
               J2IsRayMatrixODEOn D (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t))) (fun t => (L_F (η_x t))⁻¹ * P_LT x k_x t * L_F x) →
               (Matrix.toLin' Ex_ab '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) = (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
               (Matrix.toLin' Ex_ab '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) = (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
               (Matrix.toLin' (Ex_ab⁻¹).transpose '' (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) = (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
               Ex_ab.mulVec (j2SkyFlagLineSec a b z) ∈ j2FlagLine π_w ∧ Matrix.vecMul (j2SkyFlagAnnSec a b z) Ex_ab⁻¹ ∈ j2FlagAnnLine κ_w ∧
               j3PullbackTwoForm Ex_ab (i3InfinityCov c) = i3InfinityCov c ∧ j3PushforwardContraTwoForm Ex_ab (i3InfinityContra c) = i3InfinityContra c ∧
               ∀ v : MPt, j2FlagLinePairing (Ex_ab.mulVec (j2SkyFlagLineSec a b z)) (Matrix.vecMul (j2SkyFlagAnnSec a b z) Ex_ab⁻¹) v = s_x * rayKodModel κ_w π_w v))) ∧
       ((∀ (c : ℂ) (κ π : Fin 2 → ℂ), (i3SpinConnBlock c (j2NullSolder κ π)).mulVec (j2FlagVec π) = 0 ∧ Matrix.vecMul (j2FlagCovec κ) (i3SpinConnBlock c (j2NullSolder κ π)) = 0 ∧
           dotProduct (j2FlagCovec κ) (j2FlagVec π) = 0 ∧ j2FlagLine π ≤ j2FlagHyperplane κ ∧ ∀ v : MPt, j2FlagLinePairing (j2FlagVec π) (j2FlagCovec κ) v = rayKodModel κ π v) ∧
        (∀ (D : Set ℂ) (c : ℂ) (U V : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ), J2IsSpinorParallelOn D U V κ π →
           let Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullLTConn c (U t) (V t) (j2NullSolder (κ t) (π t))
           J2IsRayParallelVec D Γ (fun t => j2FlagVec (π t)) ∧ J2IsRayParallelCovec D Γ (fun t => j2FlagCovec (κ t)) ∧ ∀ t ∈ D, (Γ t).trace = 0 ∧ j2FlagLine (π t) ≤ j2FlagHyperplane (κ t)) ∧
        (∀ (κ π : Fin 2 → ℂ), κ ≠ 0 → π ≠ 0 → Module.finrank ℂ (j2FlagLine π) = 1 ∧ Module.finrank ℂ (j2FlagHyperplane κ) = 3 ∧ Module.finrank ℂ (j2FlagAnnLine κ) = 1 ∧
           j2FlagLine π ≤ j2FlagHyperplane κ ∧ ∀ (a : ℂ), a ≠ 0 → j2FlagLine (a • π) = j2FlagLine π ∧ j2FlagHyperplane (a • κ) = j2FlagHyperplane κ ∧ j2FlagAnnLine (a • κ) = j2FlagAnnLine κ) ∧
        ((∀ (a b : Bool) (z : ℂ × ℂ), LinearIndependent ℂ (fun m : Fin 4 => j2SkyTrivialBasis m a b z) ∧ j2SkyFlagLineSec a b z ≠ 0 ∧ j2SkyFlagAnnSec a b z ≠ 0 ∧
            j2SkyFlagLineSec a b z ∈ j2FlagHyperplane (p1Spinor a z.1) ∧ ∀ v : MPt, j2SkyNullCovecSec a b z v = rayKodModel (p1Spinor a z.1) (p1Spinor b z.2) v ∧ j2SkyNullCovecSec a b z v = metricPair FixedTangent.metric (nullDir (a, b) z) v) ∧
         (∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 → j2SkyFlagLineSec false b z = j2SkyFlagLineSec true b (z.1⁻¹, z.2) ∧ j2SkyFlagAnnSec false b z = z.1 • j2SkyFlagAnnSec true b (z.1⁻¹, z.2) ∧
            ∀ v : MPt, j2SkyNullCovecSec false b z v = z.1 * j2SkyNullCovecSec true b (z.1⁻¹, z.2) v) ∧
         (∀ (a : Bool) (z : ℂ × ℂ), z.2 ≠ 0 → j2SkyFlagLineSec a false z = z.2 • j2SkyFlagLineSec a true (z.1, z.2⁻¹) ∧ j2SkyFlagAnnSec a false z = j2SkyFlagAnnSec a true (z.1, z.2⁻¹) ∧
            ∀ v : MPt, j2SkyNullCovecSec a false z v = z.2 * j2SkyNullCovecSec a true (z.1, z.2⁻¹) v)))) ∧
      ((∀ (Λ₁ Λ₂ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Λ₁ O → IsIndependentOperatorObjectV2 Λ₂ O → Λ₁ = Λ₂) ∧
       (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Λ O → ∃ gE : MetricField, J6SimultaneousOutputDiagram Λ O gE) ∧
       (∀ (Λ : ℂ) (ι α : Type) [Fintype α] (O : IndependentOperatorTuple ι) (x_s : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs),
          IsIndependentOperatorObjectV2 Λ O → J6SkyCoveringRootAtlas O x_s Cs →
          ∃ gE : MetricField, J6SimultaneousBetaComparison Λ O x_s Cs gE ∧ UnpackedBeta2Iso Λ O gE) ∧
       ((∀ (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ), j1FullSpinConn U V (c • θ) θ = i3FullLTConn c U V θ) ∧
        (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ), j1ExteriorSquareMap σ μ ρ = i3ExteriorSquareMap σ μ ρ) ∧
        (∀ (g inverse : MetricField) (x : Point), x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) → (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
           ∀ (a : Index) (Λ : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ), let U := ActualSpinConnection.unprimed g inverse x a; let V := ActualSpinConnection.primed g inverse x a
           SpinConnectionAlgebra.TraceFree U ∧ SpinConnectionAlgebra.TraceFree V ∧ (j1FullSpinConn U V ((Λ / 6) • θ) θ).trace = 0 ∧ i3CovExtDeriv (i3FullLTConn (Λ / 6) U V θ) 0 (i3InfinityCov (Λ / 6)) = 0) ∧
        (∀ (T_LT Ex Ex' : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ), T_LT * Ex = Ex' → Submodule.map (Matrix.toLin' T_LT) (j6TransportedPencilPlane Ex μ a b) = j6TransportedPencilPlane Ex' μ a b) ∧
        (∀ (Ex : Matrix (Fin 4) (Fin 4) ℂ) (k : Point) (a b : ℂ), Ex.det = 1 → k ≠ 0 → metricPair FixedTangent.metric k k = 0 → (a ≠ 0 ∨ b ≠ 0) →
           Module.finrank ℂ (j6TransportedPencilPlane Ex (i3SolderMat k) a b) = 2 ∧
           (j6TransportedPencilPlane Ex (i3SolderMat k) a b : Set (Fin 4 → ℂ)) = (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex (j4PencilMat (i3SolderMat k) a b))) : Set (Fin 4 → ℂ)) ∧
           (j6TransportedPencilPlane Ex (i3SolderMat k) 1 0 : Set (Fin 4 → ℂ)) = (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex (i3ExteriorSquareOfTractor trX))) : Set (Fin 4 → ℂ)))) ∧
       ((∀ (D : Set ℂ) (L dL Γ₁ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ), J2IsRayMatrixODEOn D Γ₁ G₁ → (∀ t ∈ D, (L t).det = 1) →
           (∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun s => L s i j) (dL t i j) t) →
           let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => L t * G₁ t * (L 0)⁻¹
           J2IsRayMatrixODEOn D (j6MovingGaugeConn L dL Γ₁) G₂ ∧ ((∀ t ∈ D, (G₁ t).det = 1) → ∀ t ∈ D, (G₂ t).det = 1)) ∧
        (∀ {ι κ μ : Type} (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ)) (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
           (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ)) (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
           (T₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (T₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (T₃ : μ → μ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
           (idx₁ : ι → κ) (idx₂ : κ → μ) (f₁ : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (f₂ : κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
           (B₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (B₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
           (∀ i, DifferentiableOn ℂ (f₁ i) (U₁ i) ∧ Set.MapsTo (f₁ i) (U₁ i) (U₂ (idx₁ i))) →
           (∀ i j, ∀ w ∈ O₁ i j, f₁ i w ∈ O₂ (idx₁ i) (idx₁ j) ∧ f₁ j (φ₁ i j w) = φ₂ (idx₁ i) (idx₁ j) (f₁ i w)) →
           J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₂ idx₁ f₁ B₁ → J6MovingBundleComparison U₂ O₂ φ₂ T₂ T₃ idx₂ f₂ B₂ →
           J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₃ (idx₂ ∘ idx₁) (fun i w => f₂ (idx₁ i) (f₁ i w)) (j6CompBundleMap idx₁ f₁ B₁ B₂))) ∧
       (∀ (Λ : ℂ) {ι κ : Type} (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ) (g₁ g₂ : MetricField) (ρ' : ℝ)
          (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point) (comp : OpPhysicalComparison ι κ),
          J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp → OffOriginMovingFlagPencilCov Λ g₁ g₂ E₂ φ₂ ψ₂ comp))) ∧
     -- (2c) Optical two-plane V_γ, exterior-square matrices ℱ_spin(X) & ℱ_spin(D_k X), optical point planes
     --      K_{x,γ} = ker ℱ_spin(X(x)), and completed projective optical pencil over ANY local ℂ-algebra R & JetAlgebra M
     (((∀ (g : MetricField) (η : ℂ → Point) (D : Set ℂ), IsOpen D →
          (∀ t ∈ D, deriv η t ≠ 0 ∧ metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧ HasDerivAt (deriv η) (-christoffelAction g (η t) (deriv η t) (deriv η t)) t) →
          ∀ t ∈ D, let k := deriv η t; let κ := metricPair (normalSchouten g (η t)) k k
          j4CurveTractorD g η (fun _ => trX) t = trTheta k ∧ j4CurveTractorD g η (fun s => trTheta (deriv η s)) t = (-κ) • trX ∧
          κ = (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (η t))) k k ∧
          LinearIndependent ℂ (![trX, trTheta k] : Fin 2 → Fin 6 → ℂ) ∧ Module.finrank ℂ (j4OpticalPlane k) = 2 ∧
          (∀ u ∈ j4OpticalPlane k, ∀ v ∈ j4OpticalPlane k, trFormAt (g (η t)) u v = 0) ∧
          (∀ a b : ℂ → ℂ, DifferentiableAt ℂ a t → DifferentiableAt ℂ b t →
            j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t = (deriv a t - κ * b t) • trX + (deriv b t + a t) • trTheta k ∧
            j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t ∈ j4OpticalPlane k)) ∧
       (∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ), IsHitFlowData g F γ ρ R K T →
          ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c → let η := γ (hitBase c w) (canonDir F c w)
          ∃ (H : ℂ → Matrix Index Index ℂ) (Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ),
            let E : ℂ → Fin 2 → Point := fun t j => (H t).col (1, j); let Rκ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => opticalScreenCurvature g (η t) (deriv η t) (E t)
            let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => (Y t)⁻¹ * Z t
            0 < δ ∧ δ ≤ T ∧
            (∀ t : ℂ, ‖t‖ < T → (H t).col (0, 0) = deriv η t ∧ (H t).det ≠ 0 ∧ (H t).transpose * g (η t) * H t = Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
              (∀ a b : Fin 2, metricPair (g (η t)) (E t a) (E t b) = if a = b then 1 else 0) ∧ (∀ a : Fin 2, metricPair (g (η t)) (deriv η t) (E t a) = 0) ∧
              (∀ i : Index, HasDerivAt (fun s => (H s).col i) (-christoffelAction g (η t) (deriv η t) ((H t).col i)) t) ∧ (Rκ t).transpose = Rκ t) ∧
            IsNormalizedScreenJacobiPair T Rκ Y V Z W ∧ (∀ i j : Fin 2, DifferentiableOn ℂ (fun t => Rκ t i j) (Metric.ball (0 : ℂ) T)) ∧
            ∀ t : ℂ, ‖t‖ < δ → (Y t).det ≠ 0 ∧ (M t).transpose = M t ∧ AnalyticAt ℂ (fun s i j => M s i j) t ∧ (matDeriv 1 M t).det ≠ 0 ∧
              (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((M t).mulVec b)) ∧ matrixSchwarzian M t = ((Y t)⁻¹ * Rκ t * Y t).transpose ∧
              deriv η t ≠ 0 ∧ metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧ j4CurveTractorD g η (fun _ => trX) t = trTheta (deriv η t) ∧
              j4CurveTractorD g η (fun s => trTheta (deriv η s)) t = (-opticalPotential M t) • trX ∧ metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) = opticalPotential M t ∧
              opticalPotential M t = (1 / 2 : ℂ) * (Rκ t).trace ∧ Module.finrank ℂ (j4OpticalPlane (deriv η t)) = 2 ∧
              ∀ u ∈ j4OpticalPlane (deriv η t), ∀ v ∈ j4OpticalPlane (deriv η t), trFormAt (g (η t)) u v = 0)) ∧
      (i3ExteriorSquareOfTractor trX = i3Block4 i3SympJ 0 0 0 ∧
       (∀ k : Point, i3ExteriorSquareOfTractor (trTheta k) = i3Block4 0 ((-Complex.I) • (i3SympJ * i3SolderMat k)) ((-Complex.I) • ((i3SolderMat k).transpose * i3SympJ)) 0) ∧
       (∀ (a b : ℂ) (k : Point), a • i3ExteriorSquareOfTractor trX + b • i3ExteriorSquareOfTractor (trTheta k) = j4PencilMat (i3SolderMat k) a b) ∧
       LinearMap.ker (Matrix.toLin' (i3ExteriorSquareOfTractor trX)) = j4PointPlaneOver ℂ ∧
       (∀ k : Point, k ≠ 0 → metricPair FixedTangent.metric k k = 0 → j4IsNullWithUnit (i3SolderMat k) ∧
          ∀ z : ℂ, (j4PencilKer (i3SolderMat k) 1 z : Set (Fin 4 → ℂ)) = {Z | ∃ v : Fin 2 → ℂ, Z = i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v})) ∧
      ((∀ (R : Type) [CommRing R] (μ : Matrix (Fin 2) (Fin 2) R), j4IsNullWithUnit μ →
          ∃ (k α e w : Fin 2 → R), j4IsPrimitiveVec2 k ∧ j4IsPrimitiveVec2 α ∧ μ = j4Outer2 k α ∧ dotProduct α e = 0 ∧ dotProduct α w = 1 ∧
            (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 ∧ (∀ v : Fin 2 → R, ∃ c : R, v = (dotProduct α v) • w + c • e) ∧
            {v : Fin 2 → R | dotProduct α v = 0} = (Submodule.span R {e} : Set (Fin 2 → R))) ∧
       (∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R] (k α e w : Fin 2 → R),
          j4IsPrimitiveVec2 k → dotProduct α e = 0 → dotProduct α w = 1 → (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 →
          let μ := j4Outer2 k α
          (∀ (a b : R), j4IsPrimitivePair a b → j4PencilKer μ a b = Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a b} ∧
            LinearIndependent R (![j4PencilGen1 e, j4PencilGen2 k w a b] : Fin 2 → Fin 4 → R) ∧ (∃ Q : Submodule R (Fin 4 → R), IsCompl (j4PencilKer μ a b) Q) ∧
            i3Pfaffian4Over (j4PencilMat μ a b) = 0 ∧ (∃ r s : Fin 2 → Fin 4, IsUnit ((j4PencilMat μ a b).submatrix r s).det) ∧
            j4PencilLineOver e ≤ j4PencilKer μ a b ∧ j4PencilKer μ a b ≤ j4PencilHyperplaneOver k e w) ∧
          j4PencilKer μ 1 0 = j4PointPlaneOver R ∧ j4PencilKer μ 0 1 = Submodule.span R {j4PencilGen1 e, j2Vec4Over k 0} ∧
          j4PencilKer μ 1 0 ⊓ j4PencilKer μ 0 1 = j4PencilLineOver e ∧ j4PencilKer μ 1 0 ⊔ j4PencilKer μ 0 1 = j4PencilHyperplaneOver k e w ∧
          (∀ (a₁ b₁ a₂ b₂ : R), j4IsPrimitivePair a₁ b₁ → j4IsPrimitivePair a₂ b₂ → (j4PencilKer μ a₁ b₁ = j4PencilKer μ a₂ b₂ ↔ ∃ u : Rˣ, a₂ = (u : R) * a₁ ∧ b₂ = (u : R) * b₁)) ∧
          (∀ K : Submodule R (Fin 4 → R), j4IsIntermediatePencilPlane k e w K ↔ ∃ a b : R, j4IsPrimitivePair a b ∧ K = j4PencilKer μ a b)) ∧
       (∀ (R S : Type) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (μ : Matrix (Fin 2) (Fin 2) R) (k w e : Fin 2 → R) (a b : R),
          (j4PencilMat μ a b).map f = j4PencilMat (μ.map f) (f a) (f b) ∧ (fun i => f (j4PencilGen1 e i)) = j4PencilGen1 (fun j => f (e j)) ∧
          (fun i => f (j4PencilGen2 k w a b i)) = j4PencilGen2 (fun j => f (k j)) (fun j => f (w j)) (f a) (f b)) ∧
       (∀ (M : ℕ) (μ_fam : ℂ → Matrix (Fin 2) (Fin 2) ℂ), (∀ i j : Fin 2, AnalyticAt ℂ (fun ε => μ_fam ε i j) 0) →
          (∀ᶠ ε in 𝓝 (0 : ℂ), (μ_fam ε).det = 0) → μ_fam 0 ≠ 0 → j4IsNullWithUnit (j4JetMat M μ_fam) ∧
          (j4JetMat M μ_fam).map (Amplitude.residue M) = μ_fam 0 ∧
          ∀ a b : Amplitude.JetAlgebra M, (j4PencilMat (j4JetMat M μ_fam) a b).map (Amplitude.residue M) = j4PencilMat (μ_fam 0) (Amplitude.residue M a) (Amplitude.residue M b))))) ∧
    -- =========================================================================
    -- ASSERTION (3): Same torsor/root-selected infinity pair (incl. Λ = 0 & JetAlgebra M),
    -- optical evaluation & Wronskian (W = 1), affine slice H(I,v) = 1, compact evaluation
    -- X/σ ↔ ε/σ, and Einstein admission = holomorphic projective-extension predicate ⇔ descent of I
    -- =========================================================================
    (-- (3a) Genuine pre-admission raywise descent equivalence on J2IsRegularAffineDomain + Prop I.3 converse/round-trip/12C
     (((∀ M : Matrix Index Index ℂ, (∀ a b : Index, M a b = M b a) → M.det ≠ 0 → Submodule.span ℂ {v : Point | metricPair M v v = 0} = ⊤) ∧
       (∀ (c : ℂ) (U V : Index → Matrix (Fin 2) (Fin 2) ℂ) (σ ρ : ℂ) (dσ dρ : Index → ℂ) (μ : Point) (dμ : Index → Point),
          (∀ a : Index, SpinConnectionAlgebra.TraceFree (U a) ∧ SpinConnectionAlgebra.TraceFree (V a)) →
          (J2IsExtSquareNullParallelAt c U V σ ρ dσ dρ μ dμ ↔
            ∀ v : Point, i3CovExtDeriv (i3FullLTConn c (∑ a : Index, v a • U a) (∑ a : Index, v a • V a) (i3SolderMat v))
              (i3ExteriorSquareMap (∑ a : Index, v a * dσ a) (i3SolderMat (∑ a : Index, v a • dμ a)) (∑ a : Index, v a * dρ a)) (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) = 0)) ∧
       (∀ (ι : Type) (D : I2ProjectiveInfinityData ι), J2IsRegularAffineDomain D →
          let C := i2ToCalibratedAffine D
          ∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric ∧ (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
            ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
              let gAux := normalRescaledMetric g ω; let I := normalProlongationI gAux ω; let Λ := normalProlongationLambda gAux ω 0
              (∀ᶠ x in 𝓝 (0 : Point), ∀ s : Point → Fin 6 → ℂ, (J2IsSkyRayParallelAt C gAux s x ↔ J2IsNullRayParallelAt gAux s x) ∧
                (J2IsNullRayParallelAt gAux s x ↔ ∀ v : Point, normalTractorD gAux s x v = 0)) ∧
              (I2IsAdmittedProjectiveInfinity Λ D ↔ ∀ᶠ x in 𝓝 (0 : Point), J2IsSkyRayParallelAt C gAux I x) ∧
              (I2IsAdmittedProjectiveInfinity Λ D ↔ ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0) ∧
              (I2IsAdmittedProjectiveInfinity Λ D ↔ I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0)) ∧
       (∀ C : ℂ, C ≠ 0 → let Iconst : Point → Fin 6 → ℂ := fun _ => trVec 1 0 (-C); let Ipar : Point → Fin 6 → ℂ := normalProlongationI i3FlatMetric (i3FlatTestDensity (C / 2))
          Iconst 0 = Ipar 0 ∧ (∃ v : Point, normalTractorD i3FlatMetric Iconst 0 v ≠ 0) ∧ (∀ x v : Point, normalTractorD i3FlatMetric Ipar x v = 0) ∧ normalProlongationLambda i3FlatMetric (i3FlatTestDensity (C / 2)) 0 = 6 * C)) ∧
      ((∀ (Λ e0 beta0 : ℂ) (gAux : MetricField) (I : Point → Fin 6 → ℂ), I3IsCalibratedParallelNormalTractor Λ gAux I e0 beta0 →
          let σ := fun y => I y 0; let gE := normalRescaledMetric gAux (fun y => (σ y)⁻¹)
          (∀ᶠ x in 𝓝 (0 : Point), I x = normalProlongationI gAux σ x ∧ (∀ a b : Index, normalTraceFreeHessianSchouten gAux σ x a b = 0) ∧ normalProlongationLambda gAux σ x = Λ) ∧
          IsMarkedEinsteinGerm Λ gE ∧
          ∃ (ι : Type) (_ : Fintype ι) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C ∧ CalibratedAffineRecovers C gE ∧ C.e0 = e0 ∧ C.beta0 = beta0 ∧ IsCalibratedAffineProjectiveExt C) ∧
       (∀ (Λ : ℂ) (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ) (gE : MetricField),
          IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ → CalibratedAffineRecovers C₁ gE → CalibratedAffineRecovers C₂ gE →
          (∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C₁ C₂ h ∧ h.base =ᶠ[𝓝 0] id) ∧
          (∃ hInv : CalibratedAffineHom κ ι, IsCalibratedAffineComparison C₂ C₁ hInv ∧ hInv.base =ᶠ[𝓝 0] id) ∧
          (let u := C₂.e0 / C₁.e0; u ≠ 0 ∧ C₂.beta0 * u ^ 2 = C₁.beta0)) ∧
       ((∀ C : ℂ, i3FlatTestDensity C 0 = 1 ∧ (∀ v : Point, fderiv ℂ (i3FlatTestDensity C) 0 v = 0) ∧ (∀ x : Point, normalProlongationLambda i3FlatMetric (i3FlatTestDensity C) x = 12 * C) ∧
           I3IsCalibratedParallelNormalTractor (12 * C) i3FlatMetric (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) 1 1 ∧
           IsMarkedEinsteinGerm (12 * C) (normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity C y)⁻¹))) ∧
        (∀ C₁ C₂ : ℂ, C₁ ≠ C₂ → i3FlatTestDensity C₁ 0 = i3FlatTestDensity C₂ 0 ∧ fderiv ℂ (i3FlatTestDensity C₁) 0 = fderiv ℂ (i3FlatTestDensity C₂) 0 ∧
           normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₁) 0 ≠ normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₂) 0)))) ∧
     -- (3b) Same torsor/root-selected infinity pair (I_cov, I_contra) for all Λ (incl. Λ = 0 rank-2 & JetAlgebra M)
     (((∀ Λ : ℂ, let c := Λ / 6; let Icov := i3InfinityCov c; let Icontra := i3InfinityContra c
          i3ExteriorSquareOfTractor (trI Λ) = Icov ∧ Icov * Icontra = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ Icontra * Icov = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
          2 * i3Pfaffian4 Icov = -Λ / 3 ∧ i3VolumeDual4 Icov = Icontra ∧ i3VolumeDual4 Icontra = Icov ∧
          (Λ ≠ 0 → IsUnit Icov.det ∧ Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icov)) = 4 ∧ Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icontra)) = 4) ∧
          (Λ = 0 → Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icov)) = 2 ∧ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Icov)) = 2 ∧
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' Icontra)) = 2 ∧ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Icontra)) = 2 ∧
            IsCompl (LinearMap.ker (Matrix.toLin' Icov)) (LinearMap.range (Matrix.toLin' Icov))) ∧
          (∀ (U V θ : Matrix (Fin 2) (Fin 2) ℂ), SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree V →
            i3CovExtDeriv (i3FullLTConn c U V θ) 0 Icov = 0 ∧ i3FullLTConn c U V θ * Icontra + Icontra * (i3FullLTConn c U V θ).transpose = 0) ∧
          (∀ (Dom : Set ℂ) (U V θ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
            IsOpen Dom → Convex ℝ Dom → (∀ t ∈ Dom, SpinConnectionAlgebra.TraceFree (U t) ∧ SpinConnectionAlgebra.TraceFree (V t)) →
            let Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullLTConn c (U t) (V t) (θ t)
            J2IsRayMatrixODEOn Dom Γ G → J2IsRayParallelTwoForm Dom Γ (fun _ => Icov) ∧
            ∀ t ∈ Dom, ((G t)⁻¹).transpose * Icov * (G t)⁻¹ = Icov ∧ G t * Icontra * (G t).transpose = Icontra)) ∧
       (∀ (Λ : ℂ) (ι : Type) (D : I2ProjectiveInfinityData ι), I2IsAdmittedProjectiveInfinity Λ D →
          ∃ gE : MetricField, CalibratedAffineRecovers (i2ToCalibratedAffine D) gE ∧ IsMarkedEinsteinGerm Λ gE ∧
            ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
              let gAux := normalRescaledMetric gE ω; let I := normalProlongationI gAux ω
              I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0 ∧ normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
              ∀ᶠ x in 𝓝 (0 : Point), normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ ∧
                i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) = i3InfinityCov (Λ / 6) ∧
                ∀ (Dom : Set ℂ) (U V θ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
                  IsOpen Dom → Convex ℝ Dom → (∀ t ∈ Dom, SpinConnectionAlgebra.TraceFree (U t) ∧ SpinConnectionAlgebra.TraceFree (V t)) →
                  J2IsRayMatrixODEOn Dom (fun t => i3FullLTConn (Λ / 6) (U t) (V t) (θ t)) G →
                  ∀ t ∈ Dom, ((G t)⁻¹).transpose * i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) * (G t)⁻¹ =
                    i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x))) ∧
       (∀ (R : Type) [CommRing R] [Algebra ℂ R] (c : R), let K := i3InfinityCovOver R c; let K' := i3InfinityContraOver R c
          K * K' = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧ K' * K = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧ 2 * i3Pfaffian4Over K = -2 * c ∧ K.det = c ^ 2 ∧
          (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 ∧ (K.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)).det = -c ∧
          ∀ r s : Fin 3 → Fin 4, (K.submatrix r s).det ∈ Ideal.span ({c} : Set R)) ∧
       (∀ (M : ℕ) (Λ : ℂ), let c : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
          let K := i3InfinityCovOver (Amplitude.JetAlgebra M) c; let K' := i3InfinityContraOver (Amplitude.JetAlgebra M) c
          K * K' = c • (1 : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M)) ∧ 2 * i3Pfaffian4Over K = (-Λ / 3 : ℂ) • Amplitude.parameter M ∧
          (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 ∧ ∀ r s : Fin 3 → Fin 4, (K.submatrix r s).det ∈ Ideal.span ({c} : Set (Amplitude.JetAlgebra M)))) ∧
      (∀ (g inverse : MetricField) (x : Point), x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) → (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
         ∀ (a : Index) (Λ : ℂ) (v μ dμ : Point) (σ dσ ρ dρ : ℂ),
           let U := ActualSpinConnection.unprimed g inverse x a; let V := ActualSpinConnection.primed g inverse x a
           i3CovExtDeriv (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) (i3ExteriorSquareMap dσ (i3SolderMat dμ) dρ) (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) =
             i3ExteriorSquareMap (dσ - metricPair FixedTangent.metric v μ) (i3SolderMat (dμ + (MetricFrameConnection.frameConnection g inverse x a).mulVec μ + ((Λ / 6) * σ + ρ) • v)) (dρ - (Λ / 6) * metricPair FixedTangent.metric v μ) ∧
           i3CovExtDeriv (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) 0 (i3InfinityCov (Λ / 6)) = 0)) ∧
     -- (3c) Optical evaluation V_γ^* ≃ ℰ_{J,γ}, Wronskian (W = 1), affine slice H(I,v) = 1, compact evaluation X/σ ↔ ε/σ, & finite jets
     (((∀ (κ : ℂ → ℂ) (D : Set ℂ),
          (∀ lam : ℂ → Fin 2 → ℂ, J4IsParallelOpticalFunctional κ D lam → IsRayOpticalSolution κ D (fun t => lam t 0) ∧ ∀ t ∈ D, deriv (fun s => lam s 0) t = lam t 1 ∧ opticalCauchyJet (fun s => lam s 0) t = lam t) ∧
          (∀ y : ℂ → ℂ, IsRayOpticalSolution κ D y → J4IsParallelOpticalFunctional κ D (opticalCauchyJet y) ∧ ∀ t ∈ D, opticalCauchyJet y t 0 = y t)) ∧
       (∀ (κ : ℂ → ℂ) (t0 : ℂ), AnalyticAt ℂ κ t0 →
          ∃ (δ : ℝ) (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ), 0 < δ ∧ F t0 = 1 ∧ (∀ t ∈ Metric.ball t0 δ, (F t).det = 1) ∧
            ∀ y0 p0 : ℂ, let lam : ℂ → Fin 2 → ℂ := fun t => (F t).mulVec ![y0, p0]; let y : ℂ → ℂ := fun t => lam t 0
            J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam ∧ IsRayOpticalSolution κ (Metric.ball t0 δ) y ∧ y t0 = y0 ∧ deriv y t0 = p0 ∧
            (∀ lam' : ℂ → Fin 2 → ℂ, J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam' → lam' t0 = ![y0, p0] → ∀ t ∈ Metric.ball t0 δ, lam' t = lam t) ∧
            (∀ y' : ℂ → ℂ, IsRayOpticalSolution κ (Metric.ball t0 δ) y' → y' t0 = y0 → deriv y' t0 = p0 → ∀ t ∈ Metric.ball t0 δ, y' t = y t)) ∧
       (∀ (S : ℂ → Fin 2 → Fin 2 → ℂ) (f r y_t : ℂ → ℂ) (u : ℂ), AnalyticAt ℂ S (f u) → AnalyticAt ℂ f u → AnalyticAt ℂ r u → AnalyticAt ℂ y_t (f u) →
          deriv f u ≠ 0 → (matDeriv 1 S (f u)).det ≠ 0 → r u ≠ 0 → (∀ᶠ s in 𝓝 u, r s ^ 2 * deriv f s = 1) →
          let y_u : ℂ → ℂ := fun s => r s * y_t (f s)
          opticalPotential (S ∘ f) u = (deriv f u) ^ 2 * opticalPotential S (f u) + (1 / 2 : ℂ) * scalarSchwarzian f u ∧
          (j4ClockChangeMatrix r f u).det = 1 ∧ (∀ a b : Fin 2 → ℂ, opticalJetWedge ((j4ClockChangeMatrix r f u).mulVec a) ((j4ClockChangeMatrix r f u).mulVec b) = opticalJetWedge a b) ∧
          opticalCauchyJet y_u u = (j4ClockChangeMatrix r f u).mulVec (opticalCauchyJet y_t (f u)) ∧
          iteratedDeriv 2 y_u u + opticalPotential (S ∘ f) u * y_u u = (r u * deriv f u ^ 2) * (iteratedDeriv 2 y_t (f u) + opticalPotential S (f u) * y_t (f u))) ∧
       (∀ (S M : ℂ → Fin 2 → Fin 2 → ℂ) (time density : ℂ → ℂ) (m u a b : ℂ), AnalyticAt ℂ M (time u) → (matDeriv 1 M (time u)).det ≠ 0 →
          opticalPotential M (time u) = 0 → (S =ᶠ[𝓝 u] M ∘ time) → AnalyticAt ℂ time u → AnalyticAt ℂ density u → density u ≠ 0 → m ≠ 0 →
          (∀ᶠ s in 𝓝 u, HasDerivAt time ((m * (density s) ^ 2)⁻¹) s) → let y := fun s => density s * (a + b * time s)
          HasDerivAt y (deriv y u) u ∧ HasDerivAt (deriv y) (-(opticalPotential S u * y u)) u)) ∧
      ((∀ (gAux : MetricField) (ω : Point → ℂ) (η : ℂ → Point) (D : Set ℂ), IsOpen D →
          (∀ t ∈ D, (∀ a b : Index, AnalyticAt ℂ (fun y => gAux y a b) (η t)) ∧ (∀ᶠ y in 𝓝 (η t), ∀ a b : Index, gAux y a b = gAux y b a) ∧
            (gAux (η t)).det ≠ 0 ∧ AnalyticAt ℂ ω (η t) ∧ ω (η t) ≠ 0 ∧ DifferentiableAt ℂ η t ∧ deriv η t ≠ 0 ∧
            metricPair (gAux (η t)) (deriv η t) (deriv η t) = 0 ∧ HasDerivAt (deriv η) (-christoffelAction gAux (η t) (deriv η t) (deriv η t)) t) →
          let I := normalProlongationI gAux ω; let σ : ℂ → ℂ := fun t => ω (η t)
          (∀ t ∈ D, trFormAt (gAux (η t)) (I (η t)) trX = σ t ∧ trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t)) = deriv σ t ∧ j4EvalSlicePt (σ t) ∈ j4AffineSlice (gAux (η t)) (I (η t)) (deriv η t)) ∧
          ((∀ t ∈ D, ∀ v : Point, normalTractorD gAux I (η t) v = 0) →
            J4IsParallelOpticalFunctional (fun t => metricPair (normalSchouten gAux (η t)) (deriv η t) (deriv η t)) D (fun t => ![trFormAt (gAux (η t)) (I (η t)) trX, trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t))]))) ∧
       (∀ (ν : ℂ) (s t_c : Fin 2 → ℂ), opticalJetWedge s t_c = 1 → j4WronskianTrans ν s s = 0 ∧ j4WronskianTrans ν s t_c = ν ∧
          ∀ a b : ℂ, ∀ v₁ v₂ : Fin 2 → ℂ, j4WronskianTrans ν s (a • v₁ + b • v₂) = a * j4WronskianTrans ν s v₁ + b * j4WronskianTrans ν s v₂) ∧
       (∀ (σ t_c : ℂ → ℂ) (u : ℂ), DifferentiableAt ℂ σ u → DifferentiableAt ℂ t_c u → σ u ≠ 0 → j4Wronskian σ t_c u = 1 →
          j4AffineEvalOnBasis σ t_c u 1 0 = 1 ∧ j4AffineEvalOnBasis σ t_c u 0 1 = t_c u / σ u ∧ HasDerivAt (fun s => t_c s / σ s) ((σ u)⁻¹ ^ 2) u) ∧
       (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C →
          (∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ, IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1 → IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2 →
            ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i) ∧
          (∃ W ∈ 𝓝 (0 : MPt), ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ) (e f : Fin 2 → (Fin 5 → ℂ)) (Dom : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
            IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f Dom Sgr → let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i; let kappa : ℂ → ℂ := opticalPotential Sgr
            ∀ u0 ∈ Dom, gamma u0 ∈ W → ∀ sigma0 : ℂ, sigma0 ≠ 0 → sigma0 ^ 2 * deriv tauRay u0 = 1 →
              ∃ (δ : ℝ) (sigma : ℂ → ℂ), 0 < δ ∧ Metric.ball u0 δ ⊆ Dom ∧ AnalyticAt ℂ sigma u0 ∧ sigma u0 = sigma0 ∧
                (∀ u ∈ Metric.ball u0 δ, sigma u ≠ 0 ∧ DifferentiableAt ℂ tauRay u ∧ DifferentiableAt ℂ sigma u ∧ deriv tauRay u = (sigma u)⁻¹ ^ 2 ∧
                  iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧ iteratedDeriv 2 (fun s => sigma s * tauRay s) u + kappa u * (sigma u * tauRay u) = 0 ∧
                  j4Wronskian sigma (fun s => sigma s * tauRay s) u = 1) ∧
                (∀ (j : ℂ → ℂ) (u1 : ℂ), u1 ∈ Metric.ball u0 δ → (∀ u ∈ Metric.ball u0 δ, HasDerivAt j ((sigma u)⁻¹ ^ 2) u) → j u1 = tauRay u1 →
                  ∀ u ∈ Metric.ball u0 δ, j u = tauRay u ∧ j u = (sigma u * tauRay u) / sigma u)) ∧
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
            let y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
            C.tau x ab1 ab2 z j = (C.c i j y)⁻¹ * C.tau x ab1 ab2 z i + C.a i j y ∧
            ∀ (r : ℂ) (σ_i t_i : ℂ → ℂ) (u : ℂ), r ≠ 0 → r ^ 2 = C.c i j y → DifferentiableAt ℂ σ_i u → DifferentiableAt ℂ t_i u → σ_i u ≠ 0 →
              let σ_j : ℂ → ℂ := fun s => r * σ_i s; let t_j : ℂ → ℂ := fun s => r⁻¹ * t_i s + (r * C.a i j y) * σ_i s
              j4Wronskian σ_j t_j u = j4Wronskian σ_i t_i u ∧ t_j u / σ_j u = (C.c i j y)⁻¹ * (t_i u / σ_i u) + C.a i j y) ∧
          (∀ (i j k : ι) (y : Fin 5 → ℂ), y ∈ C.O i j → C.phi i j y ∈ C.O j k → C.a i k y = C.a j k (C.phi i j y) + (C.c j k (C.phi i j y))⁻¹ * C.a i j y)) ∧
       (∀ (N : ℕ) (σ_i t_i c_ij a_ij : ℂ → ℂ), AnalyticAt ℂ σ_i 0 → AnalyticAt ℂ t_i 0 → AnalyticAt ℂ c_ij 0 → AnalyticAt ℂ a_ij 0 → σ_i 0 ≠ 0 → c_ij 0 ≠ 0 →
          IsUnit (jetTrunc N σ_i) ∧ IsUnit (jetTrunc N c_ij) ∧ jetTrunc N (fun ε => t_i ε / σ_i ε) * jetTrunc N σ_i = jetTrunc N t_i ∧
          ∀ (uσ uc : (Amplitude.JetAlgebra N)ˣ), (uσ : Amplitude.JetAlgebra N) = jetTrunc N σ_i → (uc : Amplitude.JetAlgebra N) = jetTrunc N c_ij →
            let τ_i : ℂ → ℂ := fun ε => t_i ε / σ_i ε; let τ_j : ℂ → ℂ := fun ε => (c_ij ε)⁻¹ * τ_i ε + a_ij ε
            jetTrunc N τ_i = jetTrunc N t_i * (↑uσ⁻¹ : Amplitude.JetAlgebra N) ∧ jetTrunc N τ_j = (↑uc⁻¹ : Amplitude.JetAlgebra N) * jetTrunc N τ_i + jetTrunc N a_ij)))) ∧
    -- =========================================================================
    -- ASSERTION (4): Both actual inverse comparisons 𝒟_op 𝒮_op = 1 & 𝒮_op 𝒟_op ≃ 1
    -- on the whole domains (directly feeding actual counit into T_j_6 Part III & T_j_6d Part 2/3!),
    -- associator-compatible module maps retaining C^s/C^t, & physical point/full-spin Hom classes
    -- =========================================================================
    (-- (4a) Full Theorem 2.4 single-P pillars + Theorem 9.10 two-sided inverses on ONE shared (P, pick)
     ((HasRayRecordClassification ∧ HasProp81ContactAffineComparisons ∧ HasProp73OrdinaryRegistration ∧
       HasThm74OrdinaryCounitsAndCrossInverses P ∧ HasThm83RayAffinePhysicalHom ∧
       HasThm83OrdinaryPhysicalArrowsAndCalibration P ∧ HasThm82ChiralLimitsCore ∧
       HasThm82CurvedChiralCotangentAtlas ∧ HasSinglePChiralAxisFamilyAlignment P ∧
       HasSinglePConditionedDiagramCommonDomain P ∧ HasSinglePLorentzRealFamilyCommonDomain P ∧
       HasProp84RealSpinArrows ∧ HasProp84RayAffineReality ∧ HasProp84OrdinaryCoupledReality P) ∧
      ((∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a), HasSameRootedOriginalUnit P pick a ha) ∧
       (∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a), HasSameRootedOriginalUnit P pick (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha)) ∧
       HasSameRootedIndependentCounit P pick ∧ HasSameRootedRetainedIndependentCounit P pick ∧
       (∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι} (G : H1FixedGeometricRootV1 Λ Q),
         ∃ (A : H1FixedAngularSymbolCalibrationV1 Λ Q) (anchor : ∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 → H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1, 1))
           (α : Type) (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt))),
           (∀ i q (h : (q, (1 : ℂ)) ∈ Q.modDom 0 i), A.read i q (G.basis i q h) = 1) ∧ (∀ i w, A.squareCoord i w = G.relativeSquare i w 1) ∧
           (∀ i, A.baseFrame i = Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ)) ∧
           (∀ i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 Q 0 i p), ∃ h : (p.1, (1 : ℂ)) ∈ v.W, anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
           R.flat 0 ((false, false), false) f1CalibratedConePt = Q.coneFrame 0 ∧
           (∀ c (s : MPt) (hs : s ∈ R.X c) p (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
             let read := h1GermAngularReadV1 (R.line c) s hs p hp v; let v₁ := anchor (R.index c) p hp.2 v
             read = A.read (R.index c) p.1 v₁ ∧ (R.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) * read ^ 2 = h1FixedSymbolRelativeSquareV1 A (R.index c) p.1 v₁ ∧ (R.line c).frame.baseFrame s = A.baseFrame (R.index c)) ∧
           (∀ c (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = Q.modPatch (R.index c) → z ∈ f1SkyConeSlitDom I → ∀ hs : (0 : MPt) ∈ R.X c,
             let p := h1RootOpMarkV1 I z; ∀ (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
               h1GermSlitReadV1 (R.line c) 0 hs (R.flat 0) I z hp v = A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v) * h1ProjectiveFlatReadV1 (R.flat 0) I z) ∧
           HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) R))) ∧
     -- (4b) DIRECTLY WIRED actual counit 𝒮_op 𝒟_op Q ≃ Q fed into T_j_6 Part III J6SimultaneousNaturality
     --      & T_j_6d Part 2d (explicit 2-isomorphisms) & Part 3 (off-origin curved B i w covariance) + universal Part III / 2a–2d
     ((∀ (Λ : ℂ) (ι α : Type) (Q : IndependentOperatorTuple ι) (x : MPt → MPt)
          (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x),
          IsIndependentOperatorObjectV2 Λ Q → x 0 = 0 →
          SameSourceOldStraightening R_old → SameSourceOldAngularCover R_old →
          R_old.flat 0 ((false, false), false) f1CalibratedConePt = Q.coneFrame 0 →
          ∃ (Froot : Finset α) (g : MetricField) (δ ρ : ℝ) (ha : IsOriginalInput (germInput Λ g δ ρ)),
            let a₀ := singleGenerationInput Λ (germInput Λ g δ ρ)
            let ha₀ := sameRootedSingleInput Λ (germInput Λ g δ ρ) ha
            let A_old := h1LocalSlitFiniteRestrictionV1 R_old Froot
            CalibratedAffineRecovers (opToCalibratedAffine Q) g ∧ IsMarkedEinsteinGerm Λ g ∧
            ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc)
              (hp : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 hp
              let O_new := out.tuple
              let A_new := out.root
              ∃ (h : CalibratedAffineHom (Fin out.n) ι) (hInv : CalibratedAffineHom ι (Fin out.n)) (g_read : MetricField),
                IsIndependentOperatorObjectV2 Λ O_new ∧
                J6SkyCoveringRootAtlas O_new (fun _ => (0 : MPt)) A_new ∧
                J6SourceSideAlphaComparison Λ O_new (fun _ => (0 : MPt)) A_new g_read g ∧
                h4FixedRootChartSelectedPhysicalCounitV1 Λ O_new Q 1 (fun _ => 1) id id h hInv (fun _ => (0 : MPt)) x A_new A_old ∧
                UnpackedCounitNatLeg Λ O_new Q h hInv) ∧
      (∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' → ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
          IsIndependentOperatorObjectV2 Λ O₂ → CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
          IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
          ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
            ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧ ∀ (ι α β : Type) [Fintype α] [Fintype β] (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
              IsIndependentOperatorObjectV2 Λ O₁ → CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' → ∀ (comp : OpPhysicalComparison ι κ)
                {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
                (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
                (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => comp.affHom.base 0) rt),
                IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                  J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp ∧
                  UnpackedNatSquare2Iso Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp ∧
                  OffOriginMovingFlagPencilCov Λ g₁ g₂ E₂ φ₂ ψ₂ comp) ∧
      (∀ (Lam : ℂ) {ι κ α β : Type} [Fintype α] [Fintype β] (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
          (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι) (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs) (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt),
          IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
          h4FixedRootChartSelectedPhysicalCounitV1 Lam O1 O2 1 (fun _ => 1) id id h g x_s x_t Cs Ct → UnpackedCounitLeg Lam O1 O2 h g) ∧
      (∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι) (x_s : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs) (gE : MetricField),
          J6SimultaneousBetaComparison Λ O x_s Cs gE → UnpackedBeta2Iso Λ O gE) ∧
      (∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O_A : IndependentOperatorTuple ι) (x_s : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) x_s rs) (g_read g_A : MetricField),
          J6SourceSideAlphaComparison Λ O_A x_s Cs g_read g_A → UnpackedAlpha2Iso Λ O_A g_read g_A) ∧
      (∀ (Λ : ℂ) {ι κ : Type} (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ) (g₁ g₂ : MetricField) (ρ' : ℝ)
          (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point) (comp : OpPhysicalComparison ι κ),
          IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
          J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp → UnpackedNatSquare2Iso Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp)) ∧
     -- (4c) Exact actual operator/module comparison equations retaining non-neutralized C^s/C^t,
     --      normalized 2-iso identity shadow, & sky-covering counit uniqueness
     (((∀ {ι₁ ι₂ ι₃ : Type} (O_s : IndependentOperatorTuple ι₁) (O_t : IndependentOperatorTuple ι₂) (O_u : IndependentOperatorTuple ι₃)
          (x_s x_t x_u : MPt) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) (l₁ l₂ : ι₃)
          (U_s1 U_s2 U_t1 U_t2 U_u1 U_u2 D_ov_s D_ov_t D_ov_u D3_s D3_t D3_u : Set F1PhasePt) (W_s1 W_s2 W_t1 W_t2 W_u1 : Set ((ℂ × ℂ) × ℂ))
          (Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_t_12 φ_u_12 : F1PhasePt → F1PhasePt) (k_i k_j l_i l_j φ_s φ_t φ_u : F1ZSym → F1ZSym)
          (U_ij U_jk U_ik V_ij V_jk V_ik C_s C_t C_u : F1ZSym) (F_i F_j G_i G_j : OpModSec → OpModSec),
          IsOpen U_s1 → f1IsConic U_s1 → IsOpen U_s2 → f1IsConic U_s2 → IsOpen U_t1 → f1IsConic U_t1 → IsOpen U_t2 → f1IsConic U_t2 → IsOpen U_u1 → f1IsConic U_u1 → IsOpen U_u2 → f1IsConic U_u2 →
          IsOpen D_ov_s → f1IsConic D_ov_s → D_ov_s ⊆ U_s1 → IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t1 → IsOpen D_ov_u → f1IsConic D_ov_u → D_ov_u ⊆ U_u1 →
          IsOpen D3_s → f1IsConic D3_s → D3_s ⊆ D_ov_s → IsOpen D3_t → f1IsConic D3_t → D3_t ⊆ D_ov_t → IsOpen D3_u → f1IsConic D3_u → D3_u ⊆ D_ov_u →
          Set.MapsTo Φ_a1 U_t1 U_s1 → Set.MapsTo Φ_a2 U_t2 U_s2 → Set.MapsTo Φ_b1 U_u1 U_t1 → Set.MapsTo Φ_b2 U_u2 U_t2 →
          Set.MapsTo φ_s_12 D_ov_s U_s2 → Set.MapsTo φ_t_12 D_ov_t U_t2 → Set.MapsTo φ_u_12 D_ov_u U_u2 →
          Set.MapsTo Φ_a1 D_ov_t D_ov_s → Set.MapsTo Φ_b1 D_ov_u D_ov_t → Set.MapsTo Φ_a1 D3_t D3_s → Set.MapsTo Φ_b1 D3_u D3_t →
          Set.MapsTo φ_u_12 D3_u U_u2 → Set.MapsTo (fun q => Φ_b2 (φ_u_12 q)) D3_u U_t2 → (∀ q ∈ D_ov_u, Φ_b2 (φ_u_12 q) = φ_t_12 (Φ_b1 q)) →
          ContinuousOn Φ_a1 U_t1 → (∀ q ∈ U_t1, ∀ c : ℂ, c ≠ 0 → Φ_a1 (q.1, c • q.2) = ((Φ_a1 q).1, c • (Φ_a1 q).2)) →
          ContinuousOn Φ_a2 U_t2 → (∀ q ∈ U_t2, ∀ c : ℂ, c ≠ 0 → Φ_a2 (q.1, c • q.2) = ((Φ_a2 q).1, c • (Φ_a2 q).2)) →
          ContinuousOn Φ_b2 U_u2 → (∀ q ∈ U_u2, ∀ c : ℂ, c ≠ 0 → Φ_b2 (q.1, c • q.2) = ((Φ_b2 q).1, c • (Φ_b2 q).2)) →
          ContinuousOn φ_t_12 D_ov_t → (∀ q ∈ D_ov_t, ∀ c : ℂ, c ≠ 0 → φ_t_12 (q.1, c • q.2) = ((φ_t_12 q).1, c • (φ_t_12 q).2)) →
          f1IsSheafLocalOpMap U_s1 U_t1 k_i Φ_a1 → f1IsSheafLocalOpMap U_s2 U_t2 k_j Φ_a2 → f1IsSheafLocalOpMap U_t1 U_u1 l_i Φ_b1 → f1IsSheafLocalOpMap U_t2 U_u2 l_j Φ_b2 →
          f1IsSheafLocalOpMap U_s2 D_ov_s φ_s φ_s_12 → f1IsSheafLocalOpMap U_t2 D_ov_t φ_t φ_t_12 → f1IsSheafLocalOpMap U_u2 D_ov_u φ_u φ_u_12 →
          g5IsNormalizedUnitary U_t2 U_jk → g5IsNormalizedUnitary D3_t U_ik → g5IsNormalizedUnitary U_u2 V_jk → g5IsNormalizedUnitary D3_u V_ik →
          f1ZIsAnalytic 0 D3_s C_s → f1ZIsAnalytic 0 D3_t C_t → f1ZIsAnalytic 0 D3_u C_u →
          (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 → IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t → Set.MapsTo (fun q => Φ_a2 (φ_t_12 q)) V_t V_s →
            ∀ m P_sym, f1ZIsAnalytic m V_s P_sym → f1ZEqOn V_t (k_i (φ_s P_sym)) (g5Ad U_ij m (φ_t (k_j P_sym)))) →
          (∀ V_t V_u, IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t2 → IsOpen V_u → f1IsConic V_u → V_u ⊆ D_ov_u → Set.MapsTo (fun q => Φ_b2 (φ_u_12 q)) V_u V_t →
            ∀ m P_sym, f1ZIsAnalytic m V_t P_sym → f1ZEqOn V_u (l_i (φ_t P_sym)) (g5Ad V_ij m (φ_u (l_j P_sym)))) →
          OpIsLocallyStandardModuleAtV2 O_t x_t → OpIsLocallyStandardModuleAtV2 O_u x_u → OpModDomLiftsInto O_t x_t j₁ D_ov_t W_t1 → OpModDomLiftsInto O_u x_u l₁ D_ov_u W_u1 →
          U_t1 = D_ov_t → U_u1 = D_ov_u →
          (∀ d v, opModIsAnalytic d W_s2 v → opModIsAnalytic d W_s1 (O_s.tauMod x_s i₁ i₂ v) ∧ opModIsAnalytic d W_t2 (F_j v) ∧ opModIsAnalytic d W_t1 (O_t.tauMod x_t j₁ j₂ (F_j v))) →
          (∀ d w, opModIsAnalytic d W_t2 w → opModIsAnalytic d W_u1 (O_u.tauMod x_u l₁ l₂ (G_j w))) →
          J6ActualOpModComparisonRep U_s1 U_s2 D_ov_t D3_t W_s1 W_s2 W_t1 k_i k_j φ_s φ_t U_ij U_jk U_ik C_s C_t (O_s.modAct x_s i₁) (O_t.modAct x_t j₁) (O_s.tauMod x_s i₁ i₂) (O_t.tauMod x_t j₁ j₂) F_i F_j →
          J6ActualOpModComparisonRep U_t1 U_t2 D_ov_u D3_u W_t1 W_t2 W_u1 l_i l_j φ_t φ_u V_ij V_jk V_ik C_t C_u (O_t.modAct x_t j₁) (O_u.modAct x_u l₁) (O_t.tauMod x_t j₁ j₂) (O_u.tauMod x_u l₁ l₂) G_i G_j →
          let W_ij := j6CompUnit l_i U_ij V_ij; let W_jk := j6CompUnit l_j U_jk V_jk; let W_ik := j6CompUnit l_i U_ik V_ik
          f1IsSheafLocalOpMap U_s1 U_u1 (l_i ∘ k_i) (Φ_a1 ∘ Φ_b1) ∧
          J6ActualOpModComparisonRep U_s1 U_s2 D_ov_u D3_u W_s1 W_s2 W_u1 (l_i ∘ k_i) (l_j ∘ k_j) φ_s φ_u W_ij W_jk W_ik C_s C_u (O_s.modAct x_s i₁) (O_u.modAct x_u l₁) (O_s.tauMod x_s i₁ i₂) (O_u.tauMod x_u l₁ l₂) (G_i ∘ F_i) (G_j ∘ F_j)) ∧
       (∀ (U_s U_t U_u U_t2 U_u2 D_ov_t D_ov_u : Set F1PhasePt) (Φ_a Φ_b Φ_b2 φ_t φ_u : F1PhasePt → F1PhasePt)
          (k_i k_i' l_i l_i' l_j φ_t_op φ_u_op : F1ZSym → F1ZSym) (U_ij U_ij' V_ij V_ij' P₁ P₂ Q₁ Q₂ : F1ZSym),
          IsOpen U_s → f1IsConic U_s → IsOpen U_t → f1IsConic U_t → IsOpen U_u → f1IsConic U_u → IsOpen U_t2 → f1IsConic U_t2 → IsOpen U_u2 → f1IsConic U_u2 →
          IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t → IsOpen D_ov_u → f1IsConic D_ov_u → D_ov_u ⊆ U_u →
          Set.MapsTo Φ_a U_t U_s → Set.MapsTo Φ_b U_u U_t → Set.MapsTo Φ_b2 U_u2 U_t2 → Set.MapsTo φ_t D_ov_t U_t2 → Set.MapsTo φ_u D_ov_u U_u2 → Set.MapsTo Φ_b D_ov_u D_ov_t →
          f1IsSheafLocalOpMap U_s U_t k_i Φ_a → f1IsSheafLocalOpMap U_s U_t k_i' Φ_a → f1IsSheafLocalOpMap U_t U_u l_i Φ_b → f1IsSheafLocalOpMap U_t U_u l_i' Φ_b →
          f1IsSheafLocalOpMap U_t2 U_u2 l_j Φ_b2 → f1IsSheafLocalOpMap U_t2 D_ov_t φ_t_op φ_t → f1IsSheafLocalOpMap U_u2 D_ov_u φ_u_op φ_u →
          g5IsNormalizedUnitary U_t P₁ → g5IsNormalizedUnitary U_t2 P₂ → g5IsNormalizedUnitary U_u Q₁ → g5IsNormalizedUnitary U_u2 Q₂ →
          g5IsNormalizedUnitary D_ov_t U_ij → g5IsNormalizedUnitary D_ov_t U_ij' → g5IsNormalizedUnitary D_ov_u V_ij → g5IsNormalizedUnitary D_ov_u V_ij' →
          (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s → IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t → Set.MapsTo Φ_a V_t V_s → ∀ m A, f1ZIsAnalytic m V_s A → f1ZEqOn V_t (k_i' A) (g5Ad P₁ m (k_i A))) →
          (∀ V_t V_u, IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t → IsOpen V_u → f1IsConic V_u → V_u ⊆ U_u → Set.MapsTo Φ_b V_u V_t → ∀ m B, f1ZIsAnalytic m V_t B → f1ZEqOn V_u (l_i' B) (g5Ad Q₁ m (l_i B))) →
          (∀ m B, f1ZIsAnalytic m U_t2 B → f1ZEqOn D_ov_u (l_i (φ_t_op B)) (g5Ad V_ij m (φ_u_op (l_j B)))) →
          f1ZEqOn D_ov_t (f1ZProd 0 0 U_ij' (φ_t_op P₂)) (f1ZProd 0 0 P₁ U_ij) → f1ZEqOn D_ov_u (f1ZProd 0 0 V_ij' (φ_u_op Q₂)) (f1ZProd 0 0 Q₁ V_ij) →
          let R₁ := j6CompEquivUnit l_i P₁ Q₁; let R₂ := j6CompEquivUnit l_j P₂ Q₂; let W_ij := j6CompUnit l_i U_ij V_ij; let W_ij' := j6CompUnit l_i' U_ij' V_ij'
          g5IsNormalizedUnitary U_u R₁ ∧ (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_u (l_i' (k_i' A)) (g5Ad R₁ m (l_i (k_i A)))) ∧ J6NormalizedRepComparison D_ov_u φ_u_op W_ij' W_ij R₁ R₂) ∧
       ((∀ (U_Wj U_Vj W_ij W_j : Set F1PhasePt) (k_i k_j l_i l_j k13_i k13_j φ_s φ_t φ_u : F1ZSym → F1ZSym) (El_i Eφ_u : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (U_ij V_ij T13_ij P_i P_j : F1ZSym),
           IsOpen W_ij → f1IsConic W_ij → W_ij ⊆ f1ConicSector → f1IsLocalOpMap U_Vj W_ij l_i El_i → f1IsLocalOpMap W_j W_ij φ_u Eφ_u →
           g5IsNormalizedUnitary U_Vj U_ij → g5IsNormalizedUnitary W_ij V_ij → g5IsNormalizedUnitary W_ij T13_ij → g5IsNormalizedUnitary W_ij P_i → g5IsNormalizedUnitary W_j P_j →
           (∀ m P_sym, f1ZIsAnalytic m U_Wj P_sym → f1ZEqOn U_Vj (k_i (φ_s P_sym)) (g5Ad U_ij m (φ_t (k_j P_sym))) ∧ f1ZIsAnalytic m U_Vj (k_i (φ_s P_sym)) ∧ f1ZIsAnalytic m U_Vj (φ_t (k_j P_sym))) →
           (∀ m P_sym, f1ZIsAnalytic m U_Wj P_sym → f1ZEqOn W_ij (l_i (φ_t (k_j P_sym))) (g5Ad V_ij m (φ_u (l_j (k_j P_sym)))) ∧ f1ZIsAnalytic m W_j (l_j (k_j P_sym))) →
           (∀ m P_sym, f1ZIsAnalytic m U_Wj P_sym → f1ZEqOn W_ij (k13_i (φ_s P_sym)) (g5Ad T13_ij m (φ_u (k13_j P_sym))) ∧ f1ZEqOn W_ij (k13_i (φ_s P_sym)) (g5Ad P_i m (l_i (k_i (φ_s P_sym)))) ∧ f1ZEqOn W_j (k13_j P_sym) (g5Ad P_j m (l_j (k_j P_sym)))) →
           (∀ a : Fin 3, ∃ P_a : F1ZSym, f1ZIsAnalytic 0 U_Wj P_a ∧ f1ZEqOn W_ij (φ_u (k13_j P_a)) (f1ZCoordY a)) →
           J6NormalizedRepComparison W_ij φ_u T13_ij (j6CompUnit l_i U_ij V_ij) P_i P_j) ∧
        (∀ (U_j W_ij W_ijk : Set F1PhasePt) (φ_ij : F1ZSym → F1ZSym) (E_ij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (C_ijk : F1ZSym),
           f1IsLocalOpMap U_j W_ij φ_ij E_ij → W_ijk ⊆ W_ij → g5IsNormalizedUnitary W_ijk C_ijk →
           g5SatisfiesOpPhysicalDescent U_j W_ij id id φ_ij φ_ij f1ZOne ∧ g5SatisfiesBothAssocDescent W_ijk id φ_ij f1ZOne f1ZOne f1ZOne C_ijk C_ijk) ∧
        (∀ (U_src W_tgt : Set F1PhasePt) (k₁ k₂ k₃ : F1ZSym → F1ZSym) (P₁₂ P₂₃ P₁₃ : F1ZSym),
           IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ f1ConicSector → g5IsNormalizedUnitary W_tgt P₁₂ → g5IsNormalizedUnitary W_tgt P₂₃ → g5IsNormalizedUnitary W_tgt P₁₃ →
           (∀ m P_sym, f1ZIsAnalytic m U_src P_sym → f1ZIsAnalytic m W_tgt (k₁ P_sym) ∧ f1ZEqOn W_tgt (k₂ P_sym) (g5Ad P₁₂ m (k₁ P_sym)) ∧ f1ZEqOn W_tgt (k₃ P_sym) (g5Ad P₂₃ m (k₂ P_sym)) ∧ f1ZEqOn W_tgt (k₃ P_sym) (g5Ad P₁₃ m (k₁ P_sym))) →
           (∀ a : Fin 3, ∃ P_a : F1ZSym, f1ZIsAnalytic 0 U_src P_a ∧ f1ZEqOn W_tgt (k₁ P_a) (f1ZCoordY a)) →
           f1ZEqOn W_tgt (f1ZProd 0 0 P₂₃ P₁₂) P₁₃ ∧ (∀ m P_sym, f1ZIsAnalytic m U_src P_sym → f1ZEqOn W_tgt (k₁ P_sym) (g5Ad (f1ZAdjoint 0 P₁₂) m (k₂ P_sym)))) ∧
        (∃ (k : Fin 3 → F1ZSym → F1ZSym) (φV φU : Fin 3 → Fin 3 → F1ZSym → F1ZSym) (T : Fin 3 → Fin 3 → F1ZSym) (C_U C_V : F1ZSym),
           (∀ i, f1IsLocalOpMap f1ConicSector f1ConicSector (k i) id) ∧
           (∀ i j, f1IsLocalOpMap f1ConicSector f1ConicSector (φV i j) id ∧ f1IsLocalOpMap f1ConicSector f1ConicSector (φU i j) id ∧
             g5IsNormalizedUnitary f1ConicSector (T i j) ∧ g5SatisfiesOpPhysicalDescent f1ConicSector f1ConicSector (k i) (k j) (φV i j) (φU i j) (T i j)) ∧
           g5IsNormalizedUnitary f1ConicSector C_U ∧ g5IsNormalizedUnitary f1ConicSector C_V ∧
           (∀ m P_sym, f1ZIsAnalytic m f1ConicSector P_sym → f1ZEqOn f1ConicSector (φU 0 1 (φU 1 2 P_sym)) (g5Ad C_U m (φU 0 2 P_sym)) ∧ f1ZEqOn f1ConicSector (φV 0 1 (φV 1 2 P_sym)) (g5Ad C_V m (φV 0 2 P_sym))) ∧
           g5SatisfiesBothAssocDescent f1ConicSector (k 0) (φU 0 1) (T 0 1) (T 1 2) (T 0 2) C_U C_V ∧
           ∃ q ∈ f1ConicSector, C_U (-1) q.1 q.2 ≠ 0 ∧ C_V (-1) q.1 q.2 ≠ 0 ∧ C_U (-1) q.1 q.2 ≠ C_V (-1) q.1 q.2 ∧ T 0 1 (-1) q.1 q.2 ≠ 0 ∧ T 1 2 (-1) q.1 q.2 ≠ 0 ∧ g5Ad (T 0 1) 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0))) ∧
      (∀ (ι κ : Type) (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ) (c₁ c₂ : OpPhysicalComparison ι κ) (P_u : ι → κ → F1ZSym),
          OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P_u →
            CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) c₁.affHom c₂.affHom ∧ c₁.spin = c₂.spin ∧ j3RelativeLTMatrix c₁ c₂ = 1 ∧
            (∀ (D : Set ℂ) (Γ G₁ G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ), IsOpen D → Convex ℝ D → (∀ t ∈ D, (Γ t).trace = 0) →
              J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix (j3InducedLTMatrix c₁) (Γ t)) G₁ →
              J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix (j3InducedLTMatrix c₂) (Γ t)) G₂ → ∀ t ∈ D, G₁ t = G₂ t))) ∧
     -- (4d) Physical point/full-spin Hom classes: rooted assembly, faithfulness, full H.4 Card 1D2b
     --      (finite-refinement restriction & cross-refinement descent, unconditional moving full-spin lift,
     --      explicit Equiv bijection QRootedOpRef ≃ QCalAff, central Spin (-1,-1) separation in both
     --      quotients, composition/associativity/unit laws, universal Q(C), universal fixed-mark counit,
     --      and constructive Φ_op : QRootedOpRefO ≃ QRootedOpRefQ), plus Lc = -1_4 central-spin algebra
     ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
         {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
         {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
         {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => 0) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt},
         IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
         h4c2cHasOperatorOverlapUnits O1 O2 h k TOp → h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
         (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ x in 𝓝 (0 : MPt), O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧ f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧ hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x)) →
         ∀ M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct, IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi ⟨h, A, k, TOp, Classical.choose (Classical.choose_spec M)⟩ Cs Ct) ∧
      ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
          {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ}
          {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
          (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
          IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
          h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
          (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin))) ∧
       (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
          {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ} {P_u P_u' : ι → κ → F1ZSym}
          {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt),
          IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
          OpNormalizedCompIsoV2 O1 O2 c1 c2 P_u → OpNormalizedCompIsoV2 O1 O2 c1 c2 P_u' →
          ∃ W_eq : ι → κ → Set F1PhasePt,
            (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧ W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧ f1ZEqOn (W_eq i j) (P_u' i j) (P_u i j)) ∧
            SkyCoversOp O1 O2 c1 c2 W_eq) ∧
       ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
           (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs) (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt),
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct → OpPhysicalHomEquivV2 O1 O2 c c) ∧
        (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
           (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
           (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt) (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
           OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
        (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 c3 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
           (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
           (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt) (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt) (Ct3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c3.affHom.base 0) rt),
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c3 Cs Ct3 →
           OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c3 → OpPhysicalHomEquivV2 O1 O2 c1 c3)) ∧
       (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
          {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt) (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
          IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
          (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
          (∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt → ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v)) →
          OpPhysicalHomEquivV2 O1 O2 c1 c2 → ∀ R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2, h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod)) ∧
      (
       -- (1) Common-refinement existence & restriction compatibility for `IsRootedOpPhysicalComparisonV1`.
       (-- (1a.1) Nested finite-refinement restriction preserves `IsRootedOpPhysicalComparisonV1`.
        (∀ {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
           [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
           {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
           {ref1 : α → ι} {ref2 : β → κ}
           {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
           {c : OpPhysicalComparison ι κ}
           {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
           (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
           (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
             (fun _ => c.affHom.base 0) rt),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           let x2 := c.affHom.base 0
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
           IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
           IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
           h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 x2 →
           h4HasLocalSkyModuleDataV1 O1' 0 → h4HasLocalSkyModuleDataV1 O2' x2 →
           h4IsOpRefinementNear O1 O1' ref1 0 → h4IsOpRefinementNear O2 O2' ref2 x2 →
           h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
           IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 →
           h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
           IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 →
           (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
             atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) →
           (∀ a, O1'.UY a ⊆ c.affHom.Vsrc (ref1 a)) →
           h4RootSliceStandardAtV1 Cs → h4RootSliceStandardAtV1 Ct →
           (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → rs 0 (ref1 a) q) →
           (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b → rt x2 (ref2 b) q) →
           Cs.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
           Ct.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
           IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
           ∃ (c' : OpPhysicalComparison α β) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
             letI := fγ
             letI := fδ
             ∃ (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
                 (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
               (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
                 (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b))
               (old1 : γ → α₁) (old2 : δ → β₁) (hc'0 : c'.affHom.base 0 = x2),
               c'.affHom.base = c.affHom.base ∧
               c'.spin = c.spin ∧
               (∀ a b, c'.kOp a b = c.kOp (ref1 a) (ref2 b)) ∧
               (∀ a1 a2 b1 b2, c'.TOp a1 a2 b1 b2 = c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)) ∧
               (∀ a b, c'.FMod a b = c.FMod (ref1 a) (ref2 b)) ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                 (c'.affHom, c'.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c.affHom) h_to2, c.spin) ∧
               h4SameOriginalRootSliceV1 Cs Cs' old1 ∧
               (∀ a, Cs.index (old1 a) = ref1 (Cs'.index a)) ∧
               (∀ s, Cs'.flat s = Cs.flat 0) ∧
               (∀ b, Ct.index (old2 b) = ref2 (Ct'.index b)) ∧
               (∀ b, x2 ∈ Ct.X (old2 b) ∧ Ct'.V b ⊆ Ct.V (old2 b)) ∧
               (∀ b s, Ct'.standard b s = Ct.standard (old2 b) x2) ∧
               (∀ s, Ct'.flat s = Ct.flat x2) ∧
               (∀ b s q, (Ct'.line b).frame.relativeSquare (s, q) =
                 (Ct.line (old2 b)).frame.relativeSquare (x2, q)) ∧
               (∀ b s, (Ct'.line b).frame.baseFrame s = (Ct.line (old2 b)).frame.baseFrame x2) ∧
               (∀ b s (hs : s ∈ Ct'.X b) p (hp : p ∈ h1SymbolCone (Ct'.V b)),
                 ∃ (hs₀ : x2 ∈ Ct.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (Ct.V (old2 b)))
                   (e : H1RootGermV1 O2' x2 (Ct'.index b) p ≃ H1RootGermV1 O2 x2 (Ct.index (old2 b)) p),
                   (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
                     h1GermAngularReadV1 (Ct.line (old2 b)) x2 hs₀ p hp₀ (e v)) ∧
                   (∀ v : H1RootGermRepV1 O2' x2 (Ct'.index b) p,
                     ∃ L : OpModDomLiftsInto O2 x2 (Ct.index (old2 b)) v.U v.W,
                       e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
                   ∀ v : H1RootGermRepV1 O2 x2 (Ct.index (old2 b)) p,
                     let U := v.U ∩ O2'.UOp (Ct'.index b)
                     let W := v.W ∩ O2'.modDom x2 (Ct'.index b)
                     ∃ (L : OpModDomLiftsInto O2' x2 (Ct'.index b) U W) (hW : p ∈ W)
                       (hv : opModIsAnalytic 0 W v.rep.val),
                       e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) ∧
               IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c' Cs' (hc'0.symm ▸ Ct')) ∧
        -- (1a.2) Nested finite-refinement restriction preserves `OpPhysicalHomEquivV2` bidirectionally.
        (∀ {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
           [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
           {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
           {ref1 : α → ι} {ref2 : β → κ}
           {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
           {c1 c2 : OpPhysicalComparison ι κ} {c1' c2' : OpPhysicalComparison α β}
           {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
           {rs' : MPt → α → H3ModQ → Prop} {rt' : MPt → β → H3ModQ → Prop}
           (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
           (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
             (fun _ => c1.affHom.base 0) rt)
           (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
             (fun _ => c2.affHom.base 0) rt)
           (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) rs')
           (Ct1' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2')
             (fun _ => c1'.affHom.base 0) rt')
           (Ct2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2')
             (fun _ => c2'.affHom.base 0) rt'),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
           IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
           IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
           h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
           h4HasLocalSkyModuleDataV1 O2' (c1'.affHom.base 0) →
           h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
           IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 →
           h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
           IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 →
           (∀ a b z j, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) a b z) j →
             atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) a b z) j ∈ h_to2.Vsrc j) →
           h4RootSliceStandardAtV1 Ct1 → h4RootSliceStandardAtV1 Ct1' →
           (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
           (∀ h0 : c1'.affHom.base 0 = c2'.affHom.base 0, h0 ▸ Ct1' = Ct2') →
           IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
           IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
           IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c1' Cs' Ct1' →
           IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c2' Cs' Ct2' →
           CalibratedAffinePhysicalArrowGermEq
             (opToCalibratedAffine O1') (opToCalibratedAffine O2')
             (c1'.affHom, c1'.spin)
             (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c1.affHom) h_to2, c1.spin) →
           CalibratedAffinePhysicalArrowGermEq
             (opToCalibratedAffine O1') (opToCalibratedAffine O2')
             (c2'.affHom, c2'.spin)
             (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c2.affHom) h_to2, c2.spin) →
           (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ OpPhysicalHomEquivV2 O1' O2' c1' c2')) ∧
        -- (1b.1) Cross-refinement common-refinement existence & `OpPhysicalHomEquivV2` descent (forward).
        (∀ {Lam : ℂ} {ι κ α β γ δ α₀ β₀ α₁ β₁ α₂ β₂ : Type}
           [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
           [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
           {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {O1_A : IndependentOperatorTuple α} {O2_A : IndependentOperatorTuple β}
           {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
           {r1A : α → ι} {r2A : β → κ} {r1B : γ → ι} {r2B : δ → κ}
           {h_from1A : CalibratedAffineHom α ι} {h_to2A : CalibratedAffineHom κ β}
           {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
           {h1_O h2_O : CalibratedAffineHom ι κ}
           {c1 : OpPhysicalComparison α β} {c2 : OpPhysicalComparison γ δ}
           (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
           (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h1_O.base 0))
           {asrc : MPt → α → H3ModQ → Prop} {atgt : MPt → β → H3ModQ → Prop}
           {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
           (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
             (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
           (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2)
             (fun _ => h1_O.base 0)
             (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (h1_O.base 0) j))
           (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
             (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
           (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δ × β₀) (fun _ => O2)
             (fun _ => h1_O.base 0)
             (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (h1_O.base 0) j))
           (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
           (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2_A)
             (fun _ => c1.affHom.base 0) atgt)
           (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
           (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B)
             (fun _ => c2.affHom.base 0) btgt)
           (oldAS : α₁ → α × α₀) (oldAT : β₁ → β × β₀) (oldBS : α₂ → γ × α₀) (oldBT : β₂ → δ × β₀),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           let x2 := h1_O.base 0
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
           IsIndependentOperatorObjectV2 Lam O1_A → IsIndependentOperatorObjectV2 Lam O2_A →
           IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
           h4HasLocalSkyModuleDataV1 O2 x2 →
           (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O2 x) →
           IsOpFiniteRefinementV2 O1 O1_A r1A → IsOpFiniteRefinementV2 O2 O2_A r2A →
           IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
           h4HasLocalSkyModuleDataV1 O2_A x2 →
           h4HasLocalSkyModuleDataV1 O2_B x2 →
           h4IsOpRefinementNear O2 O2_A r2A x2 →
           h4IsOpRefinementNear O2 O2_B r2B x2 →
           h_from1A.base = id → h_from1A.Vsrc = O1_A.UY → h_from1A.f = (fun p => (r1A p.1, p.2)) →
           IsCalibratedAffineComparison (opToCalibratedAffine O1_A) C1 h_from1A →
           h_to2A.base = id → h_to2A.Vtgt = O2_A.UY → h_to2A.fInv = (fun p => (r2A p.1, p.2)) →
           IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_A) h_to2A →
           (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
             atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2A.Vsrc j) →
           h_from1B.base = id → h_from1B.Vsrc = O1_B.UY → h_from1B.f = (fun p => (r1B p.1, p.2)) →
           IsCalibratedAffineComparison (opToCalibratedAffine O1_B) C1 h_from1B →
           h_to2B.base = id → h_to2B.Vtgt = O2_B.UY → h_to2B.fInv = (fun p => (r2B p.1, p.2)) →
           IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_B) h_to2B →
           (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
             atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2B.Vsrc j) →
           IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
           IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
           CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
             (c1.affHom, c1.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A, c1.spin) →
           CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
             (c2.affHom, c2.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B, c2.spin) →
           h4AnchoredEndpointRootV1 (C := oldS) r1A CsA →
           h4AnchoredEndpointRootV1 (C := oldT) r2A CtA →
           h4AnchoredEndpointRootV1 (C := oldS) r1B CsB →
           h4AnchoredEndpointRootV1 (C := oldT) r2B CtB →
           (∀ a, CsA.index (oldAS a) = r1A (A1.index a)) →
           (∀ a, CtA.index (oldAT a) = r2A (A2.index a)) →
           (∀ a, CsB.index (oldBS a) = r1B (B1.index a)) →
           (∀ a, CtB.index (oldBT a) = r2B (B2.index a)) →
           (∀ s, A1.flat s = CsA.flat 0) → (∀ s, A2.flat s = CtA.flat 0) →
           (∀ s, B1.flat s = CsB.flat 0) → (∀ s, B2.flat s = CtB.flat 0) →
           (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1_A.modDom 0 a → asrc 0 a q) →
           (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom (c1.affHom.base 0) b → atgt (c1.affHom.base 0) b q) →
           h4SameOriginalRootSliceV1 CsA A1 oldAS → h4SameOriginalRootSliceV1 CtA A2 oldAT →
           h4SameOriginalRootSliceV1 CsB B1 oldBS → h4SameOriginalRootSliceV1 CtB B2 oldBT →
           IsRootedOpPhysicalComparisonV1 O1_A O2_A rho E phi psi c1 A1 A2 →
           IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
           CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, c1.spin) (h2_O, c2.spin) →
           ∃ (m n : ℕ)
             (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
             (p1A : Fin m → α) (p2A : Fin n → β) (p1B : Fin m → γ) (p2B : Fin n → δ)
             (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
             (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n))
             (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
             letI := fγC
             letI := fδC
             let r1C : Fin m → ι := r1A ∘ p1A
             let r2C : Fin n → κ := r2A ∘ p2A
             let keep1C : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
               ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a
             let keep2C : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
               ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b
             ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt))
                 keep1C)
               (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                 keep2C)
               (old1C : γC → α₁) (old2C : δC → β₁)
               (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
               IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
               IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
               IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
               h4HasLocalSkyModuleDataV1 O1_C 0 ∧ h4HasLocalSkyModuleDataV1 O2_C x2 ∧
               h4IsOpRefinementNear O1 O1_C r1C 0 ∧ h4IsOpRefinementNear O2 O2_C r2C x2 ∧
               (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
                 Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a))) ∧
               (∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
                 Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) ∧
               h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
               h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
               IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
               h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
               h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
               IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
               (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                 atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
               h4SameOriginalRootSliceV1 A1 Cs_C old1C ∧ h4SameOriginalRootSliceV1 CtA Ct_C (oldAT ∘ old2C) ∧
               (∀ a, A1.index (old1C a) = p1A (Cs_C.index a)) ∧
               (∀ b, A2.index (old2C b) = p2A (Ct_C.index b)) ∧
               (∀ b, x2 ∈ A2.X (old2C b) ∧ Ct_C.V b ⊆ A2.V (old2C b)) ∧
               c1_C.spin = c1.spin ∧ c1_C.affHom.base = c1.affHom.base ∧
               (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
               (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
               (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
               CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                 (c1_C.affHom, c1_C.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin) ∧
               c2_C.spin = c2.spin ∧ c2_C.affHom.base = c2.affHom.base ∧
               (∀ a b, c2_C.kOp a b =
                 O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                   O1.phiOp (r1B (p1B a)) (r1C a)) ∧
               (∀ a1 a2 b1 b2,
                 let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                   (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
                 let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                   (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
                 c2_C.TOp a1 a2 b1 b2 =
                   f1ZProd 0 0
                     (O2.phiOp (r2C b1) (r2B (p2B b1))
                       (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                         (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                     dT) ∧
               (∀ a b, c2_C.FMod a b =
                 O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                   O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
               CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                 (c2_C.affHom, c2_C.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin) ∧
               IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
               IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
               OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C) ∧
        -- (1b.2) Cross-refinement converse: `OpPhysicalHomEquivV2` on common refinement implies original arrow germ equality.
        (∀ {Lam : ℂ} {ι κ : Type} {m n : ℕ}
           {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
           {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
           {r1C : Fin m → ι} {r2C : Fin n → κ}
           {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
           {h1_O h2_O : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
           {c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)},
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
           IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
           IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
           h_from1C.base = id → h_from1C.Vsrc = O1_C.UY →
           h_from1C.f = (fun p => (r1C p.1, p.2)) →
           IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C →
           h_to2C.base = id → h_to2C.Vtgt = O2_C.UY →
           h_to2C.fInv = (fun p => (r2C p.1, p.2)) →
           IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C →
           (∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
             atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2C.Vsrc j) →
           IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O s1 →
           IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O s2 →
           CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
             (c1_C.affHom, c1_C.spin)
             (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, s1) →
           CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
             (c2_C.affHom, c2_C.spin)
             (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, s2) →
           OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C →
           CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, s1) (h2_O, s2))) ∧
       -- (2) Unconditional existence lift (surjectivity) and explicit full-spin physical Hom bijection.
       (-- (2a) Unconditional moving full-spin existence lift to `IsRootedOpPhysicalComparisonV1`.
        (∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
           (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
           (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
           (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin)
           (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
           (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h.base 0)),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           let x2 := h.base 0
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
           IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A →
           h4HasLocalSkyModuleDataV1 O2 x2 →
           (∀ᶠ u in 𝓝 x2, h4MovingAffineClockAtV1 O2 u) →
           (∃ (W2 : Set MPt) (f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
             W2 ∈ 𝓝 x2 ∧ IsOpen W2 ∧
             (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
               f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
               O2.coneFrame x ≠ 0) ∧
             ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
           ∃ (m n : ℕ)
             (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
             (ref1 : Fin m → ι) (ref2 : Fin n → κ)
             (h_from1 : CalibratedAffineHom (Fin m) ι) (h_to2 : CalibratedAffineHom κ (Fin n))
             (comp : OpPhysicalComparison (Fin m) (Fin n))
             (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
             letI := fγ
             letI := fδ
             let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
               (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
             let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
               (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
             let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
               ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
             let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
               ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
             ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₀) (fun _ => O1)
                 (fun _ => (0 : MPt)) keepS)
               (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2)
                 (fun _ => x2) keepT)
               (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
                 keep1)
               (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
               (old1 : γ → Fin m × α₀) (old2 : δ → Fin n × β₀)
               (hc0 : comp.affHom.base 0 = x2),
               IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
               IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
               h4HasLocalSkyModuleDataV1 O2' x2 ∧
               h4IsOpRefinementNear O2 O2' ref2 x2 ∧
               h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
               h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
               IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
               h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
               h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
               IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
               (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                 atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
               comp.affHom.base = h.base ∧ comp.spin = A ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                 (comp.affHom, comp.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2, A) ∧
               h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
               h4AnchoredEndpointRootV1 (C := oldT) ref2 Ct ∧
               (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
               (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
               (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
               h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
               IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 (hc0.symm ▸ N2)) ∧
        -- (2b) Genuine common-refinement equivalence relation and explicit `Equiv` bijection
        --      `QRootedOpRef ≃ QCalAff` (retaining central Spin `(-1, -1)` distinction in both quotients).
        (∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
           (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
           (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
           (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
           (W2 : Set MPt)
           (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           IsIndependentOperatorObjectV2 Lam O1 →
           IsIndependentOperatorObjectV2 Lam O2 →
           IsOpen W2 →
           (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
           (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
             (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
               f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
               O2.coneFrame x ≠ 0) ∧
             ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
           (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
             IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A → h.base 0 ∈ W2) →
           let CalAff := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
             IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi q.1 q.2}
           let CalAffGermRel : CalAff → CalAff → Prop := fun q1 q2 =>
             CalibratedAffinePhysicalArrowGermEq C1 C2 q1.1 q2.1
           let QCalAff := Quot CalAffGermRel
           let RootedOpRef := {d : Σ (n1 n2 : ℕ),
               IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
               (Fin n1 → ι) × (Fin n2 → κ) ×
               CalibratedAffineHom (Fin n1) ι × CalibratedAffineHom κ (Fin n2) ×
               OpPhysicalComparison (Fin n1) (Fin n2) //
             let O1' := d.2.2.1
             let O2' := d.2.2.2.1
             let ref1 := d.2.2.2.2.1
             let ref2 := d.2.2.2.2.2.1
             let h_from1 := d.2.2.2.2.2.2.1
             let h_to2 := d.2.2.2.2.2.2.2.1
             let comp := d.2.2.2.2.2.2.2.2
             let x2 := comp.affHom.base 0
             IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
             IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
             h4HasLocalSkyModuleDataV1 O2' x2 ∧
             h4IsOpRefinementNear O2 O2' ref2 x2 ∧
             h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
             h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
             IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
             h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
             h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
             IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
             (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
               atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
             (∃ (h_base : CalibratedAffineHom ι κ),
               IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
               h_base.base 0 = x2 ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                 (comp.affHom, comp.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
             (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
               letI := fγ
               letI := fδ
               let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
                 (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
               let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                 (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
               let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
                 ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
               let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
                 ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
               ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α₀) (fun _ => O1)
                   (fun _ => (0 : MPt)) keepS)
                 (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × β₀) (fun _ => O2)
                   (fun _ => x2) keepT)
                 (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
                   keep1)
                 (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
                 (old1 : γ → Fin d.1 × α₀) (old2 : δ → Fin d.2.1 × β₀),
                 h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                 h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
                 (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                 (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                 (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                 h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                 IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
           let CommonRefOpEquiv : RootedOpRef → RootedOpRef → Prop := fun d1 d2 =>
             let O1_A := d1.1.2.2.1
             let O2_A := d1.1.2.2.2.1
             let r1A := d1.1.2.2.2.2.1
             let r2A := d1.1.2.2.2.2.2.1
             let c1 := d1.1.2.2.2.2.2.2.2.2
             let O1_B := d2.1.2.2.1
             let O2_B := d2.1.2.2.2.1
             let r1B := d2.1.2.2.2.2.1
             let r2B := d2.1.2.2.2.2.2.1
             let c2 := d2.1.2.2.2.2.2.2.2.2
             ∃ (m n : ℕ)
               (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
               (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
               (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
               (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
               (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
               let r1C : Fin m → ι := r1A ∘ p1A
               let r2C : Fin n → κ := r2A ∘ p2A
               let x2 := c1.affHom.base 0
               IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
               IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
               IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
               h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
               h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
               IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
               h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
               h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
               IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
               (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                 atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
               c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
               (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
               (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
               (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
               (∀ a b, c2_C.kOp a b =
                 O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                   O1.phiOp (r1B (p1B a)) (r1C a)) ∧
               (∀ a1 a2 b1 b2,
                 let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                   (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
                 let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                   (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
                 c2_C.TOp a1 a2 b1 b2 =
                   f1ZProd 0 0
                     (O2.phiOp (r2C b1) (r2B (p2B b1))
                       (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                         (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                     dT) ∧
               (∀ a b, c2_C.FMod a b =
                 O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                   O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
               (∀ h1_O,
                 IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
                   (c1.affHom, c1.spin)
                   (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                     c1.spin) →
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                   (c1_C.affHom, c1_C.spin)
                   (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
               (∀ h2_O,
                 IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
                   (c2.affHom, c2.spin)
                   (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                     c2.spin) →
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                   (c2_C.affHom, c2_C.spin)
                   (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
               (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
                 letI := fγC
                 letI := fδC
                 ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt))
                     (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
                   (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                     (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
                   (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                   IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
                   IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C)) ∧
               OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
           let QRootedOpRef := Quot CommonRefOpEquiv
           Equivalence CommonRefOpEquiv ∧
           Equivalence CalAffGermRel ∧
           ∃ e : QRootedOpRef ≃ QCalAff,
             (∀ (d : RootedOpRef) (q : CalAff),
               e (Quot.mk _ d) = Quot.mk _ q ↔
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                   (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                   (h4CompAffHom C2 (h4CompAffHom C1 d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                     q.1.2)) ∧
             (∀ d1 d2 : RootedOpRef,
               CommonRefOpEquiv d1 d2 ↔ e (Quot.mk _ d1) = e (Quot.mk _ d2)) ∧
             (∀ (h : CalibratedAffineHom ι κ)
               (h1 : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h 1)
               (hC : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h FullSpinGroup.central),
               (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩ : QCalAff) ≠
                 Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩ ∧
               e.symm (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩) ≠
                 e.symm (Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩)) ∧
             FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin))) ∧
       -- (3) Identity / central-spin distinction, composition naturality, and H.4 counit compatibility.
       (-- (3a) Identity vs central-spin twist distinction on `QRootedOpRef ≃ QCalAff` and saturated `h4IdOpComparison`.
        (∀ {Lam : ℂ} {ι α₀ : Type} [Fintype α₀]
           (O : IndependentOperatorTuple ι)
           (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
           (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
           let C := opToCalibratedAffine O
           IsIndependentOperatorObjectV2 Lam O →
           IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1 →
           let CalAff := {q : CalibratedAffineHom ι ι × FullSpinGroup.Spin //
             IsCalibratedAffinePhysicalArrow C C rho E phi psi q.1 q.2}
           let QCalAff := Quot (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
           ∃ (hId1 : IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1)
             (hIdC : IsCalibratedAffinePhysicalArrow C C rho E phi psi
               (idCalibratedAffineHom C) FullSpinGroup.central),
             (Quot.mk (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
               ⟨(idCalibratedAffineHom C, 1), hId1⟩ : QCalAff) ≠
             Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩ ∧
             FullSpinGroup.central * FullSpinGroup.central = (1 : FullSpinGroup.Spin) ∧
             (∀ (QOp : Type) (e : QOp ≃ QCalAff),
               e.symm (Quot.mk _ ⟨(idCalibratedAffineHom C, 1), hId1⟩) ≠
               e.symm (Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩)) ∧
             (∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
               (γ : Type) (fγ : Fintype γ),
               letI := fγ
               let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
                 (∃ a, ref a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i
               let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
                 ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
               ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × α₀) (fun _ => O)
                   (fun _ => (0 : MPt)) keepS)
                 (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
                   keepR)
                 (oldR : γ → Fin n × α₀),
                 IsIndependentOperatorObjectV2 Lam R ∧
                 IsOpFiniteRefinementV2 O R ref ∧
                 h4AnchoredEndpointRootV1 (C := oldS) ref Cs ∧
                 h4SameOriginalRootSliceV1 Cs CR oldR ∧
                 IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
                 IsRootedOpPhysicalComparisonV1 R R rho E phi psi
                   (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
                 ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
                     (h4IdOpComparison R FullSpinGroup.central))) ∧
        -- (3b) Composition naturality: fixed-mark-first + moving-second congruence, moving-first + fixed-second
        --      right congruence, and operator-level rooted composition / associativity / unit laws.
        ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
           (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
           (O3 : IndependentOperatorTuple ι₃)
           (rho2 rho3 : ℝ)
           (E2 E3 : Point → Matrix Index Index ℂ) (phi2 psi2 phi3 psi3 : Point → Point),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           let C3 := opToCalibratedAffine O3
           IsIndependentOperatorObjectV2 Lam O1 →
           IsIndependentOperatorObjectV2 Lam O2 →
           IsIndependentOperatorObjectV2 Lam O3 →
           ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 h23' : CalibratedAffineHom ι₂ ι₃)
             (s12 s12' s23 s23' : FullSpinGroup.Spin),
             IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
             IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
             IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23 s23 →
             IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23' s23' →
             h12.base 0 = 0 →
             CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
             CalibratedAffinePhysicalArrowGermEq C2 C3 (h23, s23) (h23', s23') →
             CalibratedAffinePhysicalArrowGermEq C1 C3
               (h4CompAffHom C2 h12 h23, s23 * s12)
               (h4CompAffHom C2 h12' h23', s23' * s12')) ∧
         (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
           (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
           (O3 : IndependentOperatorTuple ι₃)
           (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point),
           let C1 := opToCalibratedAffine O1
           let C2 := opToCalibratedAffine O2
           let C3 := opToCalibratedAffine O3
           IsIndependentOperatorObjectV2 Lam O1 →
           IsIndependentOperatorObjectV2 Lam O2 →
           IsIndependentOperatorObjectV2 Lam O3 →
           ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃)
             (s12 s12' s23 : FullSpinGroup.Spin),
             IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
             IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
             h23.base = id →
             IsCalibratedAffineComparison C2 C3 h23 →
             (∀ a b z j, AtlasInChart O2.OY (O2.Q (h12.base 0) a b z) j →
               atlasCoord O2.phiY (O2.Q (h12.base 0) a b z) j ∈ h23.Vsrc j) →
             CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
             CalibratedAffinePhysicalArrowGermEq C1 C3
               (h4CompAffHom C2 h12 h23, s23 * s12)
               (h4CompAffHom C2 h12' h23, s23 * s12')) ∧
         -- Operator-level rooted literal composition on a finite refinement, plus associativity & unit laws.
         ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type}
             [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α₁] [Fintype α₂] [Fintype α₃]
             {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
             {O3 : IndependentOperatorTuple ι₃}
             {rho1 rho2 rho3 : ℝ}
             {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
             {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
             {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
             {r3 : MPt → ι₃ → H3ModQ → Prop}
             (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
             (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2)
             (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3)
             (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0),
             IsIndependentOperatorObjectV2 Lam O1 →
             IsIndependentOperatorObjectV2 Lam O2 →
             IsIndependentOperatorObjectV2 Lam O3 →
             h4RootSliceStandardAtV1 C1 → h4RootSliceStandardAtV1 C2 → h4RootSliceStandardAtV1 C3 →
             (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
             (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j → r2 0 j q) →
             (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 k → r3 0 k q) →
             C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
             C2.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
             C3.flat 0 ((false, false), false) f1CalibratedConePt = O3.coneFrame 0 →
             IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2) →
             IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3) →
             IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3)
               rho3 E3 phi3 psi3 (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom)
               (c2.spin * c1.spin) →
             ∃ (m n : ℕ) (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
               (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
               (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to3 : CalibratedAffineHom ι₃ (Fin n))
               (c3 : OpPhysicalComparison (Fin m) (Fin n))
               (γ₁ γ₃ : Type) (fγ₁ : Fintype γ₁) (fγ₃ : Fintype γ₃),
               letI := fγ₁
               letI := fγ₃
               let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
                 ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
               let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
                 ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom 0 b
               ∃ (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt))
                   keep1)
                 (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => (0 : MPt))
                   keep3)
                 (old1 : γ₁ → α₁) (old3 : γ₃ → α₃) (h30 : c3.affHom.base 0 = 0),
                 IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
                 IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
                 h_from1.base = id ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
                 (∃ h_to1 : CalibratedAffineHom ι₁ (Fin m), h_to1.base = id ∧
                   IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
                   CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O1')
                     (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_to1)
                     (idCalibratedAffineHom (opToCalibratedAffine O1'))) ∧
                 h_to3.base = id ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
                 (∃ h_from3 : CalibratedAffineHom (Fin n) ι₃, h_from3.base = id ∧
                   IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
                   CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3')
                     (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3)
                     (idCalibratedAffineHom (opToCalibratedAffine O3'))) ∧
                 h4SameOriginalRootSliceV1 C1 C1' old1 ∧ h4SameOriginalRootSliceV1 C3 C3' old3 ∧
                 C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 ∧
                 C3'.flat 0 ((false, false), false) f1CalibratedConePt = O3'.coneFrame 0 ∧
                 c3.affHom.base = (fun x => c2.affHom.base (c1.affHom.base x)) ∧
                 c3.spin = c2.spin * c1.spin ∧
                 (∀ a b, c3.kOp a b = c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
                 (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 =
                   f1ZProd 0 0
                     (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
                     (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
                 (∀ a b, c3.FMod a b = c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
                 CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3')
                   (c3.affHom, c3.spin)
                   (h4CompAffHom (opToCalibratedAffine O3)
                     (h4CompAffHom (opToCalibratedAffine O1) h_from1
                       (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom))
                     h_to3,
                     c2.spin * c1.spin) ∧
                 IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
                 (∀ R : H4RootedPhysicalSliceWindowV1 (h := c3.affHom) (k := c3.kOp) C1' (h30.symm ▸ C3'),
                   h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod)) ∧
          ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ α₁ α₄ : Type} [Fintype α₁] [Fintype α₄]
             {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
             {O3 : IndependentOperatorTuple ι₃} {O4 : IndependentOperatorTuple ι₄}
             {rho1 rho2 rho3 rho : ℝ}
             {E1 E2 E3 E : Point → Matrix Index Index ℂ}
             {phi1 psi1 phi2 psi2 phi3 psi3 phi psi : Point → Point}
             {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
             {c3 : OpPhysicalComparison ι₃ ι₄}
             {cL cR : OpPhysicalComparison ι₁ ι₄}
             {r1 : MPt → ι₁ → H3ModQ → Prop} {r4 : MPt → ι₄ → H3ModQ → Prop}
             (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
             (C4L : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
               (fun _ => cL.affHom.base 0) r4)
             (C4R : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
               (fun _ => cR.affHom.base 0) r4),
             let D1 := opToCalibratedAffine O1
             let D2 := opToCalibratedAffine O2
             let D3 := opToCalibratedAffine O3
             let D4 := opToCalibratedAffine O4
             IsIndependentOperatorObjectV2 Lam O1 →
             IsIndependentOperatorObjectV2 Lam O2 →
             IsIndependentOperatorObjectV2 Lam O3 →
             IsIndependentOperatorObjectV2 Lam O4 →
             h4HasLocalSkyModuleDataV1 O4 (cL.affHom.base 0) →
             h4RootSliceStandardAtV1 C4L →
             (∀ h0 : cL.affHom.base 0 = cR.affHom.base 0, h0 ▸ C4L = C4R) →
             IsCalibratedAffinePhysicalArrow D1 D2 rho1 E1 phi1 psi1 c1.affHom c1.spin →
             c1.affHom.base 0 = 0 →
             IsCalibratedAffinePhysicalArrow D2 D3 rho2 E2 phi2 psi2 c2.affHom c2.spin →
             c2.affHom.base 0 = 0 →
             IsCalibratedAffinePhysicalArrow D3 D4 rho3 E3 phi3 psi3 c3.affHom c3.spin →
             IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cL C1 C4L →
             IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cR C1 C4R →
             CalibratedAffinePhysicalArrowGermEq D1 D4 (cL.affHom, cL.spin)
               (h4CompAffHom D3 (h4CompAffHom D2 c1.affHom c2.affHom) c3.affHom,
                 (c3.spin * c2.spin) * c1.spin) →
             CalibratedAffinePhysicalArrowGermEq D1 D4 (cR.affHom, cR.spin)
               (h4CompAffHom D2 c1.affHom (h4CompAffHom D3 c2.affHom c3.affHom),
                 c3.spin * (c2.spin * c1.spin)) →
             OpPhysicalHomEquivV2 O1 O4 cL cR) ∧
           (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
             {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
             {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
             {c cL : OpPhysicalComparison ι κ}
             {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
             (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
             (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
               (fun _ => c.affHom.base 0) rt)
             (CtL : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
               (fun _ => cL.affHom.base 0) rt),
             let D1 := opToCalibratedAffine O1
             let D2 := opToCalibratedAffine O2
             IsIndependentOperatorObjectV2 Lam O1 →
             IsIndependentOperatorObjectV2 Lam O2 →
             h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
             h4RootSliceStandardAtV1 Ct →
             (∀ h0 : c.affHom.base 0 = cL.affHom.base 0, h0 ▸ Ct = CtL) →
             IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
             IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cL Cs CtL →
             CalibratedAffinePhysicalArrowGermEq D1 D2 (cL.affHom, cL.spin)
               (h4CompAffHom D2 c.affHom (idCalibratedAffineHom D2), 1 * c.spin) →
             OpPhysicalHomEquivV2 O1 O2 cL c) ∧
           (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
             {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
             {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
             {c cR : OpPhysicalComparison ι κ}
             {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
             (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
             (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
               (fun _ => c.affHom.base 0) rt)
             (CtR : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
               (fun _ => cR.affHom.base 0) rt),
             let D1 := opToCalibratedAffine O1
             let D2 := opToCalibratedAffine O2
             IsIndependentOperatorObjectV2 Lam O1 →
             IsIndependentOperatorObjectV2 Lam O2 →
             h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
             h4RootSliceStandardAtV1 Ct →
             (∀ h0 : c.affHom.base 0 = cR.affHom.base 0, h0 ▸ Ct = CtR) →
             IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
             IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cR Cs CtR →
             CalibratedAffinePhysicalArrowGermEq D1 D2 (cR.affHom, cR.spin)
               (h4CompAffHom D1 (idCalibratedAffineHom D1) c.affHom, c.spin * 1) →
             OpPhysicalHomEquivV2 O1 O2 cR c)))) ∧
        -- (3c) Universal direct quantizer `Q(C)`, universal fixed-mark rooted physical counit for any
        --      independently admitted `(O, Q_C)`, and genuine operator-level naturality on exact Part 2
        --      quotient carriers `QRootedOpRef` and `QCalAff`.
        (-- (3c.1) Universal direct quantizer `Q_C = Q(C)` depending ONLY on `C` (quantified before `O`),
         --        carrying the H.4 fixed-mark rooted physical counit for every admitted `O` over `C`.
         (∀ {Lam : ℂ} {ι : Type} (C : CalibratedAffineTuple ι),
            IsCalibratedAffineObject Lam C →
            ∃ (n : ℕ) (Q_C : IndependentOperatorTuple (Fin n))
              (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
              (oldQ : H4OriginalRootAtEndpointV1 (α := Fin n) Q_C 0),
              let C_Q := opToCalibratedAffine Q_C
              IsIndependentOperatorObjectV2 Lam Q_C ∧
              Q_C.e0 = C.e0 ∧ Q_C.beta0 = C.beta0 ∧
              h_to.base = id ∧ h_from.base = id ∧
              IsCalibratedAffineComparison C C_Q h_to ∧
              IsCalibratedAffineComparison C_Q C h_from ∧
              CalibratedAffineComparisonGermEq C C
                (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) ∧
              CalibratedAffineComparisonGermEq C_Q C_Q
                (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) ∧
              (∀ {α₀ : Type} [Fintype α₀]
                 (O : IndependentOperatorTuple ι)
                 (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
                 IsIndependentOperatorObjectV2 Lam O →
                 opToCalibratedAffine O = C →
                 h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
                   h_to h_from (fun _ => 0) (fun _ => 0) oldS.atlas oldQ.atlas)) ∧
         -- (3c.2) Universal fixed-mark rooted physical counit for ANY two independently admitted
         --        operator objects `(O, Q_C)` linked by a fixed-mark calibrated-affine equivalence.
         (∀ {Lam : ℂ} {ι μ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
            (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
            (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
            (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
            (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
            let C := opToCalibratedAffine O
            let C_Q := opToCalibratedAffine Q_C
            IsIndependentOperatorObjectV2 Lam O →
            IsIndependentOperatorObjectV2 Lam Q_C →
            IsCalibratedAffineComparison C C_Q h_to →
            IsCalibratedAffineComparison C_Q C h_from →
            (h_from.base ∘ h_to.base) =ᶠ[𝓝 (0 : MPt)] id →
            (h_to.base ∘ h_from.base) =ᶠ[𝓝 (0 : MPt)] id →
            h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
              h_to h_from (fun _ => 0) (fun _ => 0) oldO.atlas oldQ.atlas) ∧
         -- (3c.3) Genuine operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`
         --        on the EXACT Part 2 carrier types `QRootedOpRef` and `QCalAff`, commuting with every
         --        Part 2 Hom-bijection `(eO, eQ)` and preserving central Spin `(-1, -1)` separation.
         (∀ {Lam : ℂ} {ι μ κ α₀ β₀ γ₀ : Type} [Fintype α₀] [Fintype β₀] [Fintype γ₀]
            (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
            (O2 : IndependentOperatorTuple κ)
            (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
            (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
            (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
            (W2 : Set MPt)
            (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := γ₀) O2 x)
            (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
            let C := opToCalibratedAffine O
            let C_Q := opToCalibratedAffine Q_C
            let C2 := opToCalibratedAffine O2
            IsIndependentOperatorObjectV2 Lam O →
            IsIndependentOperatorObjectV2 Lam Q_C →
            IsIndependentOperatorObjectV2 Lam O2 →
            h_to.base = id → h_from.base = id →
            IsCalibratedAffineComparison C C_Q h_to →
            IsCalibratedAffineComparison C_Q C h_from →
            CalibratedAffineComparisonGermEq C C
              (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) →
            CalibratedAffineComparisonGermEq C_Q C_Q
              (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) →
            IsOpen W2 →
            (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
            (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
              (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
                f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
                O2.coneFrame x ≠ 0) ∧
              ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
            (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
              IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h A → h.base 0 ∈ W2) →
            (∀ (h : CalibratedAffineHom μ κ) (A : FullSpinGroup.Spin),
              IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi h A → h.base 0 ∈ W2) →
            let CalAffO := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
              IsCalibratedAffinePhysicalArrow C C2 rho E phi psi q.1 q.2}
            let CalAffGermRelO : CalAffO → CalAffO → Prop := fun q1 q2 =>
              CalibratedAffinePhysicalArrowGermEq C C2 q1.1 q2.1
            let QCalAffO := Quot CalAffGermRelO
            let CalAffQ := {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
              IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi q.1 q.2}
            let CalAffGermRelQ : CalAffQ → CalAffQ → Prop := fun q1 q2 =>
              CalibratedAffinePhysicalArrowGermEq C_Q C2 q1.1 q2.1
            let QCalAffQ := Quot CalAffGermRelQ
            let mkRootedOpRef : ∀ {ν α' : Type} [Fintype α']
                (O1 : IndependentOperatorTuple ν),
                H4OriginalRootAtEndpointV1 (α := α') O1 0 → Type :=
              fun {ν α'} fα' O1 oldS =>
                letI := fα'
                let C1 := opToCalibratedAffine O1
                {d : Σ (n1 n2 : ℕ),
                   IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
                   (Fin n1 → ν) × (Fin n2 → κ) ×
                   CalibratedAffineHom (Fin n1) ν × CalibratedAffineHom κ (Fin n2) ×
                   OpPhysicalComparison (Fin n1) (Fin n2) //
                 let O1' := d.2.2.1
                 let O2' := d.2.2.2.1
                 let ref1 := d.2.2.2.2.1
                 let ref2 := d.2.2.2.2.2.1
                 let h_from1 := d.2.2.2.2.2.2.1
                 let h_to2 := d.2.2.2.2.2.2.2.1
                 let comp := d.2.2.2.2.2.2.2.2
                 let x2 := comp.affHom.base 0
                 IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
                 IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
                 h4HasLocalSkyModuleDataV1 O2' x2 ∧
                 h4IsOpRefinementNear O2 O2' ref2 x2 ∧
                 h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
                 h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
                 h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
                 h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
                 IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
                 (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                   atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
                 (∃ (h_base : CalibratedAffineHom ν κ),
                   IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
                   h_base.base 0 = x2 ∧
                   CalibratedAffinePhysicalArrowGermEq
                     (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                     (comp.affHom, comp.spin)
                     (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
                 (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
                   letI := fγ
                   letI := fδ
                   let keepS : MPt → ν → H3ModQ → Prop := fun _ i q =>
                     (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
                   let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                     (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
                   let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
                     ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
                   let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
                     ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
                   ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α') (fun _ => O1)
                       (fun _ => (0 : MPt)) keepS)
                     (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × γ₀) (fun _ => O2)
                       (fun _ => x2) keepT)
                     (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1')
                       (fun _ => (0 : MPt)) keep1)
                     (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
                       keep2)
                     (old1 : γ → Fin d.1 × α') (old2 : δ → Fin d.2.1 × γ₀),
                     h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                     h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
                     (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                     (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                     (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                     h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                     IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
            let mkCommonRefOpEquiv : ∀ {ν α' : Type} [Fintype α']
                (O1 : IndependentOperatorTuple ν)
                (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
                mkRootedOpRef O1 oldS → mkRootedOpRef O1 oldS → Prop :=
              fun {ν _} _ O1 _ d1 d2 =>
                let C1 := opToCalibratedAffine O1
                let O1_A := d1.1.2.2.1
                let O2_A := d1.1.2.2.2.1
                let r1A := d1.1.2.2.2.2.1
                let r2A := d1.1.2.2.2.2.2.1
                let c1 := d1.1.2.2.2.2.2.2.2.2
                let O1_B := d2.1.2.2.1
                let O2_B := d2.1.2.2.2.1
                let r1B := d2.1.2.2.2.2.1
                let r2B := d2.1.2.2.2.2.2.1
                let c2 := d2.1.2.2.2.2.2.2.2.2
                ∃ (m n : ℕ)
                  (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
                  (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
                  (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
                  (h_from1C : CalibratedAffineHom (Fin m) ν) (h_to2C : CalibratedAffineHom κ (Fin n))
                  (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
                  let r1C : Fin m → ν := r1A ∘ p1A
                  let r2C : Fin n → κ := r2A ∘ p2A
                  let x2 := c1.affHom.base 0
                  IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
                  IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
                  IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
                  h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
                  h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
                  IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
                  h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
                  h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
                  IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
                  (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                    atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
                  c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
                  (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
                  (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
                  (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
                  (∀ a b, c2_C.kOp a b =
                    O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                      O1.phiOp (r1B (p1B a)) (r1C a)) ∧
                  (∀ a1 a2 b1 b2,
                    let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                      (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
                    let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                      (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
                    c2_C.TOp a1 a2 b1 b2 =
                      f1ZProd 0 0
                        (O2.phiOp (r2C b1) (r2B (p2B b1))
                          (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                            (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                        dT) ∧
                  (∀ a b, c2_C.FMod a b =
                    O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                      O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
                  (∀ h1_O,
                    IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
                      (c1.affHom, c1.spin)
                      (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                        c1.spin) →
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                      (c1_C.affHom, c1_C.spin)
                      (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
                  (∀ h2_O,
                    IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
                      (c2.affHom, c2.spin)
                      (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                        c2.spin) →
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                      (c2_C.affHom, c2_C.spin)
                      (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
                  (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
                    letI := fγC
                    letI := fδC
                    ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C)
                        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
                      (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
                      (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                      IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C
                        (h1C0.symm ▸ Ct_C) ∧
                      IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C
                        (h2C0.symm ▸ Ct_C)) ∧
                  OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
            let RootedOpRefO := mkRootedOpRef O oldO
            let CommonRefOpEquivO := mkCommonRefOpEquiv O oldO
            let QRootedOpRefO := Quot CommonRefOpEquivO
            let RootedOpRefQ := mkRootedOpRef Q_C oldQ
            let CommonRefOpEquivQ := mkCommonRefOpEquiv Q_C oldQ
            let QRootedOpRefQ := Quot CommonRefOpEquivQ
            ∃ (Φ_cal : QCalAffO ≃ QCalAffQ) (Φ_op : QRootedOpRefO ≃ QRootedOpRefQ),
              (∀ (q : CalAffO),
                ∃ hq : IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi
                    (h4CompAffHom C h_from q.1.1) q.1.2,
                  Φ_cal (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C h_from q.1.1, q.1.2), hq⟩) ∧
              (∀ (q : CalAffQ),
                ∃ hq : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi
                    (h4CompAffHom C_Q h_to q.1.1) q.1.2,
                  Φ_cal.symm (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2), hq⟩) ∧
              (∀ (dO : RootedOpRefO) (dQ : RootedOpRefQ),
                Φ_op (Quot.mk _ dO) = Quot.mk _ dQ ↔
                  ∃ (hO : CalibratedAffineHom ι κ),
                    IsCalibratedAffinePhysicalArrow C C2 rho E phi psi hO dO.1.2.2.2.2.2.2.2.2.spin ∧
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                      (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                      (h4CompAffHom C2 (h4CompAffHom C dO.1.2.2.2.2.2.2.1 hO) dO.1.2.2.2.2.2.2.2.1,
                        dO.1.2.2.2.2.2.2.2.2.spin) ∧
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                      (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                      (h4CompAffHom C2
                        (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 (h4CompAffHom C h_from hO))
                        dQ.1.2.2.2.2.2.2.2.1,
                        dO.1.2.2.2.2.2.2.2.2.spin)) ∧
              (∀ (dQ : RootedOpRefQ) (dO : RootedOpRefO),
                Φ_op.symm (Quot.mk _ dQ) = Quot.mk _ dO ↔
                  ∃ (hQ : CalibratedAffineHom μ κ),
                    IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi hQ dQ.1.2.2.2.2.2.2.2.2.spin ∧
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                      (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                      (h4CompAffHom C2 (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 hQ) dQ.1.2.2.2.2.2.2.2.1,
                        dQ.1.2.2.2.2.2.2.2.2.spin) ∧
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                      (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                      (h4CompAffHom C2
                        (h4CompAffHom C dO.1.2.2.2.2.2.2.1 (h4CompAffHom C_Q h_to hQ))
                        dO.1.2.2.2.2.2.2.2.1,
                        dQ.1.2.2.2.2.2.2.2.2.spin)) ∧
              (∀ (h : CalibratedAffineHom ι κ)
                (h1 : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h 1)
                (hC : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h FullSpinGroup.central)
                (d1 dC : RootedOpRefO),
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
                  (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
                  (h4CompAffHom C2 (h4CompAffHom C d1.1.2.2.2.2.2.2.1 h) d1.1.2.2.2.2.2.2.2.1, 1) →
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine dC.1.2.2.1) (opToCalibratedAffine dC.1.2.2.2.1)
                  (dC.1.2.2.2.2.2.2.2.2.affHom, dC.1.2.2.2.2.2.2.2.2.spin)
                  (h4CompAffHom C2 (h4CompAffHom C dC.1.2.2.2.2.2.2.1 h) dC.1.2.2.2.2.2.2.2.1,
                    FullSpinGroup.central) →
                (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
                  Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩ ∧
                Φ_cal (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩) ≠
                  Φ_cal (Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩) ∧
                (Quot.mk CommonRefOpEquivO d1 : QRootedOpRefO) ≠ Quot.mk CommonRefOpEquivO dC ∧
                Φ_op (Quot.mk CommonRefOpEquivO d1) ≠ Φ_op (Quot.mk CommonRefOpEquivO dC)) ∧
              (∀ (eO : QRootedOpRefO ≃ QCalAffO) (eQ : QRootedOpRefQ ≃ QCalAffQ),
                (∀ (d : RootedOpRefO) (q : CalAffO),
                  eO (Quot.mk _ d) = Quot.mk _ q ↔
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                      (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                      (h4CompAffHom C2 (h4CompAffHom C d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                        q.1.2)) →
                (∀ (d : RootedOpRefQ) (q : CalAffQ),
                  eQ (Quot.mk _ d) = Quot.mk _ q ↔
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                      (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                      (h4CompAffHom C2 (h4CompAffHom C_Q d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                        q.1.2)) →
                ∀ z : QRootedOpRefO, eQ (Φ_op z) = Φ_cal (eO z)))))) ∧
      ((let Lc := i3FullSpinMatrix FullSpinGroup.central
        Lc = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ Lc ≠ 1 ∧ Lc.det = 1 ∧ (∀ Z : Fin 4 → ℂ, Z ≠ 0 → Lc.mulVec Z = -Z ∧ Lc.mulVec Z ≠ Z) ∧
        (∀ K : Matrix (Fin 4) (Fin 4) ℂ, j3PullbackTwoForm Lc K = K ∧ j3PushforwardContraTwoForm Lc K = K) ∧
        (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ), j3PullbackTwoForm Lc (i3ExteriorSquareMap σ μ ρ) = i3ExteriorSquareMap σ μ ρ) ∧
        (∀ c : ℂ, j3PullbackTwoForm Lc (i3InfinityCov c) = i3InfinityCov c ∧ j3PushforwardContraTwoForm Lc (i3InfinityContra c) = i3InfinityContra c) ∧
        (∀ (κ π : Fin 2 → ℂ), (Matrix.toLin' Lc '' (j2FlagLine π : Set (Fin 4 → ℂ)) = (j2FlagLine π : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' Lc '' (j2FlagHyperplane κ : Set (Fin 4 → ℂ)) = (j2FlagHyperplane κ : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (Lc⁻¹).transpose '' (j2FlagAnnLine κ : Set (Fin 4 → ℂ)) = (j2FlagAnnLine κ : Set (Fin 4 → ℂ)))) ∧
        (∀ v : Point, FullSpinGroup.vectorAction FullSpinGroup.central v = v) ∧
        (∀ (w α : Fin 4 → ℂ) (v : MPt), j2FlagLinePairing (Lc.mulVec w) (Matrix.vecMul α Lc⁻¹) v = j2FlagLinePairing w α v) ∧
        (∀ (m : ℕ) (z : ℂ), ((-1 : ℂ) * z) ^ (2 * m) = z ^ (2 * m))) ∧
       (∀ (Λ : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι) (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
          IsIndependentOperatorObjectV2 Λ O → IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O) rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
          ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι), IsIndependentOperatorObjectV2 Λ R ∧ IsOpFiniteRefinementV2 O R ref ∧
            IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧ IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
            j3InducedLTMatrix (h4IdOpComparison R 1) = 1 ∧ j3InducedLTMatrix (h4IdOpComparison R FullSpinGroup.central) = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
            j3InducedLTMatrix (h4IdOpComparison R FullSpinGroup.central) ≠ j3InducedLTMatrix (h4IdOpComparison R 1) ∧
            ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central))))) ∧
    -- =========================================================================
    -- ASSERTION (5) — SIMULTANEOUS FOOTER:
    -- (5a) Every marked local analytic Einstein germ (all Weyl types, all Λ incl. 0) recovered with wired α_A;
    -- (5b) Typed coupled Lorentz restriction (curved J_LT + G.5 + H.4 2B/2C + simultaneous source lift);
    -- (5c) Bounded holomorphic families, actual finite jets, & conditioned finite diagrams
    -- =========================================================================
    (-- (5a) Every marked Einstein germ, all Weyl/Petrov types, & Λ = 0 Minkowski limit realized with wired α_A
     ((∀ (Λ : ℂ) (h : MetricField), IsMarkedEinsteinGerm Λ h → ∃ δ ρ_in : ℝ, RealizesWithAlphaVia P pick Λ h δ ρ_in) ∧
      (∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a), let a₀ := singleGenerationInput Λ a; let ha₀ := sameRootedSingleInput Λ a ha
         ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v), let out := pick.operator a₀ ha₀ u v 0 h0
           IsIndependentOperatorObjectV2 Λ out.tuple ∧ IsCalibratedAffineObject Λ (opToCalibratedAffine out.tuple) ∧ J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
           ∃ g g_read : MetricField, CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
             germPlusRecord Λ g = generationPlus a ∧ germMinusRecord Λ g = generationMinus a ∧
             g =ᶠ[𝓝 (0 : Point)] g_read ∧ J6SourceSideAlphaComparison Λ out.tuple (fun _ => (0 : MPt)) out.root g_read g ∧
             ∀ δ' ρ' : ℝ, IsOriginalInput (germInput Λ g δ' ρ') → OriginalInputEquiv (germInput Λ g δ' ρ') a) ∧
      (∀ (Λ : ℂ) (U₀ : Spinor.FreePlus ℂ 0) (V₀ : Spinor.FreeMinus ℂ 0),
         (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ), IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            germPlusRecord Λ h 0 = U₀ ∧ (∀ r : ℕ, germPlusRecord Λ h (r + 1) = 0) ∧ IsPurePositiveChiralRecord Λ h ∧ IsSelfDualWeylOn Λ h ρ E ∧ IsPurePositiveInput (germInput Λ h δ ρ_in) ∧
            (∀ A B C D : SpinIndex, positiveWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧ RealizesWithAlphaVia P pick Λ h δ ρ_in) ∧
         (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ), IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            germMinusRecord Λ h 0 = V₀ ∧ (∀ r : ℕ, germMinusRecord Λ h (r + 1) = 0) ∧ IsPureNegativeChiralRecord Λ h ∧ IsAntiSelfDualWeylOn Λ h ρ E ∧ IsPureNegativeInput (germInput Λ h δ ρ_in) ∧
            (∀ A B C D : SpinIndex, negativeWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧ RealizesWithAlphaVia P pick Λ h δ ρ_in) ∧
         (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ), IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            germPlusRecord Λ h 0 = U₀ ∧ germMinusRecord Λ h 0 = V₀ ∧
            (∀ A B C D : SpinIndex, positiveWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
            (∀ A B C D : SpinIndex, negativeWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧ RealizesWithAlphaVia P pick Λ h δ ρ_in)) ∧
      (∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput 0 flatMetricField δ ρ_in)), IsDoubleChiralZeroInput (germInput 0 flatMetricField δ ρ_in) ∧
         let a₀ := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ_in); let ha₀ := sameRootedSingleInput 0 (germInput 0 flatMetricField δ ρ_in) ha
         ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v), let out := pick.operator a₀ ha₀ u v 0 h0
           IsIndependentOperatorObjectV2 0 out.tuple ∧ J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
           ∃ g g_read : MetricField, CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm 0 g ∧ normalProlongationLambda g (fun _ => 1) 0 = 0 ∧
             IsPurePositiveChiralRecord 0 g ∧ IsPureNegativeChiralRecord 0 g ∧ FixedMarkIsometric g flatMetricField ∧ FixedMarkIsometric flatMetricField g ∧
             g =ᶠ[𝓝 (0 : Point)] g_read ∧ J6SourceSideAlphaComparison 0 out.tuple (fun _ => (0 : MPt)) out.root g_read flatMetricField)) ∧
     -- (5b) Typed coupled Lorentz restriction: Prop J.7 + Thm J.6 Part V + unconditional curved J.6d Part 1 +
     --      H.4 Card 2B/2C (equivalence, O_flat inhabitation, unconditional global lift, G.5 square & s ≠ 1) +
     --      simultaneous source-to-curved-duality & operator-real-structure lift on (P, pick)
     ((((j7HermitianH.conjTranspose = j7HermitianH ∧ j7HermitianH * j7HermitianH = 1 ∧ j7HermitianH.det = 1 ∧ j7HermitianH⁻¹ = j7HermitianH ∧
          (∀ Z₁ Z₂ : Fin 4 → ℂ, j7AntilinearDual (Z₁ + Z₂) = j7AntilinearDual Z₁ + j7AntilinearDual Z₂) ∧
          (∀ (a : ℂ) (Z : Fin 4 → ℂ), j7AntilinearDual (a • Z) = star a • j7AntilinearDual Z) ∧
          (∀ Z : Fin 4 → ℂ, j7AntilinearDualComp (j7AntilinearDual Z) = Z) ∧ (∀ W : Fin 4 → ℂ, j7AntilinearDual (j7AntilinearDualComp W) = W) ∧
          (∀ Z₁ Z₂ : Fin 4 → ℂ, star (dotProduct (j7AntilinearDual Z₁) Z₂) = dotProduct (j7AntilinearDual Z₂) Z₁)) ∧
        ((∀ g : FullSpinGroup.Spin, j7FullSpinMatrix g = g5FlatTwistorMatrix 0 g ∧ (j7FullSpinMatrix g).det = 1 ∧
            (j7FullSpinMatrix g).conjTranspose * j7HermitianH * j7FullSpinMatrix (spinConj g) = j7HermitianH ∧
            ∀ Z : Fin 4 → ℂ, j7AntilinearDual ((j7FullSpinMatrix g).mulVec Z) = Matrix.vecMul (j7AntilinearDual Z) (j7FullSpinMatrix (spinConj g)⁻¹)) ∧
         j7FullSpinMatrix 1 = 1 ∧ (∀ g₁ g₂ : FullSpinGroup.Spin, j7FullSpinMatrix (g₁ * g₂) = j7FullSpinMatrix g₁ * j7FullSpinMatrix g₂) ∧
         (∀ g : FullSpinGroup.Spin, IsRealLorentzSpin g → (j7FullSpinMatrix g).conjTranspose * j7HermitianH * j7FullSpinMatrix g = j7HermitianH) ∧
         j7FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ j7FullSpinMatrix FullSpinGroup.central ≠ 1 ∧
         (∀ Z : Fin 4 → ℂ, j7AntilinearDual ((j7FullSpinMatrix FullSpinGroup.central).mulVec Z) = -j7AntilinearDual Z ∧
            Matrix.vecMul (j7AntilinearDual Z) (j7FullSpinMatrix (spinConj FullSpinGroup.central)⁻¹) = -j7AntilinearDual Z)) ∧
        ((∀ v : Point, j1PointToMat (LorentzWavePair.sigma v) = (j1PointToMat v).conjTranspose) ∧
         (∀ (U₁ V₁ P₁ θ₁ : Matrix (Fin 2) (Fin 2) ℂ), (j1SpinConnBlock P₁ θ₁).conjTranspose * j7HermitianH + j7HermitianH * j1SpinConnBlock P₁.conjTranspose θ₁.conjTranspose = 0 ∧
            (j1FullSpinConn U₁ V₁ P₁ θ₁).conjTranspose * j7HermitianH + j7HermitianH * j1FullSpinConn (V₁.map (starRingEnd ℂ)) (U₁.map (starRingEnd ℂ)) P₁.conjTranspose θ₁.conjTranspose = 0) ∧
         (∀ (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ), (j1SpinConnBlock (c • θ) θ).conjTranspose * j7HermitianH + j7HermitianH * j1SpinConnBlock (star c • θ.conjTranspose) θ.conjTranspose = 0) ∧
         (∀ (U P_m θ : Matrix (Fin 2) (Fin 2) ℂ), P_m.conjTranspose = P_m → θ.conjTranspose = θ →
            (j1FullSpinConn U (U.map (starRingEnd ℂ)) P_m θ).conjTranspose * j7HermitianH + j7HermitianH * j1FullSpinConn U (U.map (starRingEnd ℂ)) P_m θ = 0) ∧
         (∀ (I : Set ℝ) (G₁ G₂ A₁ A₂ : ℝ → Matrix (Fin 4) (Fin 4) ℂ), Convex ℝ I → (0 : ℝ) ∈ I → G₁ 0 = 1 → G₂ 0 = 1 →
            (∀ t ∈ I, ∀ i j : Fin 4, HasDerivAt (fun s => G₁ s i j) (-(A₁ t * G₁ t) i j) t) → (∀ t ∈ I, ∀ i j : Fin 4, HasDerivAt (fun s => G₂ s i j) (-(A₂ t * G₂ t) i j) t) →
            (∀ t ∈ I, (A₁ t).conjTranspose * j7HermitianH + j7HermitianH * A₂ t = 0) →
            ∀ t ∈ I, (G₁ t).conjTranspose * j7HermitianH * G₂ t = j7HermitianH ∧ ∀ Z Z' : Fin 4 → ℂ, dotProduct (j7AntilinearDual ((G₁ t).mulVec Z)) ((G₂ t).mulVec Z') = dotProduct (j7AntilinearDual Z) Z') ∧
         (∀ {r : ℝ}, 0 < r → ∀ (G₁ G₂ A₁ A₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ), G₁ 0 = 1 → G₂ 0 = 1 →
            (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ i j : Fin 4, HasDerivAt (fun s => G₁ s i j) (-(A₁ t * G₁ t) i j) t) →
            (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ i j : Fin 4, HasDerivAt (fun s => G₂ s i j) (-(A₂ t * G₂ t) i j) t) →
            (∀ t ∈ Metric.ball (0 : ℂ) r, (A₁ t).conjTranspose * j7HermitianH + j7HermitianH * A₂ (star t) = 0) →
            ∀ t ∈ Metric.ball (0 : ℂ) r, (G₁ t).conjTranspose * j7HermitianH * G₂ (star t) = j7HermitianH ∧
              ∀ Z Z' : Fin 4 → ℂ, dotProduct (j7AntilinearDual ((G₁ t).mulVec Z)) ((G₂ (star t)).mulVec Z') = dotProduct (j7AntilinearDual Z) Z')) ∧
        ((∀ π : Fin 2 → ℂ, j7AntilinearDual (j1Vec4 0 π) = j1Vec4 (fun i => star (π i)) 0) ∧
         (∀ κ : Fin 2 → ℂ, j7AntilinearDual (j1Vec4 κ 0) = j1Vec4 0 (fun i => star (κ i))) ∧
         (∀ X : Matrix (Fin 2) (Fin 2) ℂ, j7PointPlaneAnn X = {W : Fin 4 → ℂ | ∀ Z ∈ j7PointPlane X, dotProduct W Z = 0} ∧
            j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X.conjTranspose ∧ (X.conjTranspose = X → j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X)) ∧
         (∀ c : ℂ, j7HermitianH⁻¹ * (j7InfinityCov c).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose = j7InfinityContra (star c) ∧
            j7InfinityCov c * j7InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ 2 * j1Pfaffian4 (j7InfinityCov c) = -2 * c) ∧
         (∀ c : ℝ, j7HermitianH⁻¹ * (j7InfinityCov (c : ℂ)).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose = j7InfinityContra (c : ℂ)) ∧
         (j7HermitianH⁻¹ * (j7InfinityCov (0 : ℂ)).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose = j7InfinityContra (0 : ℂ) ∧ j7InfinityCov (0 : ℂ) * j7InfinityContra (0 : ℂ) = 0)) ∧
        ((∀ (M : ℕ), j7JetConj M 0 = 0 ∧ j7JetConj M 1 = 1 ∧ j7JetConj M (parameter M) = parameter M ∧
            (∀ x y : JetAlgebra M, j7JetConj M (x + y) = j7JetConj M x + j7JetConj M y) ∧ (∀ x y : JetAlgebra M, j7JetConj M (x * y) = j7JetConj M x * j7JetConj M y) ∧
            (∀ x : JetAlgebra M, j7JetConj M (j7JetConj M x) = x) ∧ (∀ z : ℂ, j7JetConj M (algebraMap ℂ (JetAlgebra M) z) = algebraMap ℂ (JetAlgebra M) (star z))) ∧
         (∀ (M : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → j7JetConj M (jetTrunc M f) = jetTrunc M (fun ε => star (f (star ε)))) ∧
         (∀ (M : ℕ) (c : JetAlgebra M), j7HermitianHOver (JetAlgebra M) * j7JetMatConj M (j7InfinityCov c) * (j7HermitianHOver (JetAlgebra M)).transpose = j7InfinityContra (j7JetConj M c) ∧
            j7InfinityCov c * j7InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) (JetAlgebra M))) ∧
         (∀ (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) (JetAlgebra M)), A.det = 1 → B.det = 1 →
            let L := j7SpinFactorOver (JetAlgebra M) A B; let L_conj := j7SpinFactorOver (JetAlgebra M) (j7JetMatConj M B) (j7JetMatConj M A)
            j7JetMatConjTranspose M L * j7HermitianHOver (JetAlgebra M) * L_conj = j7HermitianHOver (JetAlgebra M)) ∧
         (∀ (M : ℕ) (P₁ θ₁ : Matrix (Fin 2) (Fin 2) (JetAlgebra M)), let I_M : JetAlgebra M := algebraMap ℂ (JetAlgebra M) Complex.I
            let Ω₁ := j1Block4 0 (I_M • θ₁) (I_M • j1Adj2 P₁) 0; let Ω₂ := j1Block4 0 (I_M • j7JetMatConjTranspose M θ₁) (I_M • j1Adj2 (j7JetMatConjTranspose M P₁)) 0
            j7JetMatConjTranspose M Ω₁ * j7HermitianHOver (JetAlgebra M) + j7HermitianHOver (JetAlgebra M) * Ω₂ = 0))) ∧
       ((∀ (Λ : ℝ) (g : MetricField), IsMarkedEinsteinGerm (Λ : ℂ) g → IsLorentzRealGerm g → CurvedLorentzRealPackage Λ g) ∧
        (∀ (Λ : ℝ) (gR : RealMetricField), IsMarkedRealLorentzEinsteinGerm Λ gR → ∃ g : MetricField, IsMarkedEinsteinGerm (Λ : ℂ) g ∧ IsLorentzRealGerm g ∧ IsComplexificationOf g gR ∧ CurvedLorentzRealPackage Λ g) ∧
        (∀ (Λ : ℝ) (g : MetricField), IsMarkedEinsteinGerm (Λ : ℂ) g → IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
           ∃ h : MetricField, IsMarkedEinsteinGerm (Λ : ℂ) h ∧ IsLorentzRealGerm h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧ CurvedLorentzRealPackage Λ h)) ∧
       (((∀ (Λ : ℂ) (ι κ : Type) (comp : OpPhysicalComparison ι κ), J6LorentzDualityNaturality Λ comp) ∧
         (∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin), IsSourceArrow Λ U a A V → IsSourceArrow (star Λ) (recordConjFreeLists U) (LorentzWavePair.sigma a) (spinConj A) (recordConjFreeLists V)) ∧
         (∀ (Λ : ℝ) (ι : Type) (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 (Λ : ℂ) O → ∀ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) g →
            (IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔ ∃ J : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J))) ∧
        (((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
             {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
             {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
             {comp : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
             {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
             {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt},
             IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
             h4HasLocalSkyModuleDataV1 O2 (comp.affHom.base 0) →
             IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs Ct →
             (∀ R : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct,
               h4GluedSliceWindowSlitMarkComparisonV1 R comp.FMod) ∧
             (h4RootSliceStandardAtV1 Ct → ∀ s : ℂ, s ≠ 1 →
               ¬ IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi
                   ⟨comp.affHom, comp.spin, comp.kOp, comp.TOp, fun i j v => opModSmul s (comp.FMod i j v)⟩ Cs Ct)) ∧
          (∀ {Λ : ℝ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι}
             {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
             {J_aff : CalibratedAffineHom ι ι} {chartSwap : ι → ι}
             {JOp : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym}
             {jMod : ι → OpModSec → OpModSec} {comp : OpPhysicalComparison ι ι}
             {rbar r : MPt → ι → H3ModQ → Prop}
             (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
             (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
             IsIndependentOperatorObjectV2 (Λ : ℂ) O → h4RootSliceStandardAtV1 C →
             IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C →
             ∀ (hAff : comp.affHom = conjCalibratedAffineHom J_aff),
               (∀ i, comp.kOp i (chartSwap i) = JOp i ∧ comp.FMod i (chartSwap i) = jMod i) →
               IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi comp Cbar
                 (congrArg (fun f : CalibratedAffineHom ι ι => f.base 0) hAff.symm ▸ C) →
               ∀ s : ℂ, s ≠ 1 →
                 ¬ IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C)) ∧
         (∃ (J_U J_cU : F1ZSym → F1ZSym) (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
            let W := g1ConeDom Set.univ
            f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧ f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
            (∀ q ∈ f1ConicSector, EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧ EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
            g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧ g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
            ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧ (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
             (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧ (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
             (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U (g5ModFormConj f))) ∧
             (∀ d c f, g1ModIsAnalytic d W f → g1ModEqOn W (j_U (g5ModFormConj (g1ModSmul c f))) (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
             (∀ (m d : ℤ) (P_sym : F1ZSym) (f : G1ModForm), f1ZIsAnalytic m f1ConicSector P_sym → g1ModIsAnalytic d W f → g1ModEqOn W (j_U (g5ModFormConj (g1Act m P_sym f))) (g1Act m (J_U (f1ZConj P_sym)) (j_U (g5ModFormConj f))))) ∧
            ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧ (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
             (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧ (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
             (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU (g5ModFormConj f))) ∧
             (∀ d c f, g1ModIsAnalytic d W f → g1ModEqOn W (j_cU (g5ModFormConj (g1ModSmul c f))) (g1ModSmul (star c) (j_cU (g5ModFormConj f)))) ∧
             (∀ (m d : ℤ) (P_sym : F1ZSym) (f : G1ModForm), f1ZIsAnalytic m f1ConicSector P_sym → g1ModIsAnalytic d W f → g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P_sym f))) (g1Act m (J_cU (f1ZConj P_sym)) (j_cU (g5ModFormConj f))))) ∧
            ∃ q ∈ f1ConicSector, Z_U (-1) q.1 q.2 ≠ 0 ∧ g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
              J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠ f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧ j_U g1ModGen 1 ![0, 0] 1 ≠ 0)))) ∧
      (((∀ P_m : Matrix (Fin 2) (Fin 2) ℂ, (i3IsPosNullMom P_m ↔ ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ i3LorentzNullMom π = P_m) ∧
           (i3IsPosNullMom P_m → i3IsUnitSphere3 (i3CelestialVec P_m) ∧ P_m = ((i3LorentzTrace P_m : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P_m) ∧
             PhysicalFrame.pointToCoordinates (i3PointOfMat P_m) = ![(i3LorentzTrace P_m : ℂ) * PhysicalFrame.halfRoot,
               ((i3LorentzTrace P_m * i3CelestialVec P_m 0 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
               ((i3LorentzTrace P_m * i3CelestialVec P_m 1 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
               ((i3LorentzTrace P_m * i3CelestialVec P_m 2 : ℝ) : ℂ) * PhysicalFrame.halfRoot])) ∧
        (∀ π π' : Fin 2 → ℂ, π ≠ 0 → (i3LorentzNullMom π' = i3LorentzNullMom π ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ π' = ζ • π)) ∧
        (∀ n : Fin 3 → ℝ, i3IsUnitSphere3 n → i3IsPosNullMom (i3MomOfCelestial n) ∧ i3LorentzTrace (i3MomOfCelestial n) = 1 ∧ i3CelestialVec (i3MomOfCelestial n) = n) ∧
        (∀ π : Fin 2 → ℂ, i3PointOfMat (i3LorentzNullMom π) ∈ LorentzWavePair.hermitianSubspace ∧ FullSpinLorentz.tensorConjugation ((fun a => star (π a)) ⊗ₜ[ℂ] π) = (fun a => star (π a)) ⊗ₜ[ℂ] π) ∧
        (∀ A : FullSpinGroup.Spin, (IsRealLorentzSpin A ↔ spinConj A = A)) ∧ IsRealLorentzSpin FullSpinGroup.central ∧
        ∀ π : Fin 2 → ℂ, π ≠ 0 → (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) = -i3TwistorCol 0 π ∧ i3LorentzNullMom (-π) = i3LorentzNullMom π) ∧
       ((∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {chartSwap : ι → ι} {rbar r : MPt → ι → H3ModQ → Prop}
           (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar), IsIndependentOperatorObjectV2 Lam O →
           let Obar := conjOpTuple O
           (∀ {J_aff : CalibratedAffineHom ι ι} {JOp : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym} {jMod : ι → OpModSec → OpModSec}
               (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
               IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C → RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp TOp TOp ZOp ZOp jMod jMod (fun _ => f1ZOne)) ∧
           (∀ {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym} {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {P_u P_u' : ι → F1ZSym}
               (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
               (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r),
               IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 → IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 →
               RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P_u →
               RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff1 JOp2 JOp1 TOp2 TOp1 ZOp2 ZOp1 jMod2 jMod1 (fun i => f1ZAdjoint 0 (P_u i)) ∧
               (RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P_u' →
                 let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2
                 ∃ W_eq : ι → Set F1PhasePt,
                   (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧ W_eq i ⊆ opCompDtgt Obar O J_rev1 i (chartSwap i) ∩ opCompDtgt Obar O J_rev2 i (chartSwap i) ∧ f1ZEqOn (W_eq i) (P_u' i) (P_u i)) ∧
                   (∀ (i : ι) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
                     AtlasInChart Obar.OY (Obar.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1' ab2' z') (chartSwap i) →
                     atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev1.Vsrc i → atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev2.Vsrc i →
                     atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev1.Vtgt (chartSwap i) → atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev2.Vtgt (chartSwap i) →
                     AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev1.Vsrc J_rev1.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
                     AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev2.Vsrc J_rev2.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
                     f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i)) t' ∈ W_eq i))) ∧
           (∀ {J_aff1 J_aff2 J_aff3 : CalibratedAffineHom ι ι} {JOp1 JOp2 JOp3 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 TOp3 : ι → ι → F1ZSym} {ZOp1 ZOp2 ZOp3 : ι → F1ZSym} {jMod1 jMod2 jMod3 : ι → OpModSec → OpModSec} {P12 P23 : ι → F1ZSym}
               (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
               (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r)
               (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff3).base 0) r),
               IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 → IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 → IsRootedOpRealStructureV1 O J_aff3 chartSwap JOp3 TOp3 ZOp3 jMod3 Cbar C3 →
               RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P12 → RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff3 JOp2 JOp3 TOp2 TOp3 ZOp2 ZOp3 jMod2 jMod3 P23 →
               RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff3 JOp1 JOp3 TOp1 TOp3 ZOp1 ZOp3 jMod1 jMod3 (fun i => f1ZProd 0 0 (P23 i) (P12 i))) ∧
           (∀ {J_aff : CalibratedAffineHom ι ι} {JOp JOp' : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym} {jMod : ι → OpModSec → OpModSec} {P_u : ι → F1ZSym}
               (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
               let J_rev := conjCalibratedAffineHom J_aff
               IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C →
               (∀ i y, y ∈ J_rev.Vtgt (chartSwap i) → AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, y)) i → atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, y)) i ∈ J_rev.Vsrc i) →
               (∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P_u i)) →
               (∀ i, f1IsSheafLocalOpMap (Obar.UOp i) (opCompDtgt Obar O J_rev i (chartSwap i)) (JOp' i) (opCompPhaseMap Obar J_rev i (chartSwap i))) →
               (∀ i V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Obar.UOp i → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt Obar O J_rev i (chartSwap i) →
                 Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) V_tgt V_src → ∀ m A, f1ZIsAnalytic m V_src A → f1ZEqOn V_tgt (JOp' i A) (g5Ad (P_u i) m (JOp i A))) →
               let TOp' : ι → ι → F1ZSym := fun i j => f1ZProd 0 0 (f1ZProd 0 0 (P_u i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P_u j)))
               let ZOp' : ι → F1ZSym := fun i => f1ZProd 0 0 (f1ZProd 0 0 (P_u (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P_u i)))) (ZOp i)
               let jMod' : ι → OpModSec → OpModSec := fun i v => O.modAct 0 (chartSwap i) (P_u i) (jMod i v)
               IsRootedOpRealStructureV1 O J_aff chartSwap JOp' TOp' ZOp' jMod' Cbar C ∧
               (∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (ZOp' i)) ∧
               (∀ i j, g5IsNormalizedUnitary (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp' i j)) ∧
               RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' P_u ∧
               (∀ (R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => JOp' i) Cbar C),
                 R.P.j = chartSwap R.P.i → (h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i) ↔ h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod' i))) ∧
               (∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (hL : OpModDomLiftsInto O 0 (chartSwap i) U W) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W) (w : H1SymbolSection W),
                 ∃ hw' : opModIsAnalytic 0 W (O.modAct 0 (chartSwap i) (P_u i) w.val),
                   (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := chartSwap i) (p := p)) ⟨U, W, hL, hp, ⟨O.modAct 0 (chartSwap i) (P_u i) w.val, hw'⟩⟩ : H1RootGermV1 O 0 (chartSwap i) p) = Quot.mk _ ⟨U, W, hL, hp, w⟩ ∧
                   opModPrincipal 0 (O.modAct 0 (chartSwap i) (P_u i) w.val) p.1 p.2 = opModPrincipal 0 w.val p.1 p.2))) ∧
        (∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
           {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {chartSwap : ι → ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym} {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {c1 c2 : OpPhysicalComparison ι ι} {rbar r : MPt → ι → H3ModQ → Prop}
           (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
           (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c1.affHom.base 0) r) (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c2.affHom.base 0) r),
           IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam (conjOpTuple O) → h4HasLocalSkyModuleDataV1 O (c1.affHom.base 0) → h4RootSliceStandardAtV1 C1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ C1 = C2) →
           c1.affHom = conjCalibratedAffineHom J_aff1 → c2.affHom = conjCalibratedAffineHom J_aff2 → c1.spin = c2.spin →
           (∀ i, c1.kOp i (chartSwap i) = JOp1 i ∧ c2.kOp i (chartSwap i) = JOp2 i ∧ c1.FMod i (chartSwap i) = jMod1 i ∧ c2.FMod i (chartSwap i) = jMod2 i) →
           (∀ i j, c1.TOp i j (chartSwap i) (chartSwap j) = TOp1 i j ∧ c2.TOp i j (chartSwap i) (chartSwap j) = TOp2 i j) →
           IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c1 Cbar C1 → IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c2 Cbar C2 →
           (∀ h1 : c1.affHom.base 0 = (conjCalibratedAffineHom J_aff1).base 0, IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar (h1 ▸ C1)) →
           (∀ h2 : c2.affHom.base 0 = (conjCalibratedAffineHom J_aff2).base 0, IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar (h2 ▸ C2)) →
           (RootedOpRealEquivV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 ↔ CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff1 J_aff2)) ∧
        (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ},
           IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J1 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J2 →
           (∀ {c1 c2 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
               (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs) (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt) (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
               h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
               IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
               (IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → OpPhysicalHomEquivV2 O1 O2 c1 c2 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2) ∧
               (IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2 →
                 (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
           (∀ {rhoB : ℝ} {EB : Point → Matrix Index Index ℂ} {phiB psiB : Point → Point} {c cA cB : OpPhysicalComparison ι κ} {rbar : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
               (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar) (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt) (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cB.affHom.base 0) rt),
               IsIndependentOperatorObjectV2 Lam (conjOpTuple O1) → h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0) → h4RootSliceStandardAtV1 CtA → (∀ h0 : cA.affHom.base 0 = cB.affHom.base 0, h0 ▸ CtA = CtB) →
               IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rhoB EB phiB psiB c.affHom c.spin →
               cA.affHom = h4CompAffHom (opToCalibratedAffine O1) (conjCalibratedAffineHom J1) c.affHom → cA.spin = c.spin →
               cB.affHom = h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2)) (conjCalibratedAffineHom c.affHom) (conjCalibratedAffineHom J2) → cB.spin = spinConj c.spin →
               IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cA Cbar1 CtA → IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cB Cbar1 CtB →
               (OpPhysicalHomEquivV2 (conjOpTuple O1) O2 cA cB ↔ IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c)))) ∧
       ((∃ (O_flat : IndependentOperatorTuple P1P1Chart) (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart) (JOp : P1P1Chart → F1ZSym → F1ZSym) (TOp : P1P1Chart → P1P1Chart → F1ZSym) (ZOp : P1P1Chart → F1ZSym) (jMod : P1P1Chart → OpModSec → OpModSec) (comp_flat : OpPhysicalComparison P1P1Chart P1P1Chart),
           let Obar := conjOpTuple O_flat; let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
           let keep : MPt → P1P1Chart → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i
           let keepBar : MPt → P1P1Chart → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Obar.modDom 0 i
           ∃ (Cbar_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => Obar) (fun _ => (0 : MPt)) keepBar)
             (C_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => O_flat) (fun _ => (conjCalibratedAffineHom J_aff).base 0) keep),
             (conjCalibratedAffineHom J_aff).base 0 = 0 ∧ IsIndependentOperatorObjectV2 0 O_flat ∧ IsIndependentOperatorObjectV2 0 Obar ∧
             h4RootSliceStandardAtV1 Cbar_flat ∧ h4RootSliceStandardAtV1 C_flat ∧
             (∀ a : P1P1Chart, Cbar_flat.index a = a ∧ C_flat.index a = a ∧ Cbar_flat.X a = Set.univ ∧ C_flat.X a = Set.univ ∧ Cbar_flat.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_flat.V a}) ∧
             Cbar_flat.flat 0 ((false, false), false) f1CalibratedConePt = Obar.coneFrame 0 ∧ C_flat.flat 0 ((false, false), false) f1CalibratedConePt = O_flat.coneFrame 0 ∧
             (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar_flat.flat 0 I z = star (C_flat.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
             (∀ (a : P1P1Chart) (q : H3ModQ), (Cbar_flat.line a).frame.line (0, q) 1 = star ((C_flat.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
             (∀ (a : P1P1Chart) (s : MPt) (v : OpModSec), Cbar_flat.standard a s v = opModSecConj (C_flat.standard a 0 (opModSecConj v))) ∧
             IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp jMod Cbar_flat C_flat ∧
             comp_flat.affHom = conjCalibratedAffineHom J_aff ∧ comp_flat.spin = 1 ∧
             (∀ i, comp_flat.kOp i (chartSwap i) = JOp i ∧ comp_flat.FMod i (chartSwap i) = jMod i) ∧
             (∀ i j, comp_flat.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
             (∀ h_eq : comp_flat.affHom.base 0 = (conjCalibratedAffineHom J_aff).base 0, IsRootedOpPhysicalComparisonV1 Obar O_flat 1 (fun _ => 1) id id comp_flat Cbar_flat (h_eq.symm ▸ C_flat)) ∧
             (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar_flat C_flat)) ∧
        (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}, IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)) ∧
         (∀ {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
             {J_aff : CalibratedAffineHom ι ι} {r0 : MPt → ι → H3ModQ → Prop}
             (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
             IsIndependentOperatorObjectV2 (Λ : ℂ) O →
             IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
             h4RootSliceStandardAtV1 C0 →
             (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
               P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) →
             ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
               (chartSwap : Fin n → Fin n)
               (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
               (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
               (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
               (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
               (comp_R : OpPhysicalComparison (Fin n) (Fin n))
               (γ : Type) (fγ : Fintype γ),
               letI := fγ
               let Rbar := conjOpTuple R
               let keep : MPt → Fin n → H3ModQ → Prop :=
                 fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
               let keepBar : MPt → Fin n → H3ModQ → Prop :=
                 fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
               ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar)
                   (fun _ => (0 : MPt)) keepBar)
                 (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
                   (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep)
                 (old : γ → α),
                 (∀ a : γ, (0 : MPt) ∈ C0.X (old a)) ∧
                 (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
                 IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧
                 IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
                 IsOpFiniteRefinementV2 O R ref ∧
                 (∀ i, chartSwap (chartSwap i) = i) ∧
                 h_to.base = id ∧ h_from.base = id ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
                 IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
                 CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
                   (h4CompAffHom (opToCalibratedAffine R) h_to h_from)
                   (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
                 CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R)
                   (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
                   (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
                 IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
                 CalibratedAffineComparisonGermEq (opToCalibratedAffine R)
                   (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
                   (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
                     (h4CompAffHom (opToCalibratedAffine O) h_from J_aff)
                     (conjCalibratedAffineHom h_to)) ∧
                 h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
                 (∀ a : γ, Cbar.index a = C.index a ∧ C0.index (old a) = ref (C.index a) ∧
                   Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
                   Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
                 h4SameOriginalRootSliceV1 C0 C old ∧
                 (∀ (a : γ) (s : MPt) (q : H3ModQ),
                   (C.line a).frame.line (s, q) = (C0.line (old a)).frame.line (0, q)) ∧
                 (∃ lam : ℂ, lam ≠ 0 ∧ ∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt),
                   C.flat s I z = lam * C0.flat 0 I z) ∧
                 (C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
                   ∀ (s : MPt), C.flat s = C0.flat 0) ∧
                 Cbar.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧
                 C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
                 (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
                   Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
                 (∀ (a : γ) (q : H3ModQ),
                   (Cbar.line a).frame.line (0, q) 1 =
                     star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
                 (∀ (a : γ) (s : MPt) (v : OpModSec),
                   Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
                 (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
                   (hp : p ∈ h1SymbolCone (Cbar.V a))
                   (v : H1RootGermRepV1 Rbar 0 (Cbar.index a) p),
                   v.W ⊆ h1SymbolCone (Cbar.V a) →
                   h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
                     star ((C.line a).frame.line
                       (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
                       opModPrincipal 0 (C.standard a 0 (opModSecConj v.rep.val))
                         (conjAngular p.1) (star p.2))) ∧
                 IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
                 comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧
                 comp_R.spin = 1 ∧
                 (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
                 (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
                 (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
                   IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R
                     Cbar (h_eq.symm ▸ C)) ∧
                 (∀ s : ℂ, s ≠ 1 →
                   ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp
                     (fun i v => opModSmul s (jMod i v)) Cbar C)) ∧
         (∀ {k : ℕ} {ι V E U C α β : Type}
             [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
             {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
             {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
             {sites : Set (H1PassivePointV1 k)}
             (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites)
             (p : H1PassiveParameterV1 k) (Λ_r : ℝ),
             p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
             L p.1 p.2 = (Λ_r : ℂ) →
             (∀ J_p : CalibratedAffineHom ι ι,
               IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p →
               ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
                 (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι)
                 (chartSwap_p : Fin n → Fin n)
                 (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι)
                 (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
                 (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym)
                 (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec)
                 (comp_p : OpPhysicalComparison (Fin n) (Fin n))
                 (γ : Type) (fγ : Fintype γ),
                 letI := fγ
                 let RpBar := conjOpTuple R_p
                 let keepP : MPt → Fin n → H3ModQ → Prop :=
                   fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c
                 let keepPBar : MPt → Fin n → H3ModQ → Prop :=
                   fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ RpBar.modDom 0 c
                 ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => RpBar)
                     (fun _ => (0 : MPt)) keepPBar)
                   (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R_p)
                     (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) keepP)
                   (old_p : γ → α),
                   h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
                   (conjCalibratedAffineHom J_aff_p).base 0 = 0 ∧
                   IsIndependentOperatorObjectV2 (Λ_r : ℂ) R_p ∧
                   IsIndependentOperatorObjectV2 (Λ_r : ℂ) RpBar ∧
                   IsOpFiniteRefinementV2 (O p.1 p.2) R_p ref_p ∧
                   (∀ i, chartSwap_p (chartSwap_p i) = i) ∧
                   h_to_p.base = id ∧ h_from_p.base = id ∧
                   IsCalibratedAffineComparison (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine R_p) h_to_p ∧
                   IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O p.1 p.2)) h_from_p ∧
                   CalibratedAffineComparisonGermEq (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine (O p.1 p.2))
                     (h4CompAffHom (opToCalibratedAffine R_p) h_to_p h_from_p)
                     (idCalibratedAffineHom (opToCalibratedAffine (O p.1 p.2))) ∧
                   CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (opToCalibratedAffine R_p)
                     (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p h_to_p)
                     (idCalibratedAffineHom (opToCalibratedAffine R_p)) ∧
                   IsCalibratedAffineRealityInvolution (opToCalibratedAffine R_p) J_aff_p ∧
                   CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p)
                     (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
                     (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
                       (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p J_p)
                       (conjCalibratedAffineHom h_to_p)) ∧
                   (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧
                     (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
                   h4RootSliceStandardAtV1 Cbar_p ∧ h4RootSliceStandardAtV1 C_p ∧
                   (∀ c : γ, Cbar_p.index c = C_p.index c ∧ K_ep.atlas.index (old_p c) = ref_p (C_p.index c) ∧
                     Cbar_p.X c = Set.univ ∧ C_p.X c = Set.univ ∧
                     Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_p.V c}) ∧
                   h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
                   (∀ (c : γ) (s : MPt) (q : H3ModQ),
                     (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
                   (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
                   Cbar_p.flat 0 ((false, false), false) f1CalibratedConePt = RpBar.coneFrame 0 ∧
                   C_p.flat 0 ((false, false), false) f1CalibratedConePt = R_p.coneFrame 0 ∧
                   (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
                     Cbar_p.flat 0 I z = star (C_p.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
                   (∀ (c : γ) (q : H3ModQ),
                     (Cbar_p.line c).frame.line (0, q) 1 =
                       star ((C_p.line c).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
                   (∀ (c : γ) (s : MPt) (v : OpModSec),
                     Cbar_p.standard c s v = opModSecConj (C_p.standard c 0 (opModSecConj v))) ∧
                   (∀ (c : γ) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
                     (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
                     (v : H1RootGermRepV1 RpBar 0 (Cbar_p.index c) pt),
                     v.W ⊆ h1SymbolCone (Cbar_p.V c) →
                     h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
                       star ((C_p.line c).frame.line
                         (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                         opModPrincipal 0 (C_p.standard c 0 (opModSecConj v.rep.val))
                           (conjAngular pt.1) (star pt.2))) ∧
                   IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p jMod_p Cbar_p C_p ∧
                   comp_p.affHom = conjCalibratedAffineHom J_aff_p ∧ comp_p.spin = 1 ∧
                   (∀ i, comp_p.kOp i (chartSwap_p i) = JOp_p i ∧ comp_p.FMod i (chartSwap_p i) = jMod_p i) ∧
                   (∀ i j, comp_p.TOp i j (chartSwap_p i) (chartSwap_p j) = TOp_p i j) ∧
                   (∀ h_eq : comp_p.affHom.base 0 = (conjCalibratedAffineHom J_aff_p).base 0,
                     IsRootedOpPhysicalComparisonV1 RpBar R_p 1 (fun _ => 1) id id comp_p
                       Cbar_p (h_eq.symm ▸ C_p)) ∧
                   (∀ s : ℂ, s ≠ 1 →
                     ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p
                       (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p)) ∧
             (∀ g : MetricField,
               CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
               IsLorentzRealRecordPair (Λ_r : ℂ)
                 (germPlusRecord (Λ_r : ℂ) g) (germMinusRecord (Λ_r : ℂ) g) →
               ∃ J_p : CalibratedAffineHom ι ι,
                 IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p))) ∧
       -- Simultaneous Lorentz source-to-curved-duality & operator-real-structure lift on (P, pick)
       (∀ (Λ : ℝ) (a : OriginalInputRep) (ha : IsOriginalInput a),
          IsLorentzRealRecordPair (Λ : ℂ) (generationPlus a) (generationMinus a) →
          let a₀ := singleGenerationInput (Λ : ℂ) a; let ha₀ := sameRootedSingleInput (Λ : ℂ) a ha
          ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
            let out := pick.operator a₀ ha₀ u v 0 h0
            IsIndependentOperatorObjectV2 (Λ : ℂ) out.tuple ∧
            ∃ (g g_read h : MetricField) (J_aff : CalibratedAffineHom (Fin out.n) (Fin out.n)),
              CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm (Λ : ℂ) g ∧
              IsMarkedEinsteinGerm (Λ : ℂ) h ∧ IsLorentzRealGerm h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
              g =ᶠ[𝓝 (0 : Point)] g_read ∧ J6SourceSideAlphaComparison (Λ : ℂ) out.tuple (fun _ => (0 : MPt)) out.root g_read h ∧
              CurvedLorentzRealPackage Λ h ∧ IsCalibratedAffineRealityInvolution (opToCalibratedAffine out.tuple) J_aff ∧
              ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → Fin out.n) (chartSwap : Fin n → Fin n)
                (h_to : CalibratedAffineHom (Fin out.n) (Fin n)) (h_from : CalibratedAffineHom (Fin n) (Fin out.n)) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
                (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
                (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ), letI := fγ
                let Rbar := conjOpTuple R; let keep : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c; let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 c
                ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
                  (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep) (old : γ → Fin out.n),
                  (∀ c : γ, (0 : MPt) ∈ out.root.X (old c)) ∧ (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
                  IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
                  IsOpFiniteRefinementV2 out.tuple R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧ h_to.base = id ∧ h_from.base = id ∧
                  IsCalibratedAffineComparison (opToCalibratedAffine out.tuple) (opToCalibratedAffine R) h_to ∧ IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine out.tuple) h_from ∧
                  CalibratedAffineComparisonGermEq (opToCalibratedAffine out.tuple) (opToCalibratedAffine out.tuple) (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom (opToCalibratedAffine out.tuple)) ∧
                  CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom (opToCalibratedAffine out.tuple) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
                  IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
                  CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
                    (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine out.tuple)) (h4CompAffHom (opToCalibratedAffine out.tuple) h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
                  h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
                  (∀ c : γ, Cbar.index c = C.index c ∧ out.root.index (old c) = ref (C.index c) ∧ Cbar.X c = Set.univ ∧ C.X c = Set.univ ∧ Cbar.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V c}) ∧
                  h4SameOriginalRootSliceV1 out.root C old ∧
                  (∀ (c : γ) (s : MPt) (q : H3ModQ), (C.line c).frame.line (s, q) = (out.root.line (old c)).frame.line (0, q)) ∧
                  (∀ (s : MPt), C.flat s = out.root.flat 0) ∧
                  Cbar.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧ C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
                  (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
                  (∀ (c : γ) (q : H3ModQ), (Cbar.line c).frame.line (0, q) 1 = star ((C.line c).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
                  (∀ (c : γ) (s : MPt) (v : OpModSec), Cbar.standard c s v = opModSecConj (C.standard c 0 (opModSecConj v))) ∧
                  (∀ (c : γ) (s : MPt) (hs : s ∈ Cbar.X c) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (Cbar.V c))
                    (v : H1RootGermRepV1 Rbar 0 (Cbar.index c) p), v.W ⊆ h1SymbolCone (Cbar.V c) →
                    h1GermAngularReadV1 (Cbar.line c) s hs p hp (Quot.mk _ v) =
                      star ((C.line c).frame.line (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
                        opModPrincipal 0 (C.standard c 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2))) ∧
                  IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
                  comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
                  (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
                  (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
                  (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0, IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
                  (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C)))) ∧
     -- (5c) Bounded holomorphic families, complete holomorphic curvature records, fiberwise simultaneous
     --      output diagrams, & prescribed-root sheaf lift to fibre counits on (P, pick)
     ((∀ {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
         (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C) (L : GenerationParam k → ℂ → ℂ)
         (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) (sites : Set (H1PassivePointV1 k)) (R : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites),
         let B := R.param; let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad; let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
         let Λ := fun s : H1PassiveParameterV1 k => L s.1 s.2; let Qh := h1CanonicalHomogeneousSkyV1 O
         ∃ P_open : Set (H1PassivePointV1 k), IsOpen P_open ∧ R.base.pointCore ⊆ P_open ∧ P_open ⊆ R.skyParent ∧ H1RelativeContactSkyCoordinatesV1 B P_open Cf Qh ∧
           ∃ (Ω : Set (H1PassiveParameterV1 k)) (r : ℝ) (G : H1PassiveParameterV1 k × MPt → Matrix Index Index ℂ) (Cbd R₀ : ℝ),
             let Up := fun t : H1PassiveParameterV1 k => germPlusRecord (Λ t) (fun x => G (t, x)); let Um := fun t : H1PassiveParameterV1 k => germMinusRecord (Λ t) (fun x => G (t, x))
             IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball (0 : MPt) r ⊆ P_open ∧
             (∀ j l, AnalyticOnNhd ℂ (fun p => G p j l) (Ω ×ˢ Metric.ball (0 : MPt) r)) ∧ (∀ p ∈ Ω ×ˢ Metric.ball (0 : MPt) r, (G p).det ≠ 0 ∧ ∀ j l, G p j l = G p l j) ∧ AnalyticOnNhd ℂ Λ Ω ∧
             (∀ s ∈ Ω, G (s, 0) = FixedTangent.metric ∧ CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧ IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧ ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g → (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g) ∧
             0 < Cbd ∧ 0 < R₀ ∧ (∀ t ∈ Ω, ∀ n : ℕ, residueEvNormPlus n (Up t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧ residueEvNormMinus n (Um t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
             (∀ n a' j : ℕ, AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a' j) Ω ∧ AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a' j) Ω) ∧
             (∀ (m : ℕ) (e : (Fin m → ℂ) ≃L[ℂ] H1PassiveParameterV1 k), let T := e ⁻¹' Ω
               IsResidueHoloPlusFamily m T (fun t => Up (e t)) ∧ IsResidueHoloMinusFamily m T (fun t => Um (e t)) ∧
               ∃ δ ρ : ℝ, IsCechBoundedFamily m T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧ IsCechBoundedFamily m T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
                 ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p) (residueEncoderPlus (Up (e t)) p) ∧ HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p) (residueEncoderMinus (Um (e t)) p)) ∧
             ∀ u ∈ K, (u, (0 : MPt)) ∈ R.base.pointCore ∧ IsIndependentOperatorObjectV2 (Λ u) (O u.1 u.2) ∧ normalProlongationLambda (fun x => G (u, x)) (fun _ => 1) 0 = Λ u ∧
               (∃ g_diag : MetricField, J6SimultaneousOutputDiagram (Λ u) (O u.1 u.2) g_diag ∧ (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g_diag) ∧
               ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0, h4EndpointKeepsRootAtlasV1 R.base.rootAtlas (u, 0) K_ep ∧
                 let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O u.1 u.2) (fun _ => 0) :=
                   { index := K_ep.atlas.index, X := K_ep.atlas.X, V := K_ep.atlas.V, open_base := K_ep.atlas.open_base, open_angle := K_ep.atlas.open_angle, standard := K_ep.atlas.standard, line := K_ep.atlas.line, lift := K_ep.atlas.lift, flat := K_ep.atlas.flat, flat_iso := K_ep.atlas.flat_iso, square := K_ep.atlas.square, angular := K_ep.atlas.angular }
                 HasSameRootedIndependentCounitAt P pick (Λ u) (O u.1 u.2) (fun _ => 0) R_old ∧
                 ∀ g : MetricField, CalibratedAffineRecovers (Cf u) g → (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g ∧ germPlusRecord (Λ u) g = Up u ∧ germMinusRecord (Λ u) g = Um u ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ u) ∧
      (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] {P_site : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt} {K : ι → Set (B × H3ModQ)}
         (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P_site O x K),
         ∃ (anchor : ∀ (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 → H1RootGermV1 (O s) (x s) i p ≃ H1RootGermV1 (O s) (x s) i (p.1, 1)) (α : Type) (finite : Fintype α), letI := finite
           ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i)) (rootCore : α → Set (B × H3ModQ)) (localGenerator : α → B → OpModSec),
             (∀ s i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 (O s) (x s) i p), ∃ h : (p.1, (1 : ℂ)) ∈ v.W, anchor s i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
             (∀ c, A.X c ⊆ P_site) ∧ (∀ c, IsCompact (rootCore c)) ∧ (∀ c, rootCore c ⊆ K (A.index c) ∩ (A.X c ×ˢ A.V c)) ∧ (∀ i p, p ∈ K i → ∃ c, A.index c = i ∧ p ∈ rootCore c) ∧
             (∀ c s, s ∈ A.X c → ∃ (q : ℂ × ℂ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
               H1ChosenStraighteningV1 (O s) (x s) (A.index c) q (A.V c) rZ rTheta phase straight (A.standard c s) inv) ∧
             (∀ c s, s ∈ A.X c → opModIsAnalytic 0 (h1SymbolCone (A.V c)) (localGenerator c s)) ∧
             (∀ c, h4JointModuleFamilyV1 (A.X c) (A.V c) 0 (fun s => A.standard c s (localGenerator c s))) ∧
             (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c, opModPrincipal 0 (A.standard c s (localGenerator c s)) (q 0, q 1) 1 ≠ 0) ∧
             (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c, χ.symbol s (A.index c) (q 0, q 1) (localGenerator c s) = 1) ∧
             (∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ c p, p ∈ rootCore c → let C := (A.line c).frame; lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧ lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧ lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi) ∧
             g4IsRelConeLocalSystemIso P_site (fun s => (O s).coneLocSys (x s)) g4TrivialRelConeLocalSystem A.flat ∧ (∀ s ∈ P_site, A.flat s ((false, false), false) f1CalibratedConePt = (O s).coneFrame (x s)) ∧
             (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermV1 (O s) (x s) (A.index c) p),
               h1GermAngularReadV1 (A.line c) s hs p hp v = h1GermAngularReadV1 (A.line c) s hs (p.1, 1) ⟨hp.1, one_ne_zero⟩ (anchor s (A.index c) p hp.2 v)) ∧
             (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
               h1GermAngularReadV1 (A.line c) s hs p hp (Quot.mk _ v) = χ.symbol s (A.index c) p.1 v.rep.val ∧
               (A.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) = (χ.square s (A.index c) (h1ProjectiveAngleV1 p) : ℂ) ∧
               (A.line c).frame.baseFrame s = (O s).baseCanonFactor χ.baseChart (A.index c) (x s) * (χ.baseCoordinate s : ℂ)) ∧
             (∀ c s (hs : s ∈ A.X c) (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = (O s).modPatch (A.index c) → z ∈ f1SkyConeSlitDom I →
               let p := h1RootOpMarkV1 I z
               ∀ (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
                 h1GermSlitReadV1 (A.line c) s hs (A.flat s) I z hp (Quot.mk _ v) = χ.symbol s (A.index c) p.1 v.rep.val * h1ProjectiveFlatReadV1 (A.flat s) I z) ∧
             ∀ (s₀ : B) (Λ : ℂ), s₀ ∈ P_site → x s₀ = 0 → IsIndependentOperatorObjectV2 Λ (O s₀) →
               (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i : ι, let τ := (O s₀).modPatch i; (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧ let w := p1p1Coord (a, b) τ q; (s₀, (![w.1, w.2] : H3ModQ)) ∈ K i) →
               ∃ R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O s₀) (fun _ => (0 : MPt)),
                 (∀ c, R_old.index c = A.index c) ∧ (∀ c, (0 : MPt) ∈ R_old.X c ↔ s₀ ∈ A.X c) ∧ (∀ c, R_old.V c = A.V c) ∧ (∀ c, R_old.standard c 0 = A.standard c s₀) ∧
                 (∀ c q, (R_old.line c).frame.line (0, q) = (A.line c).frame.line (s₀, q)) ∧ (∀ c q, (R_old.line c).frame.relativeSquare (0, q) = (A.line c).frame.relativeSquare (s₀, q)) ∧
                 (∀ c, (R_old.line c).frame.baseFrame 0 = (A.line c).frame.baseFrame s₀) ∧ R_old.flat 0 = A.flat s₀ ∧
                 SameSourceOldStraightening R_old ∧ SameSourceOldAngularCover R_old ∧
                 R_old.flat 0 ((false, false), false) f1CalibratedConePt = (O s₀).coneFrame 0 ∧ HasSameRootedIndependentCounitAt P pick Λ (O s₀) (fun _ => 0) R_old)))

end ProjectiveTwistorEinsteinGerms.Cards

end
