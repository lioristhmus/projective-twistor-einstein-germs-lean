module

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
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

/-!
# Theorem 9.10 Main Correspondence (`T_9_10_main_correspondence_v1`)

Pure statement card (imports ONLY 20 registered `D_*` cards; zero `T_*`, `C_*`, or `S_*` imports;
zero division by `Λ`; strictly rooted predicates throughout) assembling all closed pillars of
Theorem 9.10 of fixed manuscript v1.1 (the v1.1 manuscript,
L1968–1977) with the following scope for Theorem H.4:

- **Part I — Unified Single-`(P, pick)` Correspondence (Theorems 2.4, 6.3, H.5/D.9, H.1, and 9.10):**
  ONE single fixed admissible presentation `P : GenerationPresentation` and ONE single rooted
  source selection `pick : SameRootedSourceSelection P` simultaneously carry:
  1. Complete Theorem 2.4 four-pillar correspondence on `P` (`HasSinglePRoundTrip P`, ordinary
     counits/cross-inverses, physical spin-isometry arrows, chiral/real/conditioned families,
     coupled reality) and Theorem 6.3 convergent stored representatives + Eq. (37) bracket filtration;
  2. H.5 trial clock preservation and D.9 executed finite trial laws bound directly onto every
     non-circular §5 execution transcript `(a, E)` of that exact same `P`;
  3. Theorem 9.10 original-side rooted units (all families and all single inputs including `Λ = 0`),
     arbitrary & retained-fibre rooted counits, and fixed-sky geometric-root calibrated counit;
  4. H.1 relative bounded independent operator family bridge + retained-fibre counit identification,
     and H.1 family prescribed root-sheaf calibration lift (no pre-cooked `rootAtlas`) + fibre counit;
  5. Explicit `Λ = 0`, pure self-dual, pure anti-self-dual, mixed all-Weyl (Petrov), and flat
     Minkowski double-chiral realization via `pick.operator`, PLUS direct `𝔠`-fixed Lorentz-real
     source-to-`IsRootedOpRealStructureV1` global existence lift on that same `(P, pick)`.
- **Part II — Appendix H.3 (Fixed & Moving Three Edges + Finite Jets) and Appendix D.1
  (5-Clause Complete 4D Family + Nonreduced Artin Sky Constancy):**
  6. Fixed-algebroid shared normalized three-edge operator/module associativity (`root^2 = det J`,
     semilinearity, two-sided inverses, exact `τ 0 1 (τ 1 2 f) = C · (τ 0 2 f)`);
  7. Family-parameterized moving three-edge operator & normalized module comparisons, nontrivial
     initial associator `C = V C_0`, `T_f_8` uniqueness, retained-compact open-neighborhood cover,
     uniform Gevrey-1 bounds, and all complex (`h5JetEq`) & real (`iteratedFDeriv ℝ`) finite jets;
  8. D.1 5-clause passive-base complete 4D support family descent, total-to-relative straightening,
     contact normal sequence, total normal cohomology (`h⁰ = 4 + d, H¹ = 0`) & Segre ranks, and
     joint 4-grid local classifying-map uniqueness;
  9. D.1 nonreduced Artin sky global-section constancy (`A ≃+* Γ(Q_A, 𝒪_{Q_A})`) and functorial
     passive-coordinate descent commuting with every base change `reduce : A' →ₐ[ℂ] A`.
- **Part III — Appendix H.4 Rooted Physical Comparisons & Coupled Lorentz Real Structures
  (Complete: Cards `1D1b`, `1D2a`, `1D2b`, `2B`, `2C`):**
  10. Unconditional unrefined rooted faithfulness (`OpPhysicalHomEquivV2 ↔ CalibratedAffinePhysicalArrowGermEq`),
      sky-covering counit uniqueness `W_eq`, `refl`/`symm`/`trans`, and slit-mark invariance;
  11. Rooted literal composition on finite refinements, associativity & left/right unit laws up to
      `OpPhysicalHomEquivV2` (arbitrary full spins & moving target basepoints), and saturated rooted
      identity distinguishing `1` from `FullSpinGroup.central = (-1, -1)`;
  12. Rooted real-structure equivalence (`refl`/`symm`/`trans`, `P`-uniqueness, gauge-change
      invariance), rooted real faithfulness, real-compatible full-spin Hom equivalence & moving-point
      Real-diagram lifting, `IsRealLorentzSpin` subgroup, and constructive ruling-swapping Lorentz witness;
  13. `O_flat` (`Λ = 0`) inhabitation of full `IsRootedOpRealStructureV1`, conjugation functor,
      unconditional global existence lift for all `Λ : ℝ` (rooted `(O, C0)`, zero-`C0`, and fully
      linked `IsLorentzRealRecordPair` corollary), global transport & gauge-uniqueness, moving-point
      real-compatible composition retaining central Spin `(-1, -1)`, and fiberwise passive-base /
      `H1BoundedIndependentFamilyRelativeV1` lifts (transparently noting fiberwise fixed-slice scope);
  14. Card `1D2b`: nested finite-refinement restriction compatibility & cross-refinement descent,
      unconditional moving full-spin arrow lift & explicit `Equiv` bijection `QRootedOpRef ≃ QCalAff`
      separating central Spin `(-1, -1)` in both quotients, quotient composition naturality,
      universal metric-free direct quantizer `Q(C)`, universal fixed-mark rooted physical counit,
      and constructive precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix TensorProduct Classical

/-- Unified unconditional Theorem 9.10 main correspondence combining all closed pillars of
Theorem 2.4, Theorem 6.3, Appendices D.1, H.1, H.3, H.4 (1D1b, 1D2a, 1D2b, 2B, 2C),
H.5/D.9, and Section 9.10 on ONE single `(P, pick)` across all `Λ : ℂ` (including `Λ = 0`) and all
algebraic Weyl types. -/
def T_9_10_main_correspondence_v1 : Prop :=
  -- ==============================================================================================
  -- PART I: UNIFIED SINGLE-`(P, pick)` CORRESPONDENCE (Thms 2.4, 6.3, H.5/D.9, H.1, and 9.10)
  -- ==============================================================================================
  (∀ (U : Set P9Pt), IsOpen U → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∀ f g : P9Pt → ℂ, f ∈ k5Ideal U a → g ∈ k5Ideal U b → p9Bracket f g ∈ k5Ideal U (a + b - 1)) ∧
  (∃ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
    -- (I.1) Complete Theorem 2.4 four-pillar correspondence + Theorem 6.3 convergent representatives
    --       and Proposition 5.9 finite-prefix determination on this exact same `P`.
    IsP59RepairPresentation P ∧
    HasSinglePRoundTrip P ∧
    HasRayRecordClassification ∧
    HasProp81ContactAffineComparisons ∧
    HasProp73OrdinaryRegistration ∧
    HasThm74OrdinaryCounitsAndCrossInverses P ∧
    HasThm83RayAffinePhysicalHom ∧
    HasThm83OrdinaryPhysicalArrowsAndCalibration P ∧
    HasThm82ChiralLimitsCore ∧
    HasThm82CurvedChiralCotangentAtlas ∧
    HasSinglePChiralAxisFamilyAlignment P ∧
    HasSinglePConditionedDiagramCommonDomain P ∧
    HasSinglePLorentzRealFamilyCommonDomain P ∧
    HasProp84RealSpinArrows ∧
    HasProp84RayAffineReality ∧
    HasProp84OrdinaryCoupledReality P ∧
    -- (I.2) H.5 trial clock preservation & D.9 executed finite trial bound directly onto `P`.
    ((∀ {N : ℕ} (trial : GenerationStage (N + 1)) (T_read : SourceStageReadout) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
        h5TrialPointMap (strictTrialRebundle trial T_read).lift ε i j = ft4PolyTransition trial.point ε i j ∧
        finiteSourceOpticalMatrix (strictTrialRebundle trial T_read).lift ε i j z =
          !![1, 0; 0, strictContactMultiplier trial ε i j z] * T_read.lift.fundamental ε i (T_read.lift.hitTime ε i j z) z) ∧
     (∀ (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
        finiteSourceState L ε i z 0 ≠ 0 → finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0 →
        pI1TrialDefect (h5TrialPointMap L ε i j) (h5TrialState L ε j) (h5TrialState L ε i)
          (finiteSourceOpticalMatrix L ε i j) z = finiteSourceOpticalDefect L ε i j z) ∧
     (∀ {N : ℕ} {P₀ : GenerationPresentation} {trial : GenerationStage (N + 1)} {T_read : SourceStageReadout}
        {r_pt r_dir ρ₀ R : ℝ} {d : ℂ → MPt → ℂ},
        HasSec5StageTrialTheorem55Hyp P₀ trial T_read r_pt r_dir ρ₀ R d →
        ∀ m, h5D9Cochain trial T_read R m = trialActualDefectCochain N (strictTrialRebundle trial T_read) m) ∧
     (∀ {k : ℕ} (a : GenerationInput k) (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
        p ∈ a.base → HasFixedRuleSec5Transcript P a E → HasNonCircularSec5TrialStageAt P a E N p →
        HasH5D9ExecutedStage P a E N p ∧ HasH5ExecutedClockPreservationAt P a E N p)) ∧
    -- (I.3) Theorem 9.10 single-`(P, pick)` rooted source/operator units, arbitrary & retained
    --       rooted counits, and fixed-sky geometric-root calibrated counit (all `Λ : ℂ` incl. `0`).
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a), HasSameRootedOriginalUnit P pick a ha) ∧
    (∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a),
      HasSameRootedOriginalUnit P pick (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha)) ∧
    HasSameRootedIndependentCounit P pick ∧
    HasSameRootedRetainedIndependentCounit P pick ∧
    (∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι} (G : H1FixedGeometricRootV1 Λ Q),
      ∃ (A : H1FixedAngularSymbolCalibrationV1 Λ Q)
        (anchor : ∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 → H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1, 1))
        (α : Type) (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt))),
        (∀ i q (h : (q, (1 : ℂ)) ∈ Q.modDom 0 i), A.read i q (G.basis i q h) = 1) ∧
        (∀ i w, A.squareCoord i w = G.relativeSquare i w 1) ∧
        (∀ i, A.baseFrame i = Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ)) ∧
        (∀ i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 Q 0 i p),
          ∃ h : (p.1, (1 : ℂ)) ∈ v.W, anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
        R.flat 0 ((false, false), false) f1CalibratedConePt = Q.coneFrame 0 ∧
        (∀ c (s : MPt) (hs : s ∈ R.X c) p (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
          let read := h1GermAngularReadV1 (R.line c) s hs p hp v; let v₁ := anchor (R.index c) p hp.2 v
          read = A.read (R.index c) p.1 v₁ ∧
          (R.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) * read ^ 2 = h1FixedSymbolRelativeSquareV1 A (R.index c) p.1 v₁ ∧
          (R.line c).frame.baseFrame s = A.baseFrame (R.index c)) ∧
        (∀ c (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = Q.modPatch (R.index c) → z ∈ f1SkyConeSlitDom I →
          ∀ hs : (0 : MPt) ∈ R.X c, let p := h1RootOpMarkV1 I z
          ∀ (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
            h1GermSlitReadV1 (R.line c) 0 hs (R.flat 0) I z hp v =
              A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v) * h1ProjectiveFlatReadV1 (R.flat 0) I z) ∧
        HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) R) ∧
    -- (I.4) H.1 relative bounded independent family -> joint holomorphic metric, complete curvature
    --       records, Čech encoders, & retained-fibre counit on `(P, pick)`, PLUS H.1 family
    --       prescribed root-sheaf calibration lift (no pre-cooked `rootAtlas`) & fibre counit.
    ((∀ {k : ℕ} {ι V E U C α β : Type}
        [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
        (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C)
        (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
        (sites : Set (H1PassivePointV1 k))
        (R : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites),
        let B := R.param; let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
        let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
        let Λ := fun s : H1PassiveParameterV1 k => L s.1 s.2; let Qh := h1CanonicalHomogeneousSkyV1 O
        ∃ P_open : Set (H1PassivePointV1 k),
          IsOpen P_open ∧ R.base.pointCore ⊆ P_open ∧ P_open ⊆ R.skyParent ∧ H1RelativeContactSkyCoordinatesV1 B P_open Cf Qh ∧
          ∃ (Ω : Set (H1PassiveParameterV1 k)) (r : ℝ) (G : H1PassiveParameterV1 k × MPt → Matrix Index Index ℂ) (Cbd R₀ : ℝ),
            let Up := fun t : H1PassiveParameterV1 k => germPlusRecord (Λ t) (fun x => G (t, x))
            let Um := fun t : H1PassiveParameterV1 k => germMinusRecord (Λ t) (fun x => G (t, x))
            IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball (0 : MPt) r ⊆ P_open ∧
            (∀ j l, AnalyticOnNhd ℂ (fun p => G p j l) (Ω ×ˢ Metric.ball (0 : MPt) r)) ∧
            (∀ p ∈ Ω ×ˢ Metric.ball (0 : MPt) r, (G p).det ≠ 0 ∧ ∀ j l, G p j l = G p l j) ∧ AnalyticOnNhd ℂ Λ Ω ∧
            (∀ s ∈ Ω, G (s, 0) = FixedTangent.metric ∧ CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧
              IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧
              ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g → (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g) ∧
            0 < Cbd ∧ 0 < R₀ ∧
            (∀ t ∈ Ω, ∀ n : ℕ, residueEvNormPlus n (Up t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
              residueEvNormMinus n (Um t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
            (∀ n a' j : ℕ, AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a' j) Ω ∧
              AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a' j) Ω) ∧
            (∀ (g' : H1PassiveParameterV1 k → MetricField), (∀ t ∈ Ω, CalibratedAffineRecovers (Cf t) (g' t)) →
              ∀ t ∈ Ω, (Up =ᶠ[𝓝 t] fun q => germPlusRecord (Λ q) (g' q)) ∧ (Um =ᶠ[𝓝 t] fun q => germMinusRecord (Λ q) (g' q))) ∧
            (∀ (m : ℕ) (e : (Fin m → ℂ) ≃L[ℂ] H1PassiveParameterV1 k),
              let T := e ⁻¹' Ω
              IsResidueHoloPlusFamily m T (fun t => Up (e t)) ∧ IsResidueHoloMinusFamily m T (fun t => Um (e t)) ∧
              ∃ δ ρ : ℝ, IsCechBoundedFamily m T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧
                IsCechBoundedFamily m T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
                ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
                  HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p) (residueEncoderPlus (Up (e t)) p) ∧
                  HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p) (residueEncoderMinus (Um (e t)) p)) ∧
            ∀ u ∈ K, (u, (0 : MPt)) ∈ R.base.pointCore ∧ IsIndependentOperatorObjectV2 (Λ u) (O u.1 u.2) ∧
              normalProlongationLambda (fun x => G (u, x)) (fun _ => 1) 0 = Λ u ∧
              ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0, h4EndpointKeepsRootAtlasV1 R.base.rootAtlas (u, 0) K_ep ∧
                let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O u.1 u.2) (fun _ => 0) :=
                  { index := K_ep.atlas.index, X := K_ep.atlas.X, V := K_ep.atlas.V, open_base := K_ep.atlas.open_base,
                    open_angle := K_ep.atlas.open_angle, standard := K_ep.atlas.standard, line := K_ep.atlas.line,
                    lift := K_ep.atlas.lift, flat := K_ep.atlas.flat, flat_iso := K_ep.atlas.flat_iso,
                    square := K_ep.atlas.square, angular := K_ep.atlas.angular }
                SameSourceOldStraightening R_old ∧ SameSourceOldAngularCover R_old ∧
                R_old.flat 0 ((false, false), false) f1CalibratedConePt = (O u.1 u.2).coneFrame 0 ∧
                HasSameRootedIndependentCounitAt P pick (Λ u) (O u.1 u.2) (fun _ => 0) R_old ∧
                ∀ g : MetricField, CalibratedAffineRecovers (Cf u) g → (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g ∧
                  germPlusRecord (Λ u) g = Up u ∧ germMinusRecord (Λ u) g = Um u ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ u) ∧
     (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι]
        {P_site : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt} {K : ι → Set (B × H3ModQ)}
        (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P_site O x K),
        ∃ (anchor : ∀ (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 → H1RootGermV1 (O s) (x s) i p ≃ H1RootGermV1 (O s) (x s) i (p.1, 1))
          (α : Type) (finite : Fintype α), letI := finite
          ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i))
            (rootCore : α → Set (B × H3ModQ)) (localGenerator : α → B → OpModSec),
            (∀ s i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 (O s) (x s) i p),
              ∃ h : (p.1, (1 : ℂ)) ∈ v.W, anchor s i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
            (∀ c, A.X c ⊆ P_site) ∧ (∀ c, IsCompact (rootCore c)) ∧ (∀ c, rootCore c ⊆ K (A.index c) ∩ (A.X c ×ˢ A.V c)) ∧
            (∀ i p, p ∈ K i → ∃ c, A.index c = i ∧ p ∈ rootCore c) ∧
            (∀ c s, s ∈ A.X c → ∃ (q : ℂ × ℂ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
              (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
              H1ChosenStraighteningV1 (O s) (x s) (A.index c) q (A.V c) rZ rTheta phase straight (A.standard c s) inv) ∧
            (∀ c s, s ∈ A.X c → opModIsAnalytic 0 (h1SymbolCone (A.V c)) (localGenerator c s)) ∧
            (∀ c, h4JointModuleFamilyV1 (A.X c) (A.V c) 0 (fun s => A.standard c s (localGenerator c s))) ∧
            (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c, opModPrincipal 0 (A.standard c s (localGenerator c s)) (q 0, q 1) 1 ≠ 0) ∧
            (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c, χ.symbol s (A.index c) (q 0, q 1) (localGenerator c s) = 1) ∧
            (∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ c p, p ∈ rootCore c → let C := (A.line c).frame
              lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧ lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧
              lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi) ∧
            g4IsRelConeLocalSystemIso P_site (fun s => (O s).coneLocSys (x s)) g4TrivialRelConeLocalSystem A.flat ∧
            (∀ s ∈ P_site, A.flat s ((false, false), false) f1CalibratedConePt = (O s).coneFrame (x s)) ∧
            (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermV1 (O s) (x s) (A.index c) p),
              h1GermAngularReadV1 (A.line c) s hs p hp v =
                h1GermAngularReadV1 (A.line c) s hs (p.1, 1) ⟨hp.1, one_ne_zero⟩ (anchor s (A.index c) p hp.2 v)) ∧
            (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
              h1GermAngularReadV1 (A.line c) s hs p hp (Quot.mk _ v) = χ.symbol s (A.index c) p.1 v.rep.val ∧
              (A.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) = (χ.square s (A.index c) (h1ProjectiveAngleV1 p) : ℂ) ∧
              (A.line c).frame.baseFrame s = (O s).baseCanonFactor χ.baseChart (A.index c) (x s) * (χ.baseCoordinate s : ℂ)) ∧
            (∀ c s (hs : s ∈ A.X c) (I : F1ConeCoverIdx) (z : F1QuadricPt),
              I.1 = (O s).modPatch (A.index c) → z ∈ f1SkyConeSlitDom I → let p := h1RootOpMarkV1 I z
              ∀ (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
                h1GermSlitReadV1 (A.line c) s hs (A.flat s) I z hp (Quot.mk _ v) =
                  χ.symbol s (A.index c) p.1 v.rep.val * h1ProjectiveFlatReadV1 (A.flat s) I z) ∧
            ∀ (s₀ : B) (Λ : ℂ), s₀ ∈ P_site → x s₀ = 0 → IsIndependentOperatorObjectV2 Λ (O s₀) →
              (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i : ι, let τ := (O s₀).modPatch i
                (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧ let w := p1p1Coord (a, b) τ q; (s₀, (![w.1, w.2] : H3ModQ)) ∈ K i) →
              ∃ R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O s₀) (fun _ => (0 : MPt)),
                (∀ c, R_old.index c = A.index c) ∧ (∀ c, (0 : MPt) ∈ R_old.X c ↔ s₀ ∈ A.X c) ∧ (∀ c, R_old.V c = A.V c) ∧
                (∀ c, R_old.standard c 0 = A.standard c s₀) ∧
                (∀ c q, (R_old.line c).frame.line (0, q) = (A.line c).frame.line (s₀, q)) ∧
                (∀ c q, (R_old.line c).frame.relativeSquare (0, q) = (A.line c).frame.relativeSquare (s₀, q)) ∧
                (∀ c, (R_old.line c).frame.baseFrame 0 = (A.line c).frame.baseFrame s₀) ∧ R_old.flat 0 = A.flat s₀ ∧
                SameSourceOldStraightening R_old ∧ SameSourceOldAngularCover R_old ∧
                R_old.flat 0 ((false, false), false) f1CalibratedConePt = (O s₀).coneFrame 0 ∧
                HasSameRootedIndependentCounitAt P pick Λ (O s₀) (fun _ => 0) R_old)) ∧
    -- (I.5) Explicit `Λ = 0`, all-Weyl (Petrov) `(U₀, V₀)` (pure self-dual, pure anti-self-dual,
    --       mixed, and `Λ = 0` flat Minkowski) realization via `pick.operator`, PLUS direct
    --       source-side `𝔠`-fixed Lorentz-real lift to global `IsRootedOpRealStructureV1`.
    ((∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a),
        let a₀ := singleGenerationInput Λ a; let ha₀ := sameRootedSingleInput Λ a ha
        ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 Λ out.tuple ∧ IsCalibratedAffineObject Λ (opToCalibratedAffine out.tuple) ∧
          ∃ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
            IsMarkedEinsteinGerm Λ g ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
            germPlusRecord Λ g = generationPlus a ∧ germMinusRecord Λ g = generationMinus a ∧
            ∀ δ' ρ' : ℝ, IsOriginalInput (germInput Λ g δ' ρ') → OriginalInputEquiv (germInput Λ g δ' ρ') a) ∧
     (∀ (Λ : ℂ) (U₀ : Spinor.FreePlus ℂ 0) (V₀ : Spinor.FreeMinus ℂ 0),
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germPlusRecord Λ h 0 = U₀ ∧ (∀ r : ℕ, germPlusRecord Λ h (r + 1) = 0) ∧
          IsPurePositiveChiralRecord Λ h ∧ IsSelfDualWeylOn Λ h ρ E ∧
          (∀ A B C D : SpinIndex, positiveWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
          ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in), IsPurePositiveInput (germInput Λ h δ ρ_in) ∧
            let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in); let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
            ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 h0
              IsIndependentOperatorObjectV2 Λ out.tuple ∧ ∃ g : MetricField,
                CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ ∧ IsPurePositiveChiralRecord Λ g ∧
                germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h ∧
                FixedMarkIsometric g h ∧ FixedMarkIsometric h g) ∧
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germMinusRecord Λ h 0 = V₀ ∧ (∀ r : ℕ, germMinusRecord Λ h (r + 1) = 0) ∧
          IsPureNegativeChiralRecord Λ h ∧ IsAntiSelfDualWeylOn Λ h ρ E ∧
          (∀ A B C D : SpinIndex, negativeWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧
          ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in), IsPureNegativeInput (germInput Λ h δ ρ_in) ∧
            let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in); let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
            ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 h0
              IsIndependentOperatorObjectV2 Λ out.tuple ∧ ∃ g : MetricField,
                CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ ∧ IsPureNegativeChiralRecord Λ g ∧
                germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h ∧
                FixedMarkIsometric g h ∧ FixedMarkIsometric h g) ∧
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germPlusRecord Λ h 0 = U₀ ∧ germMinusRecord Λ h 0 = V₀ ∧
          (∀ A B C D : SpinIndex, positiveWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
          (∀ A B C D : SpinIndex, negativeWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧
          ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
            let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in); let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
            ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 h0
              IsIndependentOperatorObjectV2 Λ out.tuple ∧ ∃ g : MetricField,
                CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
                germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h ∧
                FixedMarkIsometric g h ∧ FixedMarkIsometric h g)) ∧
     (∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput 0 flatMetricField δ ρ_in)),
        IsDoubleChiralZeroInput (germInput 0 flatMetricField δ ρ_in) ∧
        let a₀ := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ_in); let ha₀ := sameRootedSingleInput 0 (germInput 0 flatMetricField δ ρ_in) ha
        ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 0 out.tuple ∧ ∃ g : MetricField,
            CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm 0 g ∧
            normalProlongationLambda g (fun _ => 1) 0 = 0 ∧ IsPurePositiveChiralRecord 0 g ∧ IsPureNegativeChiralRecord 0 g ∧
            FixedMarkIsometric g flatMetricField ∧ FixedMarkIsometric flatMetricField g) ∧
     -- Direct `𝔠`-fixed Lorentz-real source-to-`IsRootedOpRealStructureV1` global lift on `(P, pick)`
     (∀ (Λ : ℝ) (a : OriginalInputRep) (ha : IsOriginalInput a),
        IsLorentzRealRecordPair (Λ : ℂ) (generationPlus a) (generationMinus a) →
        let a₀ := singleGenerationInput (Λ : ℂ) a; let ha₀ := sameRootedSingleInput (Λ : ℂ) a ha
        ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          let C_out := opToCalibratedAffine out.tuple
          IsIndependentOperatorObjectV2 (Λ : ℂ) out.tuple ∧
          ∃ (g : MetricField) (J_aff : CalibratedAffineHom (Fin out.n) (Fin out.n)),
            CalibratedAffineRecovers C_out g ∧ IsMarkedEinsteinGerm (Λ : ℂ) g ∧
            germPlusRecord (Λ : ℂ) g = generationPlus a ∧ germMinusRecord (Λ : ℂ) g = generationMinus a ∧
            IsCalibratedAffineRealityInvolution C_out J_aff ∧
            ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → Fin out.n) (chartSwap : Fin n → Fin n)
              (h_to : CalibratedAffineHom (Fin out.n) (Fin n)) (h_from : CalibratedAffineHom (Fin n) (Fin out.n))
              (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
              (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
              (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
              (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
              letI := fγ; let Rbar := conjOpTuple R
              let keep : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c
              let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 c
              ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
                (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep)
                (old : γ → Fin out.n),
                (∀ c : γ, (0 : MPt) ∈ out.root.X (old c)) ∧ (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
                IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
                IsOpFiniteRefinementV2 out.tuple R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧ h_to.base = id ∧ h_from.base = id ∧
                IsCalibratedAffineComparison C_out (opToCalibratedAffine R) h_to ∧
                IsCalibratedAffineComparison (opToCalibratedAffine R) C_out h_from ∧
                CalibratedAffineComparisonGermEq C_out C_out (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom C_out) ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom C_out h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
                IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
                  (h4CompAffHom (conjCalibratedAffineTuple C_out) (h4CompAffHom C_out h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
                h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
                (∀ c : γ, Cbar.index c = C.index c ∧ out.root.index (old c) = ref (C.index c) ∧ Cbar.X c = Set.univ ∧ C.X c = Set.univ ∧
                  Cbar.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V c}) ∧
                h4SameOriginalRootSliceV1 out.root C old ∧
                (∀ (c : γ) (s : MPt) (q : H3ModQ),
                  (C.line c).frame.line (s, q) = (out.root.line (old c)).frame.line (0, q)) ∧
                (∀ (s : MPt), C.flat s = out.root.flat 0) ∧
                Cbar.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧
                C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
                (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
                  Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
                (∀ (c : γ) (q : H3ModQ),
                  (Cbar.line c).frame.line (0, q) 1 =
                    star ((C.line c).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
                (∀ (c : γ) (s : MPt) (v : OpModSec),
                  Cbar.standard c s v = opModSecConj (C.standard c 0 (opModSecConj v))) ∧
                (∀ (c : γ) (s : MPt) (hs : s ∈ Cbar.X c) (p : (ℂ × ℂ) × ℂ)
                  (hp : p ∈ h1SymbolCone (Cbar.V c))
                  (v : H1RootGermRepV1 Rbar 0 (Cbar.index c) p),
                  v.W ⊆ h1SymbolCone (Cbar.V c) →
                  h1GermAngularReadV1 (Cbar.line c) s hs p hp (Quot.mk _ v) =
                    star ((C.line c).frame.line
                      (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
                      opModPrincipal 0 (C.standard c 0 (opModSecConj v.rep.val))
                        (conjAngular p.1) (star p.2))) ∧
                IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
                comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
                (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
                (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
                (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
                  IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
                (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C)))) ∧
  -- ==============================================================================================
  -- PART II: APPENDIX H.3 (FIXED & MOVING THREE EDGES + JETS) & APPENDIX D.1 (5-CLAUSE + ARTIN)
  -- ==============================================================================================
  -- (II.1) H.3 Fixed-algebroid shared normalized three-edge operator & module associativity.
  (∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Lam O →
    ∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
      ∀ x ∈ W₀, ∀ (Rcal : H1GradedRootCalibrationV1 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι),
        x ∈ Rcal.base →
        (∀ a, AtlasInChart O.OY (O.Q x β.1 β.2 (u 0, u 1)) (I a)) →
        (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
        (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0, u 1), (1 : ℂ)) ∈ O.modDom x (I a)) →
        ∀ R : ℝ, 1 < R →
        ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)) (U X Parent : Fin 3 → Set F1PhasePt)
          (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
          (F FInv : Fin 3 → OpModSec → OpModSec) (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
          (frame : Fin 3 → MPt × H3ModQ → ℂ) (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
          (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q) (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
          (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ) (MI : Fin 3 → Fin 3 → OpModSec → OpModSec)
          (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q) (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
          let p₀ := h4ReferenceSkyPhaseV1 0 1; let D := Metric.ball (0 : ℂ) r
          let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
          let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
          let Γ := fun a b t μ p => h4ContractionPhaseV1 (G b).contracted (-1) t μ
            (aiInv b (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b)) (ai a (h4ContractionPhaseV1 (G a).contracted 1 t μ p))))
          let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
          let ψ := fun a b t μ => (Clock a).L t μ ∘ φ a b ∘ (Clock b).K t μ
          let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t, μ, q))
          let Δ := fun a b t μ => f1ZSub (B a t μ) (ψ a b t μ (B b t μ))
          let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
          let M := fun a b d f => opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))
          let raw := fun a b t μ d f => g2TangentEvol (fun v => Δ a b v μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) (M a b d f) t
          let point := fun a z => ((G a).point z u).2.1
          let oldAngle := fun a z v => p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
          let e := fun a b t μ => g3LeadingCoeff (raw a b t μ 0) (point a (x + t • μ), 1)
          let root := fun a b z q => let w := (G a).U (z, q); let q' := ((G b).point z w).2.1
            O.rootTrans (I a) (I b) z β.1 β.2 (w 0, w 1) * frame b (z, q') / frame a (z, q)
          let s := fun a b t μ => root a b (x + t • μ) (point a (x + t • μ))
          let τ := fun a b t μ d f => g1ModSmul (s a b t μ / e a b t μ) (raw a b t μ d f)
          let τInv := fun a b t μ d f => g1ModSmul (e a b t μ / s a b t μ)
            (opModToH3Form d (MI a b (opModOfH3Form d (g2TangentEvolInv (fun v => Δ a b v μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) t f))))
          IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
          (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a)) ∧
          (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a ∧ IsOpen (X a) ∧ f1IsConic (X a) ∧
            X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧ 0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧
            p₀ ∈ Nphase a ∧ g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
          Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧
          IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
          (∀ a, let χstd := fun q : H3ModQ => let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
            let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
            IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧ IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧
            OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
            h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
            h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
            (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
            (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
          (∀ a b : Fin 3, a < b → IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
            (∀ A', IsOpen A' → A' ⊆ VflowB a b → let Z := h1SymbolCone A'; let Mraw := F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
              h4IsOpModSemiOn (Nphase b) Z Z h4GermStdModAct h4GermStdModAct (φ a b) Mraw ∧
              (∀ d v, opModIsAnalytic d Z v → opModIsAnalytic d Z (Mraw v) ∧ opModIsAnalytic d Z (MI a b v) ∧
                opModEqOn Z (MI a b (Mraw v)) v ∧ opModEqOn Z (Mraw (MI a b v)) v)) ∧
            (∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
              AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b)) ∧
            AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
            AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
            (∀ μ ∈ Ω, g2IsTangentConeFlow D (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b)
              (fun t => Δ a b t μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) ∧
              ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f → g1ModEqOn (g1ConeDom (Vflow1 a b)) (raw a b 0 μ d f) (M a b d f))) ∧
          ∀ t ∈ D, ∀ μ ∈ Ω, let z := x + t • μ
            z ∈ Rcal.base ∧
            (∀ a, point a z ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
              ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧ frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) *
                (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
            f1IsLocalOpMap (Nphase 1) (Nphase 0) (ψ 0 1 t μ) (fun f p => f (Γ 0 1 t μ p)) ∧
            f1IsLocalOpMap (Nphase 2) (Nphase 1) (ψ 1 2 t μ) (fun f p => f (Γ 1 2 t μ p)) ∧
            f1IsLocalOpMap (Nphase 2) (Nphase 0) (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
            f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
            f1ZEqOn (Nphase 0) (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
            f1ZEqOn (Nphase 0) (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
            (∀ m P, f1ZIsAnalytic m (Nphase 2) P →
              f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P)) (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
            s 0 1 t μ * s 1 2 t μ = s 0 2 t μ ∧
            (∀ q ∈ V 0, χ 0 1 μ t q ∈ V 1 → root 0 1 z q * root 1 2 z (χ 0 1 μ t q) = root 0 2 z q) ∧
            (∀ a b : Fin 3, a < b → let Wsrc := g1ConeDom (Vouter b); let Wtgt := g1ConeDom (Vouter a)
              MapsTo (χ a b μ t) (V a) (Vouter b) ∧ (∀ q ∈ V a, χ a b μ t q = ((G b).point z ((G a).U (z, q))).2.1) ∧
              (∀ q ∈ VflowB a b, η a b μ t q = ((G a).point z ((G b).U (z, q))).2.1) ∧ e a b t μ ≠ 0 ∧ s a b t μ ≠ 0 ∧
              AnalyticOnNhd ℂ (root a b z) (V a) ∧
              (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧ g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
              (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g → g1ModEqOn Wsrc f g → g1ModEqOn Wtgt (τ a b t μ d f) (τ a b t μ d g)) ∧
              (∀ d f, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wtgt (τ a b t μ d f)) ∧
              (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g → g1ModEqOn Wtgt (τ a b t μ d (g1ModAdd f g)) (g1ModAdd (τ a b t μ d f) (τ a b t μ d g))) ∧
              (∀ d c f, g1ModIsAnalytic d Wsrc f → g1ModEqOn Wtgt (τ a b t μ d (g1ModSmul c f)) (g1ModSmul c (τ a b t μ d f))) ∧
              (∀ m d P f, f1ZIsAnalytic m (Nphase b) P → g1ModIsAnalytic d Wsrc f → g1ModEqOn Wtgt (τ a b t μ (m + d) (g1Act m P f)) (g1Act m (ψ a b t μ P) (τ a b t μ d f))) ∧
              (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f → g1ModIsAnalytic d (g1ConeDom (Vflow1 a b)) (τInv a b t μ d f) ∧
                g1ModEqOn (g1ConeDom (Vflow0 a b)) (τInv a b t μ d (τ a b t μ d f)) f ∧
                g1ModEqOn (g1ConeDom (Vflow0 a b)) (τ a b t μ d (τInv a b t μ d f)) f)) ∧
            (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f →
              g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f)) (g3ActDeg0 (C t μ) (τ 0 2 t μ d f)))) ∧
  -- (II.2) H.3 Family-parameterized moving three-edge operator & normalized module comparisons,
  --        nontrivial `C = V C_0`, `T_f_8` uniqueness, retained-compact cover, uniform Gevrey, & jets.
  ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (R_t : ℝ) (Ω : Set E)
      (W_in W_in_mid W_k_big W_k W_j W_out : Set F1PhasePt)
      (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → E → F1PhasePt → F1PhasePt) (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → E → F1ZSym → F1ZSym)
      (B₀₁ B₁₂ B₀₂ : ℂ → E → F1ZSym) (C_0 : E → F1ZSym),
      let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
      let D : ℂ → E → F1ZSym → F1ZSym := fun t μ => f4TripleAuto (φ₀₁ t μ) (φ₁₂ t μ) (φInv t μ)
      let R : ℂ → E → F1ZSym := fun t μ => f4TripleGen (φ₀₁ t μ) (φ₁₂ t μ) (φInv t μ) (B₀₁ t μ) (B₁₂ t μ) (B₀₂ t μ)
      let V : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
      let C : ℂ → E → F1ZSym := fun t μ => f1ZProd 0 0 (V t μ) (C_0 μ)
      0 < R_t → IsOpen Ω → IsOpen W_in → f1IsConic W_in → W_in ⊆ f1ConicSector →
      IsOpen W_in_mid → f1IsConic W_in_mid → W_in_mid ⊆ W_in → IsOpen W_k_big → f1IsConic W_k_big → W_k_big ⊆ f1ConicSector →
      IsOpen W_k → f1IsConic W_k → W_k ⊆ W_k_big → IsOpen W_j → f1IsConic W_j → W_j ⊆ f1ConicSector →
      IsOpen W_out → f1IsConic W_out → W_out ⊆ W_in_mid →
      (∀ t ∈ D_t, ∀ μ ∈ Ω, MapsTo (Φ₀₁ t μ) W_out W_j ∧ MapsTo (Φ₁₂ t μ) W_j W_k ∧ MapsTo (ΦInv t μ) W_k W_in ∧ ∀ q ∈ W_out, ΦInv t μ (Φ₁₂ t μ (Φ₀₁ t μ q)) = q) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1IsLocalOpMap W_j W_out (φ₀₁ t μ) (fun f q => f (Φ₀₁ t μ q)) ∧
        f1IsLocalOpMap W_k W_j (φ₁₂ t μ) (fun f q => f (Φ₁₂ t μ q)) ∧ f1IsLocalOpMap W_in W_k_big (φInv t μ) (fun f q => f (ΦInv t μ q)) ∧
        f1IsLocalOpMap W_in_mid W_k (φInv t μ) (fun f q => f (ΦInv t μ q)) ∧ f1IsLocalOpMap W_k_big W_in (φ₀₂ t μ) (fun f q => f (Φ₀₂ t μ q)) ∧
        (∀ m P, f1ZIsAnalytic m W_in P → f1ZEqOn W_in_mid (φ₀₂ t μ (φInv t μ P)) P) ∧ (∀ m X, f1ZIsAnalytic m W_k_big X → f1ZEqOn W_k (φInv t μ (φ₀₂ t μ X)) X)) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_j Q → f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out (fun x => φ₀₁ x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k Q → f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_j (fun x => φ₁₂ x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in P → f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big (fun x => φInv x.1 x.2 (P x))) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in_mid P → f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k (fun x => φInv x.1 x.2 (P x))) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => B₀₁ x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_j (fun x : ℂ × E => B₁₂ x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_in (fun x : ℂ × E => B₀₂ x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_out (f1ZAdjoint 1 (B₀₁ t μ)) (f1ZSmul (-1) (B₀₁ t μ)) ∧
        f1ZEqOn W_j (f1ZAdjoint 1 (B₁₂ t μ)) (f1ZSmul (-1) (B₁₂ t μ)) ∧ f1ZEqOn W_in (f1ZAdjoint 1 (B₀₂ t μ)) (f1ZSmul (-1) (B₀₂ t μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_j Q → let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ, HasDerivAt (fun u => φ₀₁ u μ (Q u) d q.1 q.2) (f1ZComm 1 m (B₀₁ t μ) (φ₀₁ t μ (Q t)) d q.1 q.2 + φ₀₁ t μ (Q' t) d q.1 q.2) t) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k Q → let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_j, ∀ d : ℤ, HasDerivAt (fun u => φ₁₂ u μ (Q u) d q.1 q.2) (f1ZComm 1 m (B₁₂ t μ) (φ₁₂ t μ (Q t)) d q.1 q.2 + φ₁₂ t μ (Q' t) d q.1 q.2) t) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (X : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k_big X → let X' : ℂ → F1ZSym := fun t d y p => deriv (fun u => X u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_in_mid, ∀ d : ℤ, HasDerivAt (fun u => φ₀₂ u μ (X u) d q.1 q.2) (f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ (X t)) d q.1 q.2 + φ₀₂ t μ (X' t) d q.1 q.2) t) →
      f4FamilyIsAnalytic 0 Ω W_in C_0 → f4FamilyIsAnalytic 0 Ω W_in (fun μ => f1ZAdjoint 0 (C_0 μ)) →
      (∀ μ ∈ Ω, f1FirstUnitClass W_in (C_0 μ) ∧ f1ZEqOn W_in (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (C_0 μ)) f1ZOne ∧
        f1ZEqOn W_in (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne ∧
        ∀ m P, f1ZIsAnalytic m W_in P → f1ZEqOn W_out (D 0 μ P) (f1ZProd m 0 (f1ZProd 0 m (C_0 μ) P) (f1ZAdjoint 0 (C_0 μ)))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k Q → let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        f4FamilyIsAnalytic m D_t W_out (fun t => φ₀₁ t μ (φ₁₂ t μ (Q t))) ∧
        ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ, HasDerivAt (fun u => φ₀₁ u μ (φ₁₂ u μ (Q u)) d q.1 q.2)
          (f1ZComm 1 m (f1ZAdd (B₀₁ t μ) (φ₀₁ t μ (B₁₂ t μ))) (φ₀₁ t μ (φ₁₂ t μ (Q t))) d q.1 q.2 + φ₀₁ t μ (φ₁₂ t μ (Q' t)) d q.1 q.2) t) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C x.1 x.2)) ∧
      (∀ μ ∈ Ω, f1ZEqOn W_out (C 0 μ) (C_0 μ)) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1FirstUnitClass W_out (C t μ) ∧ f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
        f1ZEqOn W_out (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne) ∧
      (∀ (m : ℤ) (X : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big X →
        let LHS : ℂ × E → F1ZSym := fun x => φ₀₁ x.1 x.2 (φ₁₂ x.1 x.2 (X x))
        let RHS : ℂ × E → F1ZSym := fun x => f1ZProd m 0 (f1ZProd 0 m (C x.1 x.2) (φ₀₂ x.1 x.2 (X x))) (f1ZAdjoint 0 (C x.1 x.2))
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out LHS ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out RHS ∧ (∀ x ∈ D_t ×ˢ Ω, f1ZEqOn W_out (LHS x) (RHS x)) ∧
        ∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω) ×ˢ W_out →
          let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => LHS z.1 d z.2.1 z.2.2; let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => RHS z.1 d z.2.1 z.2.2
          h5JetEq N p fL fR ∧ ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧ iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
      (∀ (W' : Set F1PhasePt) (C_sup : ℂ → E → F1ZSym), IsOpen W' → f1IsConic W' → W' ⊆ W_out →
        (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZIsAnalytic 0 W' (C_sup t μ) ∧ f1FirstUnitClass W' (C_sup t μ) ∧
          f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_sup t μ)) (C_sup t μ)) f1ZOne ∧
          f1ZEqOn W' (f1ZProd 0 0 (C_sup t μ) (f1ZAdjoint 0 (C_sup t μ))) f1ZOne ∧
          ∀ i : Fin 3, f1ZEqOn W' (D t μ (f1ZCoordY i)) (f1ZProd 0 0 (f1ZProd 0 0 (C_sup t μ) (f1ZCoordY i)) (f1ZAdjoint 0 (C_sup t μ)))) →
        (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W' (C_sup t μ) (C t μ)) ∧ f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => C_sup x.1 x.2) ∧
        ∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω) ×ˢ W' →
          let fS : (ℂ × E) × F1PhasePt → ℂ := fun z => C_sup z.1.1 z.1.2 d z.2.1 z.2.2; let fC : (ℂ × E) × F1PhasePt → ℂ := fun z => C z.1.1 z.1.2 d z.2.1 z.2.2
          h5JetEq N p fS fC ∧ ∀ n ≤ N, iteratedFDeriv ℂ n fS p = iteratedFDeriv ℂ n fC p ∧ iteratedFDeriv ℝ n fS p = iteratedFDeriv ℝ n fC p)) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (D_t : Set ℂ) (K_param : Set E)
      (W_op : Set F1PhasePt) (W_mod : Set G1ModPt) (m : ℤ) (F_op G_op : ℂ × E → F1ZSym) (F_mod G_mod : ℂ × E → G1ModForm)
      (ι : Type) (Ω_chart : ι → Set E),
      IsOpen D_t → IsCompact K_param → IsOpen W_op → f1IsConic W_op → IsOpen W_mod →
      (∀ α : ι, IsOpen (Ω_chart α)) → K_param ⊆ ⋃ α : ι, Ω_chart α →
      (∀ α : ι, f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op F_op ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op G_op ∧
        (∀ x ∈ D_t ×ˢ Ω_chart α, f1ZEqOn W_op (F_op x) (G_op x)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
        (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW F_mod M A) ∧ (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW G_mod M A)) ∧
        (∀ x ∈ D_t ×ˢ Ω_chart α, g1ModEqOn W_mod (F_mod x) (G_mod x))) →
      ∃ (s : Finset ι), let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
        IsOpen Ω_cov ∧ K_param ⊆ Ω_cov ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op F_op ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op G_op ∧
        (∀ x ∈ D_t ×ˢ Ω_cov, f1ZEqOn W_op (F_op x) (G_op x)) ∧
        (∀ (Kt : Set ℂ) (KW : Set F1PhasePt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_op →
          (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (F_op x)) M A) ∧
          (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (G_op x)) M A)) ∧
        (∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_op →
          let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => F_op z.1 d z.2.1 z.2.2; let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => G_op z.1 d z.2.1 z.2.2
          h5JetEq N p fL fR ∧ ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧ iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
        (∀ x ∈ D_t ×ˢ Ω_cov, g1ModEqOn W_mod (F_mod x) (G_mod x)) ∧
        (∀ (Kt : Set ℂ) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod →
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW F_mod M A) ∧ (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW G_mod M A)) ∧
        (∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_mod →
          let fL : (ℂ × E) × G1ModPt → ℂ := fun z => F_mod z.1 r z.2.1 z.2.2; let fR : (ℂ × E) × G1ModPt → ℂ := fun z => G_mod z.1 r z.2.1 z.2.2
          h5JetEq N p fL fR ∧ ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧ iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p))) ∧
  -- (II.3) D.1 5-clause passive-base complete 4D support family descent, cohomology, & classifying uniqueness.
  ((∀ (d : ℕ) (R : ℝ) (S₀ : Set (Fin (4 + d) → ℂ)) (f : (Fin (4 + d) → ℂ) → P1P1Chart → ℂ × ℂ → (Fin d → ℂ)),
      1 < R → IsOpen S₀ → (∀ z ∈ S₀, ∀ k : Fin d, IsP1P1Cochain0 R (fun σ p => f z σ p k) ∧ IsP1P1Cocycle0 0 0 R (fun σ p => f z σ p k)) →
      let π : (Fin (4 + d) → ℂ) → (Fin d → ℂ) := fun z => f z (false, false) (0, 0)
      (∀ z ∈ S₀, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f z σ p = π z) ∧
      (∀ σ₀ : P1P1Chart, ∀ p₀ ∈ p1p1ChartDomain R, AnalyticOnNhd ℂ (fun z => f z σ₀ p₀) S₀ → AnalyticOnNhd ℂ π S₀)) ∧
   (∀ {F Y_tot : Type} (d : ℕ) (S₀ : Set (Fin (4 + d) → ℂ)) (p : F → (Fin (4 + d) → ℂ)) (e : F → Y_tot)
      (b : Y_tot → (Fin d → ℂ)) (s : (Fin (4 + d) → ℂ) → F),
      IsOpen S₀ → (0 : Fin (4 + d) → ℂ) ∈ S₀ → (∀ z ∈ S₀, p (s z) = z) →
      (∀ w₁ w₂ : F, p w₁ ∈ S₀ → p w₁ = p w₂ → b (e w₁) = b (e w₂)) → b (e (s 0)) = 0 →
      AnalyticOnNhd ℂ (fun z => b (e (s z))) S₀ → Function.Surjective (fderiv ℂ (fun z => b (e (s z))) 0) →
      ∃ (π : (Fin (4 + d) → ℂ) → (Fin d → ℂ)) (U_S : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (U_tot : Set (Fin (4 + d) → ℂ))
        (Ψ : (Fin 4 → ℂ) × (Fin d → ℂ) → (Fin (4 + d) → ℂ)) (ΨInv : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
        AnalyticOnNhd ℂ π S₀ ∧ π 0 = 0 ∧ (∀ w : F, p w ∈ S₀ → b (e w) = π (p w)) ∧
        (∀ (s' : (Fin (4 + d) → ℂ) → F), (∀ z ∈ S₀, p (s' z) = z) → ∀ z ∈ S₀, b (e (s' z)) = π z) ∧
        IsOpen U_S ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S ∧ IsOpen U_tot ∧ (0 : Fin (4 + d) → ℂ) ∈ U_tot ∧ U_tot ⊆ S₀ ∧
        AnalyticOnNhd ℂ Ψ U_S ∧ AnalyticOnNhd ℂ ΨInv U_tot ∧ Ψ (0, 0) = 0 ∧ ΨInv 0 = (0, 0) ∧
        (∀ xb ∈ U_S, Ψ xb ∈ U_tot ∧ ΨInv (Ψ xb) = xb ∧ π (Ψ xb) = xb.2) ∧ (∀ z ∈ U_tot, ΨInv z ∈ U_S ∧ Ψ (ΨInv z) = z) ∧
        (∀ w : F, p w ∈ U_tot → b (e w) = (ΨInv (p w)).2) ∧ (∀ v : Fin 4 → ℂ, fderiv ℂ π 0 (fderiv ℂ Ψ (0, 0) (v, 0)) = 0) ∧
        (∀ w : Fin (4 + d) → ℂ, fderiv ℂ π 0 w = 0 → ∃! v : Fin 4 → ℂ, fderiv ℂ Ψ (0, 0) (v, 0) = w)) ∧
   (∀ {ι : Type} (seed : RawCentralContactSeed ι) (pol : RawCentralPolarization seed),
      (∀ l : RawCentralContactValues ι, l ∈ pol.contactH0 ↔ seed.IsContactH0 l) ∧
      (∃ eL : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0, ∀ v : RawCentralBilinear, (eL v).val = pol.contactValue v) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
        let q := fun y => atlasCoord seed.phi (seed.sky a b y) A; let d := (fderiv ℂ q z).toLinearMap
        let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
        Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
        (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
        (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ pol.contactValue v a b z A = 0 ∧ ∀ t : ℂ × ℂ, fderiv ℂ (fun y => pol.contactValue v a b y A) z t = 0) ∧
        ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧ (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
          ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ),
            (∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t, identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
            let incl := out.ker.subtype.comp identify.symm.toLinearMap; Function.Injective incl ∧ LinearMap.range incl = out.ker)) ∧
   ((∀ (d : ℕ) (R R' : ℝ) (ET : H3TotalNormalExt d), 1 < R' → R' < R → IsH3TotalNormalExt d R ET →
      (∀ b : Fin d → ℂ, ∃ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 v3 (fun k _ _ => b k)) ∧
      (∀ (v1b v2b v3b : P1P1Chart → ℂ × ℂ → ℂ) (b : Fin d → ℂ), IsH3TotalNormalSection d R ET v1b v2b v3b (fun k _ _ => b k) →
        ∀ c : Fin 4 → ℂ, let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
        ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
      (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalSection d R ET v1 v2 v3 w →
        ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
      (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ) (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w → IsH3TotalNormalSection d R ET v1' v2' v3' w' →
        (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
        (∃! c : Fin 4 → ℂ, let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
        ((∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) → ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p)) ∧
      (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw → IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw)) ∧
    (∀ (d : ℕ) (rho zeta : ℂ), (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧
      (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔ ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
      (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧
      (∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔ ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0))))) ∧
   (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ) (G : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (ℂ × ℂ) → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
      rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det →
      let evalGrid : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (Fin 4 → ℂ) := fun xb => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
      let jointMap : ((Fin 4 → ℂ) × (Fin d → ℂ)) → ((Fin 4 → ℂ) × (Fin d → ℂ)) := fun xb => (evalGrid xb, xb.2)
      AnalyticAt ℂ evalGrid (0, 0) →
      HasFDerivAt (fun x : Fin 4 → ℂ => evalGrid (x, 0)) (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
      ∃ (W Wtgt : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (jointInv : ((Fin 4 → ℂ) × (Fin d → ℂ)) → ((Fin 4 → ℂ) × (Fin d → ℂ))),
        IsOpen W ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ W ∧ IsOpen Wtgt ∧ jointMap (0, 0) ∈ Wtgt ∧
        AnalyticOnNhd ℂ jointMap W ∧ AnalyticOnNhd ℂ jointInv Wtgt ∧ Set.InjOn jointMap W ∧
        (∀ xb ∈ W, jointMap xb ∈ Wtgt ∧ jointInv (jointMap xb) = xb) ∧ (∀ y ∈ Wtgt, jointInv y ∈ W ∧ jointMap (jointInv y) = y) ∧
        ∀ (k : ℕ) (c₁ c₂ : (Fin k → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)), c₁ 0 = (0, 0) → c₂ 0 = (0, 0) →
          ContinuousAt c₁ 0 → ContinuousAt c₂ 0 →
          (∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (c₁ t).2 = (c₂ t).2 ∧ evalGrid (c₁ t) = evalGrid (c₂ t)) → c₁ =ᶠ[𝓝 (0 : Fin k → ℂ)] c₂)) ∧
  -- (II.4) D.1 Infinitesimal Artin sky global-section constancy & functorial passive base change.
  ((∀ {ι I X A : Type} [TopologicalSpace X] [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
      (seed : RawCentralContactSeed ι) (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
      (P : D1AdaptedGraphCharts H Q), D1RawSkyAdaptedComparison seed P →
      ∀ (residue : A →ₐ[ℂ] ℂ), IsNilpotent (RingHom.ker residue.toRingHom) →
        ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x), D1EmbeddedSkyArtinDeform H P residue J →
          ∃ e : A ≃+* H.ArtinQuotientSections A J isOpen_univ,
            ∀ (a : A) (x : (Set.univ : Set X)), (e a).val x = Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] (1 : H.Stalk x.1))) ∧
   (∀ {ι I X : Type} [TopologicalSpace X] (seed : RawCentralContactSeed ι) (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
      (P : D1AdaptedGraphCharts H Q), D1RawSkyAdaptedComparison seed P → ∀ (d : ℕ) (b : Fin d → H.Representatives Set.univ),
        (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] (residue : A →ₐ[ℂ] ℂ), IsNilpotent (RingHom.ker residue.toRingHom) →
          ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x), D1EmbeddedSkyArtinDeform H P residue J →
            ∃! bA : Fin d → A, ∀ (k : Fin d) (x : X),
              Ideal.Quotient.mk (J x) ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) ∧
        (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] (residue : A →ₐ[ℂ] ℂ), IsNilpotent (RingHom.ker residue.toRingHom) →
          ∀ (J : ∀ x : X, Ideal (H.ArtinStalk A x)) (bA : Fin d → A), D1EmbeddedSkyArtinDeform H P residue J →
            (∀ (k : Fin d) (x : X), Ideal.Quotient.mk (J x) ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
              Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) → ∀ (k : Fin d) (x : X), x ∈ Q → residue (bA k) = (b k).val x) ∧
        (∀ (A A' : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] [CommRing A'] [Algebra ℂ A'] [Module.Finite ℂ A']
            (residue : A →ₐ[ℂ] ℂ) (reduce : A' →ₐ[ℂ] A), IsNilpotent (RingHom.ker residue.toRingHom) →
            IsNilpotent (RingHom.ker (residue.comp reduce).toRingHom) →
            ∀ (J₀ : ∀ x : X, Ideal (H.ArtinStalk A x)) (J₁ : ∀ x : X, Ideal (H.ArtinStalk A' x)) (bA : Fin d → A) (bA' : Fin d → A'),
              D1EmbeddedSkyArtinDeform H P residue J₀ → D1EmbeddedSkyArtinDeform H P (residue.comp reduce) J₁ →
              D1ArtinDeformBaseChange H reduce J₁ = J₀ →
              (∀ (k : Fin d) (x : X), Ideal.Quotient.mk (J₀ x) ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                Ideal.Quotient.mk (J₀ x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
              (∀ (k : Fin d) (x : X), Ideal.Quotient.mk (J₁ x) ((1 : A') ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                Ideal.Quotient.mk (J₁ x) (bA' k ⊗ₜ[ℂ] (1 : H.Stalk x))) → ∀ k : Fin d, reduce (bA' k) = bA k))) ∧
  -- ==============================================================================================
  -- PART III: APPENDIX H.4 ROOTED PHYSICAL COMPARISONS & COUPLED LORENTZ REAL STRUCTURES
  -- ==============================================================================================
  -- (III.1) H.4 Unconditional unrefined rooted faithfulness, counit uniqueness, equiv rel, & invariance.
  ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 →
      (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin))) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ} {P P' : ι → κ → F1ZSym}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      OpNormalizedCompIsoV2 O1 O2 c1 c2 P → OpNormalizedCompIsoV2 O1 O2 c1 c2 P' →
      ∃ W_eq : ι → κ → Set F1PhasePt,
        (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
          W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧ f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
        (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
          let p := O1.Q 0 ab1 ab2 z; let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
          AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
          atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i → atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
          atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j → atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
          f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j)) ∧
   ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct → OpPhysicalHomEquivV2 O1 O2 c c) ∧
    (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
    (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 c3 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt)
      (Ct3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c3.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c3 Cs Ct3 →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c3 → OpPhysicalHomEquivV2 O1 O2 c1 c3)) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
      (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v)) →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      ∀ R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2, h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod)) ∧
  -- (III.2) H.4 Rooted literal composition, associativity & left/right unit laws, and saturated
  --         rooted identity with nontrivial central Spin `(-1, -1) ≠ 1`.
  ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α₁] [Fintype α₂] [Fintype α₃]
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
      {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
      {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
      (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2)
      (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3)
      (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsIndependentOperatorObjectV2 Lam O3 →
      h4RootSliceStandardAtV1 C1 → h4RootSliceStandardAtV1 C2 → h4RootSliceStandardAtV1 C3 →
      (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
      (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j → r2 0 j q) →
      (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 k → r3 0 k q) →
      C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
      C2.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
      C3.flat 0 ((false, false), false) f1CalibratedConePt = O3.coneFrame 0 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2) →
      IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3
        (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom) (c2.spin * c1.spin) →
      ∃ (m n : ℕ) (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
        (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
        (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to3 : CalibratedAffineHom ι₃ (Fin n))
        (c3 : OpPhysicalComparison (Fin m) (Fin n)) (γ₁ γ₃ : Type) (fγ₁ : Fintype γ₁) (fγ₃ : Fintype γ₃),
        letI := fγ₁; letI := fγ₃
        let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
        let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom 0 b
        ∃ (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) keep1)
          (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => (0 : MPt)) keep3)
          (old1 : γ₁ → α₁) (old3 : γ₃ → α₃) (h30 : c3.affHom.base 0 = 0),
          IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
          IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧ h_from1.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
          (∃ h_to1 : CalibratedAffineHom ι₁ (Fin m), h_to1.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O1')
              (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_to1) (idCalibratedAffineHom (opToCalibratedAffine O1'))) ∧
          h_to3.base = id ∧ IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
          (∃ h_from3 : CalibratedAffineHom (Fin n) ι₃, h_from3.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3')
              (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3) (idCalibratedAffineHom (opToCalibratedAffine O3'))) ∧
          h4SameOriginalRootSliceV1 C1 C1' old1 ∧ h4SameOriginalRootSliceV1 C3 C3' old3 ∧
          C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 ∧
          C3'.flat 0 ((false, false), false) f1CalibratedConePt = O3'.coneFrame 0 ∧
          c3.affHom.base = (fun x => c2.affHom.base (c1.affHom.base x)) ∧ c3.spin = c2.spin * c1.spin ∧
          (∀ a b, c3.kOp a b = c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
          (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 = f1ZProd 0 0 (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
          (∀ a b, c3.FMod a b = c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3') (c3.affHom, c3.spin)
            (h4CompAffHom (opToCalibratedAffine O3) (h4CompAffHom (opToCalibratedAffine O1) h_from1 (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom)) h_to3, c2.spin * c1.spin) ∧
          IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
          (∀ R : H4RootedPhysicalSliceWindowV1 (h := c3.affHom) (k := c3.kOp) C1' (h30.symm ▸ C3'), h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod)) ∧
   ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ α₁ α₄ : Type} [Fintype α₁] [Fintype α₄]
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃} {O4 : IndependentOperatorTuple ι₄}
      {rho1 rho2 rho3 rho : ℝ} {E1 E2 E3 E : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 phi psi : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {c3 : OpPhysicalComparison ι₃ ι₄} {cL cR : OpPhysicalComparison ι₁ ι₄}
      {r1 : MPt → ι₁ → H3ModQ → Prop} {r4 : MPt → ι₄ → H3ModQ → Prop}
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
      (C4L : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4) (fun _ => cL.affHom.base 0) r4)
      (C4R : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4) (fun _ => cR.affHom.base 0) r4),
      let D1 := opToCalibratedAffine O1; let D2 := opToCalibratedAffine O2; let D3 := opToCalibratedAffine O3; let D4 := opToCalibratedAffine O4
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsIndependentOperatorObjectV2 Lam O3 → IsIndependentOperatorObjectV2 Lam O4 →
      h4HasLocalSkyModuleDataV1 O4 (cL.affHom.base 0) → h4RootSliceStandardAtV1 C4L → (∀ h0 : cL.affHom.base 0 = cR.affHom.base 0, h0 ▸ C4L = C4R) →
      IsCalibratedAffinePhysicalArrow D1 D2 rho1 E1 phi1 psi1 c1.affHom c1.spin → c1.affHom.base 0 = 0 →
      IsCalibratedAffinePhysicalArrow D2 D3 rho2 E2 phi2 psi2 c2.affHom c2.spin → c2.affHom.base 0 = 0 →
      IsCalibratedAffinePhysicalArrow D3 D4 rho3 E3 phi3 psi3 c3.affHom c3.spin →
      IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cL C1 C4L → IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cR C1 C4R →
      CalibratedAffinePhysicalArrowGermEq D1 D4 (cL.affHom, cL.spin) (h4CompAffHom D3 (h4CompAffHom D2 c1.affHom c2.affHom) c3.affHom, (c3.spin * c2.spin) * c1.spin) →
      CalibratedAffinePhysicalArrowGermEq D1 D4 (cR.affHom, cR.spin) (h4CompAffHom D2 c1.affHom (h4CompAffHom D3 c2.affHom c3.affHom), c3.spin * (c2.spin * c1.spin)) →
      OpPhysicalHomEquivV2 O1 O4 cL cR) ∧
    (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c cL : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt)
      (CtL : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cL.affHom.base 0) rt),
      let D1 := opToCalibratedAffine O1; let D2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) → h4RootSliceStandardAtV1 Ct → (∀ h0 : c.affHom.base 0 = cL.affHom.base 0, h0 ▸ Ct = CtL) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cL Cs CtL →
      CalibratedAffinePhysicalArrowGermEq D1 D2 (cL.affHom, cL.spin) (h4CompAffHom D2 c.affHom (idCalibratedAffineHom D2), 1 * c.spin) →
      OpPhysicalHomEquivV2 O1 O2 cL c) ∧
    (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c cR : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt)
      (CtR : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cR.affHom.base 0) rt),
      let D1 := opToCalibratedAffine O1; let D2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) → h4RootSliceStandardAtV1 Ct → (∀ h0 : c.affHom.base 0 = cR.affHom.base 0, h0 ▸ Ct = CtR) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cR Cs CtR →
      CalibratedAffinePhysicalArrowGermEq D1 D2 (cR.affHom, cR.spin) (h4CompAffHom D1 (idCalibratedAffineHom D1) c.affHom, c.spin * 1) →
      OpPhysicalHomEquivV2 O1 O2 cR c)) ∧
   (∀ {Lam : ℂ} {ι α : Type} [Fintype ι] [Fintype α] {O : IndependentOperatorTuple ι}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {r0 : MPt → ι → H3ModQ → Prop}
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
      IsIndependentOperatorObjectV2 Lam O →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O) rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
      h4RootSliceStandardAtV1 C0 → (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i → r0 0 i q) →
      C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (γ : Type) (fγ : Fintype γ),
        letI := fγ; let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        ∃ (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt)) keepR) (oldR : γ → α),
          IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧ h4SameOriginalRootSliceV1 C0 CR oldR ∧
          CR.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
          IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
          IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
          FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) ∧
          ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central))) ∧
  -- (III.3) H.4 Rooted real-structure equivalence, gauge-change invariance, faithfulness,
  --         Real-diagram lifting, `IsRealLorentzSpin` subgroup, & constructive Lorentz witness.
  ((∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {chartSwap : ι → ι}
      {rbar r : MPt → ι → H3ModQ → Prop}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar),
      IsIndependentOperatorObjectV2 Lam O → let Obar := conjOpTuple O
      (∀ {J_aff : CalibratedAffineHom ι ι} {JOp : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym} {jMod : ι → OpModSec → OpModSec}
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
          IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp TOp TOp ZOp ZOp jMod jMod (fun _ => f1ZOne)) ∧
      (∀ {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym}
          {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {P P' : ι → F1ZSym}
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
          (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r),
          IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 →
          IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff1 JOp2 JOp1 TOp2 TOp1 ZOp2 ZOp1 jMod2 jMod1 (fun i => f1ZAdjoint 0 (P i)) ∧
          (RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P' →
            let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2
            ∃ W_eq : ι → Set F1PhasePt,
              (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
                W_eq i ⊆ opCompDtgt Obar O J_rev1 i (chartSwap i) ∩ opCompDtgt Obar O J_rev2 i (chartSwap i) ∧ f1ZEqOn (W_eq i) (P' i) (P i)) ∧
              (∀ (i : ι) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
                AtlasInChart Obar.OY (Obar.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1' ab2' z') (chartSwap i) →
                atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev1.Vsrc i → atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev2.Vsrc i →
                atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev1.Vtgt (chartSwap i) →
                atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev2.Vtgt (chartSwap i) →
                AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev1.Vsrc J_rev1.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
                AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev2.Vsrc J_rev2.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
                f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i)) t' ∈ W_eq i))) ∧
      (∀ {J_aff1 J_aff2 J_aff3 : CalibratedAffineHom ι ι} {JOp1 JOp2 JOp3 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 TOp3 : ι → ι → F1ZSym}
          {ZOp1 ZOp2 ZOp3 : ι → F1ZSym} {jMod1 jMod2 jMod3 : ι → OpModSec → OpModSec} {P12 P23 : ι → F1ZSym}
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
          (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r)
          (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff3).base 0) r),
          IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 →
          IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 →
          IsRootedOpRealStructureV1 O J_aff3 chartSwap JOp3 TOp3 ZOp3 jMod3 Cbar C3 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P12 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff3 JOp2 JOp3 TOp2 TOp3 ZOp2 ZOp3 jMod2 jMod3 P23 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff3 JOp1 JOp3 TOp1 TOp3 ZOp1 ZOp3 jMod1 jMod3 (fun i => f1ZProd 0 0 (P23 i) (P12 i))) ∧
      (∀ {J_aff : CalibratedAffineHom ι ι} {JOp JOp' : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym}
          {jMod : ι → OpModSec → OpModSec} {P : ι → F1ZSym}
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
          let J_rev := conjCalibratedAffineHom J_aff
          IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C →
          (∀ i y, y ∈ J_rev.Vtgt (chartSwap i) → AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, y)) i →
            atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, y)) i ∈ J_rev.Vsrc i) →
          (∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i)) →
          (∀ i, f1IsSheafLocalOpMap (Obar.UOp i) (opCompDtgt Obar O J_rev i (chartSwap i)) (JOp' i) (opCompPhaseMap Obar J_rev i (chartSwap i))) →
          (∀ i V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Obar.UOp i → IsOpen V_tgt → f1IsConic V_tgt →
            V_tgt ⊆ opCompDtgt Obar O J_rev i (chartSwap i) → Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A → f1ZEqOn V_tgt (JOp' i A) (g5Ad (P i) m (JOp i A))) →
          let TOp' : ι → ι → F1ZSym := fun i j => f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)))
          let ZOp' : ι → F1ZSym := fun i => f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i)
          let jMod' : ι → OpModSec → OpModSec := fun i v => O.modAct 0 (chartSwap i) (P i) (jMod i v)
          IsRootedOpRealStructureV1 O J_aff chartSwap JOp' TOp' ZOp' jMod' Cbar C ∧
          (∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (ZOp' i)) ∧
          (∀ i j, g5IsNormalizedUnitary (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp' i j)) ∧
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' P)) ∧
   (∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {chartSwap : ι → ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym}
      {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {c1 c2 : OpPhysicalComparison ι ι} {rbar r : MPt → ι → H3ModQ → Prop}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c1.affHom.base 0) r)
      (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c2.affHom.base 0) r),
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam (conjOpTuple O) →
      h4HasLocalSkyModuleDataV1 O (c1.affHom.base 0) → h4RootSliceStandardAtV1 C1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ C1 = C2) →
      c1.affHom = conjCalibratedAffineHom J_aff1 → c2.affHom = conjCalibratedAffineHom J_aff2 → c1.spin = c2.spin →
      (∀ i, c1.kOp i (chartSwap i) = JOp1 i ∧ c2.kOp i (chartSwap i) = JOp2 i ∧ c1.FMod i (chartSwap i) = jMod1 i ∧ c2.FMod i (chartSwap i) = jMod2 i) →
      (∀ i j, c1.TOp i j (chartSwap i) (chartSwap j) = TOp1 i j ∧ c2.TOp i j (chartSwap i) (chartSwap j) = TOp2 i j) →
      IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c1 Cbar C1 → IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c2 Cbar C2 →
      (∀ h1 : c1.affHom.base 0 = (conjCalibratedAffineHom J_aff1).base 0, IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar (h1 ▸ C1)) →
      (∀ h2 : c2.affHom.base 0 = (conjCalibratedAffineHom J_aff2).base 0, IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar (h2 ▸ C2)) →
      (RootedOpRealEquivV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 ↔
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff1 J_aff2)) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J1 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J2 →
      (∀ {c1 c2 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
          (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
          (IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → OpPhysicalHomEquivV2 O1 O2 c1 c2 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2) ∧
          (IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2 →
            (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
      (∀ {rhoB : ℝ} {EB : Point → Matrix Index Index ℂ} {phiB psiB : Point → Point} {c cA cB : OpPhysicalComparison ι κ}
          {rbar : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar)
          (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt)
          (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cB.affHom.base 0) rt),
          IsIndependentOperatorObjectV2 Lam (conjOpTuple O1) → h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0) →
          h4RootSliceStandardAtV1 CtA → (∀ h0 : cA.affHom.base 0 = cB.affHom.base 0, h0 ▸ CtA = CtB) →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rhoB EB phiB psiB c.affHom c.spin →
          cA.affHom = h4CompAffHom (opToCalibratedAffine O1) (conjCalibratedAffineHom J1) c.affHom → cA.spin = c.spin →
          cB.affHom = h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2)) (conjCalibratedAffineHom c.affHom) (conjCalibratedAffineHom J2) →
          cB.spin = spinConj c.spin →
          IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cA Cbar1 CtA → IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cB Cbar1 CtB →
          (OpPhysicalHomEquivV2 (conjOpTuple O1) O2 cA cB ↔ IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c))) ∧
   ((IsRealLorentzSpin 1 ∧ IsRealLorentzSpin FullSpinGroup.central ∧ FullSpinGroup.central ≠ 1 ∧
      (∀ A B, IsRealLorentzSpin A → IsRealLorentzSpin B → IsRealLorentzSpin (A * B)) ∧
      (∀ A, IsRealLorentzSpin A → IsRealLorentzSpin A⁻¹) ∧ (∀ A, IsRealLorentzSpin A ↔ spinConj A = A)) ∧
    (∃ (J_U J_cU : F1ZSym → F1ZSym) (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm), let W := g1ConeDom Set.univ
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧ f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧ g5SatisfiesRealModSquare W W j_cU j_U Z_cU ∧
      (∀ q ∈ f1ConicSector, EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧
        EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
      ∃ q ∈ f1ConicSector, Z_U (-1) q.1 q.2 ≠ 0 ∧ g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠ f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
        j_U g1ModGen 1 ![0, 0] 1 ≠ 0) ∧
    (g5RulingSwapMatrix.det = -1 ∧ g5IsCompatibleLorentzPhase Complex.I ∧ f1CalibratedConePt ∈ g5RealConeLocus ∧
      realLorentzMatrix 1 = 1 ∧ realLorentzMatrix FullSpinGroup.central = 1 ∧ IsSOPlus13 (realLorentzMatrix FullSpinGroup.central)))) ∧
  -- (III.4) H.4 `O_flat` (`Λ = 0`) inhabitation of full `IsRootedOpRealStructureV1`, conjugation
  --         functor, unconditional global existence lift for all `Λ : ℝ` (rooted `(O, C0)`,
  --         zero-`C0`, and fully-linked `IsLorentzRealRecordPair` corollary), global transport &
  --         gauge-uniqueness, moving-point real-compatible composition retaining central Spin
  --         `(-1, -1)`, and fiberwise passive-base / `H1BoundedIndependentFamilyRelativeV1` lifts.
  ((∃ (O_flat : IndependentOperatorTuple P1P1Chart) (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart)
      (JOp : P1P1Chart → F1ZSym → F1ZSym) (TOp : P1P1Chart → P1P1Chart → F1ZSym)
      (ZOp : P1P1Chart → F1ZSym) (jMod : P1P1Chart → OpModSec → OpModSec) (comp_flat : OpPhysicalComparison P1P1Chart P1P1Chart),
      let Obar := conjOpTuple O_flat; let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
      let keep : MPt → P1P1Chart → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i
      let keepBar : MPt → P1P1Chart → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Obar.modDom 0 i
      ∃ (Cbar_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => Obar) (fun _ => (0 : MPt)) keepBar)
        (C_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => O_flat) (fun _ => (conjCalibratedAffineHom J_aff).base 0) keep),
        (conjCalibratedAffineHom J_aff).base 0 = 0 ∧ IsIndependentOperatorObjectV2 0 O_flat ∧ IsIndependentOperatorObjectV2 0 Obar ∧
        h4RootSliceStandardAtV1 Cbar_flat ∧ h4RootSliceStandardAtV1 C_flat ∧
        (∀ a : P1P1Chart, Cbar_flat.index a = a ∧ C_flat.index a = a ∧
          Cbar_flat.X a = Set.univ ∧ C_flat.X a = Set.univ ∧
          Cbar_flat.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_flat.V a}) ∧
        Cbar_flat.flat 0 ((false, false), false) f1CalibratedConePt = Obar.coneFrame 0 ∧
        C_flat.flat 0 ((false, false), false) f1CalibratedConePt = O_flat.coneFrame 0 ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
          Cbar_flat.flat 0 I z = star (C_flat.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (∀ (a : P1P1Chart) (q : H3ModQ),
          (Cbar_flat.line a).frame.line (0, q) 1 =
            star ((C_flat.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (a : P1P1Chart) (s : MPt) (v : OpModSec),
          Cbar_flat.standard a s v = opModSecConj (C_flat.standard a 0 (opModSecConj v))) ∧
        IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp jMod Cbar_flat C_flat ∧
        comp_flat.affHom = conjCalibratedAffineHom J_aff ∧ comp_flat.spin = 1 ∧
        (∀ i, comp_flat.kOp i (chartSwap i) = JOp i ∧ comp_flat.FMod i (chartSwap i) = jMod i) ∧
        (∀ i j, comp_flat.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
        (∀ h_eq : comp_flat.affHom.base 0 = (conjCalibratedAffineHom J_aff).base 0,
          IsRootedOpPhysicalComparisonV1 Obar O_flat 1 (fun _ => 1) id id comp_flat Cbar_flat (h_eq.symm ▸ C_flat)) ∧
        (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar_flat C_flat)) ∧
   ((∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}, IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)) ∧
    (∀ {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι} {r0 : MPt → ι → H3ModQ → Prop}
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      h4RootSliceStandardAtV1 C0 →
      (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ), P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
        (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
        (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
        letI := fγ; let Rbar := conjOpTuple R
        let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
        ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep) (old : γ → α),
          (∀ a : γ, (0 : MPt) ∈ C0.X (old a)) ∧ (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
          IsOpFiniteRefinementV2 O R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧ h_to.base = id ∧ h_from.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O) (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
            (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O)) (h4CompAffHom (opToCalibratedAffine O) h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
          h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
          (∀ a : γ, Cbar.index a = C.index a ∧ C0.index (old a) = ref (C.index a) ∧ Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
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
          comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
          (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
          (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
          (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
            IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
          (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C)) ∧
    (∀ {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField},
      IsIndependentOperatorObjectV2 (Λ : ℂ) O → CalibratedAffineRecovers (opToCalibratedAffine O) g →
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
      ∃ J_aff : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)) ∧
   -- Global transport + moving-point real-compatible composition (with central Spin) + fiberwise
   -- `H1BoundedIndependentFamilyRelativeV1` lifts.
   ((∀ {Λ : ℝ} {ι κ α₁ β₁ β₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype β₂]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {J_aff1 : CalibratedAffineHom ι ι} {c1 : ι → ι}
      {JOp1 : ι → F1ZSym → F1ZSym} {TOp1 : ι → ι → F1ZSym} {ZOp1 : ι → F1ZSym} {jMod1 : ι → OpModSec → OpModSec}
      {c12 : OpPhysicalComparison ι κ} {c21 : OpPhysicalComparison κ ι} {rbar1 r1 : MPt → ι → H3ModQ → Prop} {r2_0 : MPt → κ → H3ModQ → Prop}
      (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar1)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O1) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r1)
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2) (fun _ => (0 : MPt)) r2_0),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O1 → IsIndependentOperatorObjectV2 (Λ : ℂ) O2 →
      IsRootedOpRealStructureV1 O1 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 Cbar1 C1 →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) c12.affHom →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) c21.affHom →
      (fun x => c21.affHom.base (c12.affHom.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      (fun x => c12.affHom.base (c21.affHom.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      h4RootSliceStandardAtV1 C2_0 →
      (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (j : κ) (q : H3ModQ), P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1) ∧ r2_0 0 j q) →
      let J_aff2 : CalibratedAffineHom κ κ := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O1)) (h4CompAffHom (opToCalibratedAffine O1) c21.affHom J_aff1) (conjCalibratedAffineHom c12.affHom)
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J_aff2 ∧
      (IsRealLorentzSpin c12.spin → IsRealCompatibleOpComparisonV1 O1 O2 J_aff1 J_aff2 c12) ∧
      (IsRealLorentzSpin c21.spin → IsRealCompatibleOpComparisonV1 O2 O1 J_aff2 J_aff1 c21) ∧
      ∃ (n : ℕ) (R2 : IndependentOperatorTuple (Fin n)) (ref2 : Fin n → κ) (chartSwap2 : Fin n → Fin n)
        (h_to2 : CalibratedAffineHom κ (Fin n)) (h_from2 : CalibratedAffineHom (Fin n) κ) (J_aff_R2 : CalibratedAffineHom (Fin n) (Fin n))
        (JOp2 : Fin n → F1ZSym → F1ZSym) (TOp2 : Fin n → Fin n → F1ZSym) (ZOp2 : Fin n → F1ZSym) (jMod2 : Fin n → OpModSec → OpModSec)
        (comp_R2 : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
        letI := fγ; let R2bar := conjOpTuple R2
        let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.modDom 0 a
        let keep2Bar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2bar.modDom 0 a
        ∃ (Cbar_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2bar) (fun _ => (0 : MPt)) keep2Bar)
          (C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => (conjCalibratedAffineHom J_aff_R2).base 0) keep2) (old2 : γ → β₂),
          (∀ a : γ, (0 : MPt) ∈ C2_0.X (old2 a)) ∧
          (conjCalibratedAffineHom J_aff_R2).base 0 = 0 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R2 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R2bar ∧
          IsOpFiniteRefinementV2 O2 R2 ref2 ∧
          (∀ i, chartSwap2 (chartSwap2 i) = i) ∧
          h_to2.base = id ∧ h_from2.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine R2) h_to2 ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R2) (opToCalibratedAffine O2) h_from2 ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O2) (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine R2) h_to2 h_from2)
            (idCalibratedAffineHom (opToCalibratedAffine O2)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (opToCalibratedAffine R2)
            (h4CompAffHom (opToCalibratedAffine O2) h_from2 h_to2)
            (idCalibratedAffineHom (opToCalibratedAffine R2)) ∧
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R2) J_aff_R2 ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2
            (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2)) (h4CompAffHom (opToCalibratedAffine O2) h_from2 J_aff2) (conjCalibratedAffineHom h_to2)) ∧
          h4RootSliceStandardAtV1 Cbar_R2 ∧ h4RootSliceStandardAtV1 C_R2 ∧
          (∀ a : γ, Cbar_R2.index a = C_R2.index a ∧ C2_0.index (old2 a) = ref2 (C_R2.index a) ∧
            Cbar_R2.X a = Set.univ ∧ C_R2.X a = Set.univ ∧
            Cbar_R2.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_R2.V a}) ∧
          h4SameOriginalRootSliceV1 C2_0 C_R2 old2 ∧
          (∀ (a : γ) (s : MPt) (q : H3ModQ),
            (C_R2.line a).frame.line (s, q) = (C2_0.line (old2 a)).frame.line (0, q)) ∧
          (∃ lam : ℂ, lam ≠ 0 ∧ ∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt),
            C_R2.flat s I z = lam * C2_0.flat 0 I z) ∧
          (C2_0.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
            ∀ (s : MPt), C_R2.flat s = C2_0.flat 0) ∧
          Cbar_R2.flat 0 ((false, false), false) f1CalibratedConePt = R2bar.coneFrame 0 ∧
          C_R2.flat 0 ((false, false), false) f1CalibratedConePt = R2.coneFrame 0 ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar_R2.flat 0 I z = star (C_R2.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          (∀ (a : γ) (q : H3ModQ),
            (Cbar_R2.line a).frame.line (0, q) 1 =
              star ((C_R2.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
          (∀ (a : γ) (s : MPt) (v : OpModSec),
            Cbar_R2.standard a s v = opModSecConj (C_R2.standard a 0 (opModSecConj v))) ∧
          (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar_R2.X a) (p : (ℂ × ℂ) × ℂ)
            (hp : p ∈ h1SymbolCone (Cbar_R2.V a))
            (v : H1RootGermRepV1 R2bar 0 (Cbar_R2.index a) p),
            v.W ⊆ h1SymbolCone (Cbar_R2.V a) →
            h1GermAngularReadV1 (Cbar_R2.line a) s hs p hp (Quot.mk _ v) =
              star ((C_R2.line a).frame.line
                (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
                opModPrincipal 0 (C_R2.standard a 0 (opModSecConj v.rep.val))
                  (conjAngular p.1) (star p.2))) ∧
          IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2 jMod2 Cbar_R2 C_R2 ∧
          comp_R2.affHom = conjCalibratedAffineHom J_aff_R2 ∧ comp_R2.spin = 1 ∧
          (∀ i, comp_R2.kOp i (chartSwap2 i) = JOp2 i ∧ comp_R2.FMod i (chartSwap2 i) = jMod2 i) ∧
          (∀ i j, comp_R2.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2 i j) ∧
          (∀ h_eq : comp_R2.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2).base 0,
            IsRootedOpPhysicalComparisonV1 R2bar R2 1 (fun _ => 1) id id comp_R2 Cbar_R2 (h_eq.symm ▸ C_R2)) ∧
          (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2 (fun i v => opModSmul s (jMod2 i v)) Cbar_R2 C_R2) ∧
          (∀ {J_aff_R2' : CalibratedAffineHom (Fin n) (Fin n)} {JOp2' : Fin n → F1ZSym → F1ZSym} {TOp2' : Fin n → Fin n → F1ZSym}
            {ZOp2' : Fin n → F1ZSym} {jMod2' : Fin n → OpModSec → OpModSec} {comp_R2' : OpPhysicalComparison (Fin n) (Fin n)}
            (C_R2' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => (conjCalibratedAffineHom J_aff_R2').base 0) keep2),
            (∀ h0 : (conjCalibratedAffineHom J_aff_R2).base 0 = (conjCalibratedAffineHom J_aff_R2').base 0, h0 ▸ C_R2 = C_R2') →
            IsRootedOpRealStructureV1 R2 J_aff_R2' chartSwap2 JOp2' TOp2' ZOp2' jMod2' Cbar_R2 C_R2' →
            comp_R2'.affHom = conjCalibratedAffineHom J_aff_R2' → comp_R2'.spin = 1 →
            (∀ i, comp_R2'.kOp i (chartSwap2 i) = JOp2' i ∧ comp_R2'.FMod i (chartSwap2 i) = jMod2' i) →
            (∀ i j, comp_R2'.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2' i j) →
            (∀ h_eq' : comp_R2'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2').base 0,
              IsRootedOpPhysicalComparisonV1 R2bar R2 1 (fun _ => 1) id id comp_R2' Cbar_R2 (h_eq'.symm ▸ C_R2')) →
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2 J_aff_R2' →
            ∃ P : Fin n → F1ZSym,
              RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P ∧
              ∀ P' : Fin n → F1ZSym,
                RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P' →
                let J_rev := conjCalibratedAffineHom J_aff_R2
                let J_rev' := conjCalibratedAffineHom J_aff_R2'
                ∃ W_eq : Fin n → Set F1PhasePt,
                  (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
                    W_eq i ⊆ opCompDtgt R2bar R2 J_rev i (chartSwap2 i) ∩
                      opCompDtgt R2bar R2 J_rev' i (chartSwap2 i) ∧
                    f1ZEqOn (W_eq i) (P' i) (P i)) ∧
                  (∀ (i : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ)
                      (t' : ℂ), t' ≠ 0 →
                    AtlasInChart R2bar.OY (R2bar.Q 0 ab1 ab2 z) i →
                    AtlasInChart R2.OY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) →
                    atlasCoord R2bar.phiY (R2bar.Q 0 ab1 ab2 z) i ∈ J_rev.Vsrc i →
                    atlasCoord R2bar.phiY (R2bar.Q 0 ab1 ab2 z) i ∈ J_rev'.Vsrc i →
                    atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev.Vtgt (chartSwap2 i) →
                    atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev'.Vtgt (chartSwap2 i) →
                    AtlasMapsTo R2bar.OY R2bar.phiY R2.OY R2.phiY J_rev.Vsrc J_rev.f
                      (R2bar.Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
                    AtlasMapsTo R2bar.OY R2bar.phiY R2.OY R2.phiY J_rev'.Vsrc J_rev'.f
                      (R2bar.Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
                    f1ContactToPhase (atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i)) t' ∈
                      W_eq i))) ∧
    (∀ {Lam : ℂ} {ι κ μ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {O3 : IndependentOperatorTuple μ}
      {rho2 rho3 rho13 : ℝ} {E2 E3 E13 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 phi13 psi13 : Point → Point}
      {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ} {J3 : CalibratedAffineHom μ μ}
      {c12 : OpPhysicalComparison ι κ} {c23 : OpPhysicalComparison κ μ} {c13 : OpPhysicalComparison ι μ} (Ω₂ : Set MPt) (W2 : κ → Set P9Pt),
      let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2; let C3 := opToCalibratedAffine O3
      let C2b := conjCalibratedAffineTuple C2; let C3b := conjCalibratedAffineTuple C3; let x2 : MPt := c12.affHom.base 0
      let hL23 : CalibratedAffineHom κ μ := h4CompAffHom C3 c23.affHom J3
      let hR23 : CalibratedAffineHom κ μ := h4CompAffHom C2b J2 (conjCalibratedAffineHom c23.affHom)
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsIndependentOperatorObjectV2 Lam O3 →
      IsCalibratedAffineRealityInvolution C1 J1 → IsCalibratedAffineRealityInvolution C2 J2 → IsCalibratedAffineRealityInvolution C3 J3 →
      IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 c12.affHom c12.spin →
      IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 c23.affHom c23.spin →
      IsCalibratedAffinePhysicalArrow C1 C3 rho13 E13 phi13 psi13 c13.affHom c13.spin →
      IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c12 → IsRealCompatibleOpComparisonV1 O2 O3 J2 J3 c23 →
      c13.spin = c23.spin * c12.spin → CalibratedAffineComparisonGermEq C1 C3 c13.affHom (h4CompAffHom C2 c12.affHom c23.affHom) →
      IsOpen Ω₂ → IsPreconnected Ω₂ → (0 : MPt) ∈ Ω₂ → x2 ∈ Ω₂ → AnalyticOnNhd ℂ hL23.base Ω₂ → AnalyticOnNhd ℂ hR23.base Ω₂ →
      IsAtlasNbhd C2.U C2.O C2.phi W2 {p | ∃ ab1 ab2 z, p = C2.Q x2 ab1 ab2 z} →
      (∀ p : κ × P9Pt, AtlasIn C2.O C2.phi W2 p → AtlasIn C2.O C2.phi hL23.Vsrc p ∧ AtlasIn C2.O C2.phi hR23.Vsrc p) →
      (∀ (p : κ × P9Pt) (q : μ × P9Pt), AtlasIn C2.O C2.phi W2 p →
        (AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hL23.Vsrc hL23.f p q ↔ AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hR23.Vsrc hR23.f p q)) →
      (∀ (i i2 : κ) (j : μ) (y y2 : P9Pt), y ∈ hL23.Vsrc i → y2 ∈ hR23.Vsrc i2 → AtlasIn C2.O C2.phi W2 (i, y) →
        AtlasSame C2.O C2.phi (i, y) (i2, y2) → AtlasInChart C3b.O (hL23.f (i, y)) j → AtlasInChart C3b.O (hR23.f (i2, y2)) j →
        hR23.unit i2 j y2 * C2.c i i2 y = hL23.unit i j y ∧ (hR23.unit i2 j y2)⁻¹ * C2.a i i2 y + hR23.shift i2 j y2 = hL23.shift i j y) →
      IsAtlasNbhd C3.U C3.O C3.phi J3.Vsrc {p | ∃ ab1 ab2 z, p = C3.Q (c13.affHom.base 0) ab1 ab2 z} →
      let c13_cent : OpPhysicalComparison ι μ := { c13 with spin := FullSpinGroup.central * c13.spin }
      IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13 ∧ IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13_cent ∧
      FullSpinGroup.central ≠ 1 ∧ ¬ OpPhysicalHomEquivV2 O1 O3 c13 c13_cent) ∧
    (∀ {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites)
      (p : H1PassiveParameterV1 k) (Λ_r : ℝ), p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R → L p.1 p.2 = (Λ_r : ℂ) →
      (∀ J_p : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p →
        ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
          (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι) (chartSwap_p : Fin n → Fin n)
          (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι) (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
          (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym) (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec)
          (comp_p : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
          letI := fγ; let RpBar := conjOpTuple R_p
          let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c
          let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ RpBar.modDom 0 c
          ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => RpBar) (fun _ => (0 : MPt)) keepPBar)
            (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R_p) (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) keepP) (old_p : γ → α),
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
            (conjCalibratedAffineHom J_aff_p).base 0 = 0 ∧
            IsIndependentOperatorObjectV2 (Λ_r : ℂ) R_p ∧
            IsIndependentOperatorObjectV2 (Λ_r : ℂ) RpBar ∧
            IsOpFiniteRefinementV2 (O p.1 p.2) R_p ref_p ∧
            (∀ i, chartSwap_p (chartSwap_p i) = i) ∧ h_to_p.base = id ∧ h_from_p.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine R_p) h_to_p ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O p.1 p.2)) h_from_p ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine (O p.1 p.2))
              (h4CompAffHom (opToCalibratedAffine R_p) h_to_p h_from_p)
              (idCalibratedAffineHom (opToCalibratedAffine (O p.1 p.2))) ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (opToCalibratedAffine R_p)
              (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p h_to_p)
              (idCalibratedAffineHom (opToCalibratedAffine R_p)) ∧
            IsCalibratedAffineRealityInvolution (opToCalibratedAffine R_p) J_aff_p ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
              (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2))) (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p J_p) (conjCalibratedAffineHom h_to_p)) ∧
            (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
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
              IsRootedOpPhysicalComparisonV1 RpBar R_p 1 (fun _ => 1) id id comp_p Cbar_p (h_eq.symm ▸ C_p)) ∧
            (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p)) ∧
      (∀ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
        IsLorentzRealRecordPair (Λ_r : ℂ) (germPlusRecord (Λ_r : ℂ) g) (germMinusRecord (Λ_r : ℂ) g) →
        ∃ J_p : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p)))) ∧
  -- (III.5) H.4 Card 1D2b: common-refinement restriction compatibility & cross-refinement descent,
  --         unconditional moving full-spin lift & explicit `Equiv` bijection `QRootedOpRef ≃ QCalAff`
  --         (retaining central Spin `(-1, -1)` separation), quotient composition naturality,
  --         universal direct quantizer `Q(C)`, universal fixed-mark rooted counit, and constructive
  --         operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`.
  (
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
          (h4CompAffHom C2 h12' h23, s23 * s12'))) ∧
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
           ∀ z : QRootedOpRefO, eQ (Φ_op z) = Φ_cal (eO z)))))
  )

end ProjectiveTwistorEinsteinGerms.Cards

end
