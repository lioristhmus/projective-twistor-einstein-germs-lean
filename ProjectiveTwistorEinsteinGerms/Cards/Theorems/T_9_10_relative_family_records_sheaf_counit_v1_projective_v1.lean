module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_projective_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Relative-Family Records, Prescribed-Sheaf Root Lift, and All-Weyl / `Λ = 0` Realization (`T_9_10_relative_family_records_sheaf_counit_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports), universally quantified over ANY
presentation `P` and rooted source selection `pick : SameRootedSourceSelection P` satisfying
`HasSameRootedOriginalUnit`, `HasSameRootedIndependentCounit`, and
`HasSameRootedRetainedIndependentCounit`:

1. **Relative Bounded Independent Operator Family (`H1BoundedIndependentFamilyRelativeV1`)**:
   yields `P_open`, `H1RelativeContactSkyCoordinatesV1`, open `Ω ⊇ a.retained ×ˢ closedBall 0 Rrad`,
   common ball `ball 0 r`, jointly holomorphic symmetric nondegenerate Einstein metric `G`
   (`G (s, 0) = η`, unique germ at `0`), analytic `Λ`, complete holomorphic curvature records
   `Up, Um` with uniform factorial bounds & convergent Čech encoders, AND for every retained fibre
   `u ∈ a.retained ×ˢ closedBall 0 Rrad`, delivers `HasSameRootedIndependentCounitAt P pick (L u.1 u.2)
   (O u.1 u.2) (fun _ => 0) R_old` (keeping `R.base.rootAtlas` at `(u, 0)`) and identifies its
   decoded Einstein germ `g` with `fun x => G (u, x)` as a germ at `0` (hence identical
   `germPlusRecord`, `germMinusRecord`, and `normalProlongationLambda = L u.1 u.2`).

2. **Family Prescribed Root Sheaf Calibration (`H1FamilyPrescribedRootSheafCoordinatesV1`, no
   pre-cooked `rootAtlas`)**: lifts `χ` to a finite `H1SlitProjectiveCalibrationAtlasV1` with
   compact `rootCore`, actual chosen straightenings, jointly analytic unit generators, uniform
   margins, flat cone trivialization `A.flat`, exact angular/square/base-frame/slit readback, AND
   for every fibre `s₀ ∈ P_site` with `x s₀ = 0`, `IsIndependentOperatorObjectV2 Λ (O s₀)` whose
   marked sky is covered by `K` at `s₀`, supplies `HasSameRootedIndependentCounitAt P pick Λ
   (O s₀) (fun _ => 0) R_old` on the fibre restriction `R_old` of `A` at `s₀` using the same `(P, pick)`.

3. **Explicit `Λ = 0` and Pure-Chiral / All-Weyl (Petrov) Original-to-Operator Realization**:
   explicitly realizes `pick.operator` as admitted `IsIndependentOperatorObjectV2 Λ out.tuple`
   for every original input at every `Λ : ℂ` (including `Λ = 0`), and across pure self-dual
   (`Ψ⁻ = 0`, arbitrary `Ψ⁺ = U₀`), pure anti-self-dual (`Ψ⁺ = 0`, arbitrary `Ψ⁻ = V₀`), arbitrary
   mixed `(U₀, V₀)` Petrov types at every `Λ : ℂ` (including `Λ = 0`), and the `Λ = 0` flat
   Minkowski limit `flatMetricField`, with zero division by `Λ` or Weyl determinants.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Universal Theorem 9.10 H.1 relative-family record/counit integration, family prescribed-root
sheaf lift to fibre counits (without pre-cooked `rootAtlas`), and explicit `Λ = 0` / pure-chiral /
all-Weyl-type operator realization for any `(P, pick)` satisfying unit and counits. -/
def T_9_10_relative_family_records_sheaf_counit_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasSameRootedIndependentCounit P pick →
    HasSameRootedRetainedIndependentCounitProjective P pick →
    -- Clause (1): Relative bounded independent operator family -> joint holomorphic metric,
    -- complete holomorphic curvature records, Čech encoders, and retained-fibre counit identification
    (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C)
      (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
      (sites : Set (H1PassivePointV1 k))
      (R : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
      let B := R.param
      let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
      let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
      let Λ := fun s : H1PassiveParameterV1 k => L s.1 s.2
      let Qh := h1CanonicalHomogeneousSkyV1 O
      ∃ P_open : Set (H1PassivePointV1 k),
        IsOpen P_open ∧ R.base.pointCore ⊆ P_open ∧ P_open ⊆ R.skyParent ∧
        H1RelativeContactSkyCoordinatesV1 B P_open Cf Qh ∧
        ∃ (Ω : Set (H1PassiveParameterV1 k)) (r : ℝ)
          (G : H1PassiveParameterV1 k × MPt → Matrix Index Index ℂ) (Cbd R₀ : ℝ),
          let Up := fun t : H1PassiveParameterV1 k => germPlusRecord (Λ t) (fun x => G (t, x))
          let Um := fun t : H1PassiveParameterV1 k => germMinusRecord (Λ t) (fun x => G (t, x))
          IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball (0 : MPt) r ⊆ P_open ∧
          (∀ j l, AnalyticOnNhd ℂ (fun p => G p j l) (Ω ×ˢ Metric.ball (0 : MPt) r)) ∧
          (∀ p ∈ Ω ×ˢ Metric.ball (0 : MPt) r, (G p).det ≠ 0 ∧ ∀ j l, G p j l = G p l j) ∧
          AnalyticOnNhd ℂ Λ Ω ∧
          (∀ s ∈ Ω,
            G (s, 0) = FixedTangent.metric ∧
            CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧
            IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧
            ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g →
              (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g) ∧
          0 < Cbd ∧ 0 < R₀ ∧
          (∀ t ∈ Ω, ∀ n : ℕ,
            residueEvNormPlus n (Up t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
            residueEvNormMinus n (Um t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
          (∀ n a' j : ℕ,
            AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a' j) Ω ∧
            AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a' j) Ω) ∧
          (∀ (g' : H1PassiveParameterV1 k → MetricField),
            (∀ t ∈ Ω, CalibratedAffineRecovers (Cf t) (g' t)) →
            ∀ t ∈ Ω, (Up =ᶠ[𝓝 t] fun q => germPlusRecord (Λ q) (g' q)) ∧
              (Um =ᶠ[𝓝 t] fun q => germMinusRecord (Λ q) (g' q))) ∧
          (∀ (m : ℕ) (e : (Fin m → ℂ) ≃L[ℂ] H1PassiveParameterV1 k),
            let T := e ⁻¹' Ω
            IsResidueHoloPlusFamily m T (fun t => Up (e t)) ∧
            IsResidueHoloMinusFamily m T (fun t => Um (e t)) ∧
            ∃ δ ρ : ℝ,
              IsCechBoundedFamily m T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧
              IsCechBoundedFamily m T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
              ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
                HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p)
                  (residueEncoderPlus (Up (e t)) p) ∧
                HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p)
                  (residueEncoderMinus (Um (e t)) p)) ∧
          ∀ u ∈ K,
            (u, (0 : MPt)) ∈ R.base.pointCore ∧
            IsIndependentOperatorObjectV2 (Λ u) (O u.1 u.2) ∧
            normalProlongationLambda (fun x => G (u, x)) (fun _ => 1) 0 = Λ u ∧
            ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0,
              h4EndpointKeepsRootAtlasV1 R.base.rootAtlas (u, 0) K_ep ∧
              let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α)
                  (fun _ : MPt => O u.1 u.2) (fun _ => 0) :=
                { index := K_ep.atlas.index
                  X := K_ep.atlas.X
                  V := K_ep.atlas.V
                  open_base := K_ep.atlas.open_base
                  open_angle := K_ep.atlas.open_angle
                  standard := K_ep.atlas.standard
                  line := K_ep.atlas.line
                  lift := K_ep.atlas.lift
                  flat := K_ep.atlas.flat
                  flat_iso := K_ep.atlas.flat_iso
                  square := K_ep.atlas.square
                  angular := K_ep.atlas.angular }
              SameSourceOldStraightening R_old ∧
              SameSourceOldAngularCover R_old ∧
              R_old.flat 0 ((false, false), false) f1CalibratedConePt = (O u.1 u.2).coneFrame 0 ∧
              HasSameRootedIndependentCounitAt P pick (Λ u) (O u.1 u.2) (fun _ => 0) R_old ∧
              ∀ g : MetricField, CalibratedAffineRecovers (Cf u) g →
                (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g ∧
                germPlusRecord (Λ u) g = Up u ∧
                germMinusRecord (Λ u) g = Um u ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ u) ∧
    -- Clause (2): Family prescribed root sheaf calibration lift (NO pre-cooked rootAtlas)
    -- -> finite slit calibration atlas + fibre rooted counit on the same (P, pick)
    (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι]
      {P_site : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
      {K : ι → Set (B × H3ModQ)}
      (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P_site O x K),
      ∃ (anchor : ∀ (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 →
          H1RootGermV1 (O s) (x s) i p ≃ H1RootGermV1 (O s) (x s) i (p.1, 1))
        (α : Type) (finite : Fintype α),
        letI := finite
        ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i))
          (rootCore : α → Set (B × H3ModQ))
          (localGenerator : α → B → OpModSec),
          (∀ s i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 (O s) (x s) i p),
            ∃ h : (p.1, (1 : ℂ)) ∈ v.W,
              anchor s i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
          (∀ c, A.X c ⊆ P_site) ∧
          (∀ c, IsCompact (rootCore c)) ∧
          (∀ c, rootCore c ⊆ K (A.index c) ∩ (A.X c ×ˢ A.V c)) ∧
          (∀ i p, p ∈ K i → ∃ c, A.index c = i ∧ p ∈ rootCore c) ∧
          (∀ c s, s ∈ A.X c →
            ∃ (q : ℂ × ℂ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
              (straight : F1ZSym → F1ZSym) (inv : OpModSec → OpModSec),
              H1ChosenStraighteningV1 (O s) (x s) (A.index c) q (A.V c) rZ rTheta
                phase straight (A.standard c s) inv) ∧
          (∀ c s, s ∈ A.X c → opModIsAnalytic 0 (h1SymbolCone (A.V c)) (localGenerator c s)) ∧
          (∀ c, h4JointModuleFamilyV1 (A.X c) (A.V c) 0
            (fun s => A.standard c s (localGenerator c s))) ∧
          (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c,
            opModPrincipal 0 (A.standard c s (localGenerator c s)) (q 0, q 1) 1 ≠ 0) ∧
          (∀ c s, s ∈ A.X c → ∀ q ∈ A.V c,
            χ.symbol s (A.index c) (q 0, q 1) (localGenerator c s) = 1) ∧
          (∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
            ∀ c p, p ∈ rootCore c →
              let C := (A.line c).frame
              lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧
              lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧
              lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi) ∧
          g4IsRelConeLocalSystemIso P_site (fun s => (O s).coneLocSys (x s))
            g4TrivialRelConeLocalSystem A.flat ∧
          (∀ s ∈ P_site, A.flat s ((false, false), false) f1CalibratedConePt = (O s).coneFrame (x s)) ∧
          (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c))
            (v : H1RootGermV1 (O s) (x s) (A.index c) p),
            h1GermAngularReadV1 (A.line c) s hs p hp v =
              h1GermAngularReadV1 (A.line c) s hs (p.1, 1) ⟨hp.1, one_ne_zero⟩
                (anchor s (A.index c) p hp.2 v)) ∧
          (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c))
            (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
            h1GermAngularReadV1 (A.line c) s hs p hp (Quot.mk _ v) =
              χ.symbol s (A.index c) p.1 v.rep.val ∧
            (A.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) =
              (χ.square s (A.index c) (h1ProjectiveAngleV1 p) : ℂ) ∧
            (A.line c).frame.baseFrame s =
              (O s).baseCanonFactor χ.baseChart (A.index c) (x s) * (χ.baseCoordinate s : ℂ)) ∧
          (∀ c s (hs : s ∈ A.X c) (I : F1ConeCoverIdx) (z : F1QuadricPt),
            I.1 = (O s).modPatch (A.index c) → z ∈ f1SkyConeSlitDom I →
            let p := h1RootOpMarkV1 I z
            ∀ (hp : p ∈ h1SymbolCone (A.V c))
              (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
              h1GermSlitReadV1 (A.line c) s hs (A.flat s) I z hp (Quot.mk _ v) =
                χ.symbol s (A.index c) p.1 v.rep.val *
                  h1ProjectiveFlatReadV1 (A.flat s) I z) ∧
          ∀ (s₀ : B) (Λ : ℂ),
            s₀ ∈ P_site → x s₀ = 0 →
            IsIndependentOperatorObjectV2 Λ (O s₀) →
            (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i : ι,
              let τ := (O s₀).modPatch i
              (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
              let w := p1p1Coord (a, b) τ q
              (s₀, (![w.1, w.2] : H3ModQ)) ∈ K i) →
            ∃ R_old : H1LocalSlitProjectiveCalibrationV1 (α := α)
                (fun _ : MPt => O s₀) (fun _ => (0 : MPt)),
              (∀ c, R_old.index c = A.index c) ∧
              (∀ c, (0 : MPt) ∈ R_old.X c ↔ s₀ ∈ A.X c) ∧
              (∀ c, R_old.V c = A.V c) ∧
              (∀ c, R_old.standard c 0 = A.standard c s₀) ∧
              (∀ c q, (R_old.line c).frame.line (0, q) = (A.line c).frame.line (s₀, q)) ∧
              (∀ c q, (R_old.line c).frame.relativeSquare (0, q) =
                (A.line c).frame.relativeSquare (s₀, q)) ∧
              (∀ c, (R_old.line c).frame.baseFrame 0 = (A.line c).frame.baseFrame s₀) ∧
              R_old.flat 0 = A.flat s₀ ∧
              SameSourceOldStraightening R_old ∧
              SameSourceOldAngularCover R_old ∧
              R_old.flat 0 ((false, false), false) f1CalibratedConePt = (O s₀).coneFrame 0 ∧
              HasSameRootedIndependentCounitAt P pick Λ (O s₀) (fun _ => 0) R_old) ∧
    -- Clause (3): Explicit Λ = 0 & pure-chiral / all-Weyl (Petrov) realization via pick.operator
    ((∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a),
        let a₀ := singleGenerationInput Λ a
        let ha₀ := sameRootedSingleInput Λ a ha
        ∃ (u : SameSourceAnalyticRequest P a₀)
          (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 Λ out.tuple ∧
          h4HasOrder0SymbolLaw out.tuple ∧
          IsCalibratedAffineObject Λ (opToCalibratedAffine out.tuple) ∧
          ∃ g : MetricField,
            CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
            IsMarkedEinsteinGerm Λ g ∧
            normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
            germPlusRecord Λ g = generationPlus a ∧
            germMinusRecord Λ g = generationMinus a ∧
            ∀ δ' ρ' : ℝ, IsOriginalInput (germInput Λ g δ' ρ') →
              OriginalInputEquiv (germInput Λ g δ' ρ') a) ∧
     (∀ (Λ : ℂ) (U₀ : Spinor.FreePlus ℂ 0) (V₀ : Spinor.FreeMinus ℂ 0),
        -- (3i) Pure self-dual axis (Ψ⁻ = 0, arbitrary Ψ⁺ = U₀) at all Λ ∈ ℂ (incl. Λ = 0)
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germPlusRecord Λ h 0 = U₀ ∧ (∀ r : ℕ, germPlusRecord Λ h (r + 1) = 0) ∧
          IsPurePositiveChiralRecord Λ h ∧ IsSelfDualWeylOn Λ h ρ E ∧
          (∀ A B C D : SpinIndex,
            positiveWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
          ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
            IsPurePositiveInput (germInput Λ h δ ρ_in) ∧
            let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
            let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
            ∃ (u : SameSourceAnalyticRequest P a₀)
              (v : SameSourceOverlapRequest u.Tc)
              (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 h0
              IsIndependentOperatorObjectV2 Λ out.tuple ∧
              h4HasOrder0SymbolLaw out.tuple ∧
              ∃ g : MetricField,
                CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
                IsMarkedEinsteinGerm Λ g ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
                IsPurePositiveChiralRecord Λ g ∧
                germPlusRecord Λ g = germPlusRecord Λ h ∧
                germMinusRecord Λ g = germMinusRecord Λ h ∧
                FixedMarkIsometric g h ∧ FixedMarkIsometric h g) ∧
        -- (3ii) Pure anti-self-dual axis (Ψ⁺ = 0, arbitrary Ψ⁻ = V₀) at all Λ ∈ ℂ (incl. Λ = 0)
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germMinusRecord Λ h 0 = V₀ ∧ (∀ r : ℕ, germMinusRecord Λ h (r + 1) = 0) ∧
          IsPureNegativeChiralRecord Λ h ∧ IsAntiSelfDualWeylOn Λ h ρ E ∧
          (∀ A B C D : SpinIndex,
            negativeWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧
          ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
            IsPureNegativeInput (germInput Λ h δ ρ_in) ∧
            let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
            let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
            ∃ (u : SameSourceAnalyticRequest P a₀)
              (v : SameSourceOverlapRequest u.Tc)
              (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 h0
              IsIndependentOperatorObjectV2 Λ out.tuple ∧
              h4HasOrder0SymbolLaw out.tuple ∧
              ∃ g : MetricField,
                CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
                IsMarkedEinsteinGerm Λ g ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
                IsPureNegativeChiralRecord Λ g ∧
                germPlusRecord Λ g = germPlusRecord Λ h ∧
                germMinusRecord Λ g = germMinusRecord Λ h ∧
                FixedMarkIsometric g h ∧ FixedMarkIsometric h g) ∧
        -- (3iii) Mixed arbitrary Weyl types (Ψ⁺(0) = U₀, Ψ⁻(0) = V₀) at all Λ ∈ ℂ (incl. Λ = 0)
        (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ),
          IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
          germPlusRecord Λ h 0 = U₀ ∧ germMinusRecord Λ h 0 = V₀ ∧
          (∀ A B C D : SpinIndex,
            positiveWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
          (∀ A B C D : SpinIndex,
            negativeWeylSpinor Λ h E 0 A B C D =
              Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧
          ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
            let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
            let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
            ∃ (u : SameSourceAnalyticRequest P a₀)
              (v : SameSourceOverlapRequest u.Tc)
              (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
              let out := pick.operator a₀ ha₀ u v 0 h0
              IsIndependentOperatorObjectV2 Λ out.tuple ∧
              h4HasOrder0SymbolLaw out.tuple ∧
              ∃ g : MetricField,
                CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
                IsMarkedEinsteinGerm Λ g ∧
                normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
                germPlusRecord Λ g = germPlusRecord Λ h ∧
                germMinusRecord Λ g = germMinusRecord Λ h ∧
                FixedMarkIsometric g h ∧ FixedMarkIsometric h g)) ∧
     -- (3iv) Explicit Λ = 0 flat Minkowski double-chiral realization
     (∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput 0 flatMetricField δ ρ_in)),
        IsDoubleChiralZeroInput (germInput 0 flatMetricField δ ρ_in) ∧
        let a₀ := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ_in)
        let ha₀ := sameRootedSingleInput 0 (germInput 0 flatMetricField δ ρ_in) ha
        ∃ (u : SameSourceAnalyticRequest P a₀)
          (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 0 out.tuple ∧
          h4HasOrder0SymbolLaw out.tuple ∧
          ∃ g : MetricField,
            CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
            IsMarkedEinsteinGerm 0 g ∧
            normalProlongationLambda g (fun _ => 1) 0 = 0 ∧
            IsPurePositiveChiralRecord 0 g ∧
            IsPureNegativeChiralRecord 0 g ∧
            FixedMarkIsometric g flatMetricField ∧
            FixedMarkIsometric flatMetricField g))

end ProjectiveTwistorEinsteinGerms.Cards

end
