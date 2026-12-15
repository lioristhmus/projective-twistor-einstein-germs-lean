module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1a0: Sky-Ball Neighborhoods, Contact Symplectization, Schwarz
Analyticity, Conic Tube Shrinking, and Straightening Restriction
(`T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Packages the five reusable geometric/analytic primitives for `s3-3b2b1a`:
1. Conic `h3Tube` shrinking for continuous homogeneous maps;
2. Schwarz-reflection joint analyticity for `(p, w) ↦ conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))`
   and joint analyticity, homogeneity, and canonical 1-form preservation for `f1ContactSymplect`;
3. `f4FamilyIsAnalytic 0` for the constant coordinate symbols `f1ZCoordY l`;
4. Domain shrinking for `H1ChosenStraighteningV1`;
5. Compact sky-ball neighborhood lemma via `s3-3b1a` and relative Hausdorffness of `O`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1a0: conic tube shrinking, Schwarz + contact-symplectization analyticity and
1-form preservation, constant coordinate-symbol family analyticity, `H1ChosenStraighteningV1`
shrinking, and the compact sky-ball neighborhood lemma. -/
def T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1 : Prop :=
  -- (1) Conic `h3Tube` shrinking for continuous homogeneous maps
  (∀ {k : ℕ}
    {Ω_in : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {V_in : Set H3ModQ} {q₀ : H3ModQ} {rZ_in rTh_in : ℝ}
    {f : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt} {W : Set F1PhasePt},
    IsOpen Ω_in → p₀ ∈ Ω_in →
    IsOpen V_in → q₀ ∈ V_in → 0 < rZ_in → 0 < rTh_in →
    IsOpen W → f1IsConic W →
    ContinuousAt (fun x : H1PassiveParameterV1 k × F1PhasePt => f x.1 x.2)
      (p₀, (![0, q₀ 0, q₀ 1], ![1, 0, 0])) →
    (∀ p ∈ Ω_in, ∀ pt ∈ h3Tube V_in rZ_in rTh_in, ∀ c : ℂ, c ≠ 0 →
      f p (pt.1, c • pt.2) = ((f p pt).1, c • (f p pt).2)) →
    f p₀ (![0, q₀ 0, q₀ 1], ![1, 0, 0]) ∈ W →
    ∃ (Ω_s : Set (H1PassiveParameterV1 k)) (r_q r_z r_th : ℝ),
      IsOpen Ω_s ∧ p₀ ∈ Ω_s ∧ Ω_s ⊆ Ω_in ∧
      0 < r_q ∧ Metric.ball q₀ r_q ⊆ V_in ∧ 0 < r_z ∧ r_z ≤ rZ_in ∧ 0 < r_th ∧ r_th ≤ rTh_in ∧
      ∀ p ∈ Ω_s, Set.MapsTo (f p) (h3Tube (Metric.ball q₀ r_q) r_z r_th) W) ∧
  -- (2) Schwarz-reflection analyticity and `f1ContactSymplect` analyticity / homogeneity / 1-form
  ((∀ {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {u₀ : P9Pt} {r : ℝ}
      {Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt},
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ_bar x.1 x.2)
        ((h4ConjParamV1 ⁻¹' Ω) ×ˢ Metric.ball u₀ r) →
      AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × P9Pt => conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2)))
        (Ω ×ˢ Metric.ball (conjVec u₀) r)) ∧
    (∀ {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {y₀ : P9Pt} {r : ℝ}
      {Φ : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ},
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2) (Ω ×ˢ Metric.ball y₀ r) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (Ω ×ˢ Metric.ball y₀ r) →
      (∀ p ∈ Ω, ∀ y ∈ Metric.ball y₀ r, c p y ≠ 0) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => f1ContactSymplect (Φ x.1) (c x.1) x.2)
        (Ω ×ˢ h2ConicTube (p9ToH2Pt y₀) r)) ∧
    (∀ {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} (q : F1PhasePt) (t : ℂ), t ≠ 0 →
      f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2)) ∧
    (∀ {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {y₀ : P9Pt} {r : ℝ},
      DifferentiableOn ℂ Φ (Metric.ball y₀ r) →
      DifferentiableOn ℂ c (Metric.ball y₀ r) →
      (∀ y ∈ Metric.ball y₀ r, c y ≠ 0) →
      (∀ y ∈ Metric.ball y₀ r, ∀ v : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y v) = c y * p81ContactForm y v) →
      ∀ q ∈ h2ConicTube (p9ToH2Pt y₀) r, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (f1ContactSymplect Φ c q).2 a * (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
          ∑ a : Fin 3, q.2 a * v.1 a)) ∧
  -- (3) Constant coordinate-symbol `f4FamilyIsAnalytic`
  (∀ {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt),
    IsOpen Ω → IsOpen U → f1IsConic U →
    ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun _ : H1PassiveParameterV1 k => f1ZCoordY l)) ∧
  -- (4) Shrinking `H1ChosenStraighteningV1`
  (∀ {ι : Type} {O : IndependentOperatorTuple ι}
    {i : ι} {q0 : ℂ × ℂ} {V0 V : Set H3ModQ} {rZ0 rTh0 rZ rTh : ℝ}
    {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec},
    H1ChosenStraighteningV1 O 0 i q0 V0 rZ0 rTh0 phi_st straight iso isoInv →
    IsOpen V → IsPreconnected V → (![q0.1, q0.2] : H3ModQ) ∈ V →
    V ⊆ V0 → 0 < rZ → rZ ≤ rZ0 → 0 < rTh → rTh ≤ rTh0 →
    H1ChosenStraighteningV1 O 0 i q0 V rZ rTh phi_st straight iso isoInv) ∧
  -- (5) Compact sky-ball neighborhood lemma via `s3-3b1a` & relative Hausdorffness
  (∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_all : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k) (i : ι) (q_c : H3ModQ)
    (V_open : Set H3ModQ),
    IsOpen Ω_all → Ω_all ⊆ F.param → p_c ∈ Ω_all → (p_c, (0 : MPt)) ∈ F.base.pointCore →
    (∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
      (∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₁, y₁) ((O p_c.1 p_c.2).Q 0 b c w)) →
      (∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₂, y₂) ((O p_c.1 p_c.2).Q 0 b c w)) →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_all ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p_c) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p_c.1 p_c.2).OY i₁ i₂ ∧ (O p_c.1 p_c.2).phiY i₁ i₂ y₁ = y₂) →
    IsOpen V_open → q_c ∈ V_open →
    AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (q_c 0, q_c 1)) i →
    let σ := (O p_c.1 p_c.2).modPatch i
    let y_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) i
    ∃ (Ω_sky : Set (H1PassiveParameterV1 k)) (r_sky : ℝ),
      IsOpen Ω_sky ∧ p_c ∈ Ω_sky ∧ Ω_sky ⊆ Ω_all ∧ 0 < r_sky ∧
      ∀ p ∈ Ω_sky, ∀ (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 a' b' z') i →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' z') i ∈ Metric.ball y_c r_sky →
        ∃ q' ∈ V_open, P1P1Same a' b' z' σ.1 σ.2 (q' 0, q' 1))

end ProjectiveTwistorEinsteinGerms.Cards

end
