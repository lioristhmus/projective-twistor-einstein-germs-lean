module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1b1: Uniform Relative Hausdorff Separation & Per-Point Straightened
Sky-Cover Cell Builder (`T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

1. **Uniform relative Hausdorff separation**: for any `δ_op > 0`, produces `(Ω_sep, r_sep)` around
   `p_c` such that points at sky distance `≥ δ_op` have disjoint `r_sep`-balls across chart
   transitions on `Ω_sep`;
2. **Per-point straightened sky-cover cell**: around any `s₀ ∈ K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j`,
   produces a local open sky cell `W_open ∋ s₀`, compact `K_cell = closure W_open ∩ (K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j)`,
   and open parameter neighborhood `Ω_cell ∋ p₀` carrying paired Darboux quantizations, coupled
   straightenings, dual raw intertwiners, `rootAtlas` coverage, and `V_sq` sky coverage on `K_cell`
   and `ψ_sky '' K_cell`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1b1: uniform relative Hausdorff separation and per-point straightened
sky-cover cell builder. -/
def T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1 : Prop :=
  let Sky := ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}) × ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1})
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  -- (1) Uniform relative Hausdorff separation
  (∀ {k : ℕ} {ι : Type} [Fintype ι]
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      (Ω_u : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k),
      IsOpen Ω_u → p_c ∈ Ω_u →
      IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2) →
      (∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₁, y₁) ((O p_c.1 p_c.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₂, y₂) ((O p_c.1 p_c.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_u ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
          Filter.Tendsto ps Filter.atTop (nhds p_c) ∧ Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p_c.1 p_c.2).OY i₁ i₂ ∧ (O p_c.1 p_c.2).phiY i₁ i₂ y₁ = y₂) →
      ∀ (skyRep : Sky → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → Sky),
      (∀ s, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s) →
      (∀ a1 b1 z1 a2 b2 z2, P1P1Same a1 b1 z1 a2 b2 z2 → skyPt a1 b1 z1 = skyPt a2 b2 z2) →
      IsCompact (Set.univ : Set Sky) →
      ∀ (K_c : ι → Set Sky), (∀ i, IsClosed (K_c i)) → (Set.univ ⊆ ⋃ i : ι, K_c i) →
      (∀ i s, s ∈ K_c i → AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) →
      (∀ i s₀, AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
        (∀ᶠ x : H1PassiveParameterV1 k × Sky in 𝓝 (p_c, s₀), AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × Sky => atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) (p_c, s₀)) →
      ∀ (δ_op : ℝ), 0 < δ_op →
      ∃ (Ω_sep : Set (H1PassiveParameterV1 k)) (r_sep : ℝ),
        IsOpen Ω_sep ∧ p_c ∈ Ω_sep ∧ Ω_sep ⊆ Ω_u ∧ 0 < r_sep ∧
        ∀ (i₁ i₂ : ι) (s₁ s₂ : Sky), s₁ ∈ K_c i₁ → s₂ ∈ K_c i₂ → δ_op ≤ dist s₁ s₂ →
          let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
          let z₂ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂).1 (skyRep s₂).2.1 (skyRep s₂).2.2) i₂
          ∀ p ∈ Ω_sep, ∀ y ∈ Metric.ball z₁ r_sep,
            y ∈ (O p.1 p.2).OY i₁ i₂ → (O p.1 p.2).phiY i₁ i₂ y ∉ Metric.ball z₂ r_sep) ∧
  -- (2) Per-point straightened sky-cover cell builder
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
      (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (p₀ : H1PassiveParameterV1 k),
      let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
      let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
      let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
      Ω_m ⊆ F.param → h4ConjParamV1 ⁻¹' Ω_m ⊆ F.param →
      p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore → (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
      IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
      IsPairedCalibratedAffineRealFamilyV1 O (h4ConjParamV1 ⁻¹' Ω_m) ρ_base J_aff_orig_bar J_aff_orig →
      (∀ p : H1PassiveParameterV1 k, p = p₀ ∨ p = h4ConjParamV1 p₀ →
        ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₁, y₁) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₂, y₂) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧ Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i₁ i₂ ∧ (O p.1 p.2).phiY i₁ i₂ y₁ = y₂) →
      ∀ (skyRep : Sky → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → Sky),
      (∀ s, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s) →
      (∀ a1 b1 z1 a2 b2 z2, P1P1Same a1 b1 z1 a2 b2 z2 → skyPt a1 b1 z1 = skyPt a2 b2 z2) →
      IsCompact (Set.univ : Set Sky) →
      ∀ (K_chart K_chart_bar : ι → Set Sky),
      (∀ i, IsClosed (K_chart i)) → (Set.univ ⊆ ⋃ i : ι, K_chart i) →
      (∀ j, IsClosed (K_chart_bar j)) → (Set.univ ⊆ ⋃ j : ι, K_chart_bar j) →
      (∀ i s, s ∈ K_chart i → AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
        ∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p₀.1 p₀.2).modPatch i).1 ((O p₀.1 p₀.2).modPatch i).2 (v 0, v 1) ∧ ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore i) →
      (∀ j s, s ∈ K_chart_bar j → AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) j ∧
        ∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p₀bar.1 p₀bar.2).modPatch j).1 ((O p₀bar.1 p₀bar.2).modPatch j).2 (v 0, v 1) ∧ ((p₀bar, (0 : MPt)), v) ∈ F.base.labelledCore j) →
      (∀ p_c, (p_c, (0 : MPt)) ∈ F.base.pointCore → ∀ i s₀,
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
        (∀ᶠ x : H1PassiveParameterV1 k × Sky in 𝓝 (p_c, s₀), AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × Sky => atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) (p_c, s₀)) →
      ∀ (ψ_sky ψ_sky_bar : Sky → Sky), Continuous ψ_sky → (∀ s, ψ_sky_bar (ψ_sky s) = s ∧ ψ_sky (ψ_sky_bar s) = s) →
      (∀ s : Sky, AtlasMapsTo (Cf p₀).O (Cf p₀).phi (CfBar p₀).O (CfBar p₀).phi (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f
        ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2)
        (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2))) →
      (∀ s : Sky, AtlasMapsTo (Cf p₀bar).O (Cf p₀bar).phi (CfBar p₀bar).O (CfBar p₀bar).phi (J_aff_orig_bar p₀bar).Vsrc (J_aff_orig_bar p₀bar).f
        ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2)
        (conjAtlasPt ((O p₀.1 p₀.2).Q 0 (skyRep (ψ_sky_bar s)).1 (skyRep (ψ_sky_bar s)).2.1 (skyRep (ψ_sky_bar s)).2.2))) →
      (∀ (p_c : H1PassiveParameterV1 k), p_c ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m → (p_c, (0 : MPt)) ∈ F.base.pointCore → ∀ (i : ι) (s₀ : Sky),
        let r₀ := skyRep s₀; let y₀ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r₀.1 r₀.2.1 r₀.2.2) i
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r₀.1 r₀.2.1 r₀.2.2) i →
        (∃ v : H3ModQ, P1P1Same r₀.1 r₀.2.1 r₀.2.2 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) ∧ ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i) →
        ∃ (c : α) (Ω_rt : Set (H1PassiveParameterV1 k)) (r_rt : ℝ), F.base.rootAtlas.index c = i ∧ IsOpen Ω_rt ∧ p_c ∈ Ω_rt ∧ Ω_rt ⊆ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m ∧ 0 < r_rt ∧
          ∀ p ∈ Ω_rt, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ ∀ q : H3ModQ,
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i ∈ Metric.ball y₀ r_rt → q ∈ F.base.rootAtlas.V c) →
      ∀ (ρ_op_min r_sep_min ρ_sky : ℝ), 0 < ρ_op_min → 0 < r_sep_min → 0 < ρ_sky →
      ∀ (i j : ι) (s₀ : Sky), s₀ ∈ K_chart i → ψ_sky s₀ ∈ K_chart_bar j →
      let y_c := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i
      let u_c := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s₀)).1 (skyRep (ψ_sky s₀)).2.1 (skyRep (ψ_sky s₀)).2.2) j
      let SideProp := fun (J_s J_o : H1PassiveParameterV1 k → CalibratedAffineHom ι ι) (Ω_s : Set (H1PassiveParameterV1 k))
          (a1 a2 : ι) (yc uc : P9Pt) (r0 r0b rt rtb rov : ℝ)
          (Ph Phb : H1PassiveParameterV1 k → P9Pt → P9Pt) (cc ccb : H1PassiveParameterV1 k → P9Pt → ℂ)
          (Us Ut Ur Ui : Set F1PhasePt) (kq ki : H1PassiveParameterV1 k → F1ZSym → F1ZSym) =>
        let Φ_s := fun p => f1ContactSymplect (Ph p) (cc p)
        let ΦI_s := fun p => f1ContactSymplect (fun w => conjVec (Phb (h4ConjParamV1 p) (conjVec w))) (fun w => (cc p (conjVec (Phb (h4ConjParamV1 p) (conjVec w))))⁻¹)
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Ph q.1 q.2) (Ω_s ×ˢ Metric.ball yc r0) ∧
        (∀ p ∈ Ω_s, let pbar := h4ConjParamV1 p; let J_rev_orig := conjCalibratedAffineHom (J_o pbar)
          Metric.ball yc r0 ⊆ (O p.1 p.2).UY a1 ∧ h2ConicTube (p9ToH2Pt yc) r0 ⊆ (O p.1 p.2).UOp a1 ∧
          (∀ y ∈ Metric.closedBall yc rt, conjVec (Ph p y) ∈ Metric.ball uc r0b) ∧
          (∀ y ∈ Metric.closedBall yc rov, conjVec (Ph p y) ∈ Metric.ball uc rtb) ∧
          (∀ y ∈ Metric.ball yc r0,
            AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_s p).Vsrc (J_s p).f (a1, y) (a2, Ph p y) ∧
            AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi J_rev_orig.Vtgt J_rev_orig.fInv (a1, y) (a2, Ph p y) ∧
            cc p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Ph p y) (fderiv ℂ (Ph p) y v) = cc p y * p81ContactForm y v) ∧
            conjVec (Phb pbar (conjVec (Ph p y))) = y ∧ star (ccb pbar (conjVec (Ph p y))) * cc p y = 1)) ∧
        IsOpen Us ∧ f1IsConic Us ∧ Us ⊆ f1ConicSector ∧ IsOpen Ut ∧ f1IsConic Ut ∧ Ut ⊆ f1ConicSector ∧
        IsOpen Ur ∧ f1IsConic Ur ∧ Ur ⊆ Us ∧ IsOpen Ui ∧ f1IsConic Ui ∧ Ui ⊆ Ut ∧
        h2ConicTube (p9ToH2Pt yc) r0 ⊆ Ui ∧ h2ConicTube (p9ToH2Pt (conjVec uc)) r0b ⊆ Ur ∧
        (∀ p ∈ Ω_s, Set.MapsTo (Φ_s p) Ut Us ∧ Set.MapsTo (ΦI_s p) Ur Ut ∧ Set.MapsTo (Φ_s p) Ui Ur ∧
          (∀ q ∈ Ut, ΦI_s p (Φ_s p q) = q) ∧ (∀ w ∈ Ur, Φ_s p (ΦI_s p w) = w) ∧
          f1IsSheafLocalOpMap Us Ut (kq p) (Φ_s p) ∧ f1IsSheafLocalOpMap Ut Ur (ki p) (ΦI_s p) ∧
          (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Us → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur → V_rev ⊆ V_src → Set.MapsTo (Φ_s p) V_tgt V_src → Set.MapsTo (ΦI_s p) V_rev V_tgt →
            ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (ki p (kq p P)) P) ∧
          (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur →
            IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ Ui → V_inv ⊆ V_tgt → Set.MapsTo (ΦI_s p) V_rev V_tgt → Set.MapsTo (Φ_s p) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kq p (ki p P)) P)) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → V_src ⊆ Us → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut →
          (∀ p ∈ Ω'', Set.MapsTo (Φ_s p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kq p (P p))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur →
          (∀ p ∈ Ω'', Set.MapsTo (ΦI_s p) V_rev V_tgt) → f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => ki p (P p))) ∧
        (∃ c_rt : α, F.base.rootAtlas.index c_rt = a1 ∧ ∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
          ∀ q : H3ModQ, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch a1).1 ((O p.1 p.2).modPatch a1).2 (q 0, q 1)) a1 →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch a1).1 ((O p.1 p.2).modPatch a1).2 (q 0, q 1)) a1 ∈ Metric.ball yc r0 → q ∈ F.base.rootAtlas.V c_rt)
      let StraightProp := fun (pc : H1PassiveParameterV1 k) (Ω_s : Set (H1PassiveParameterV1 k)) (a1 : ι) (cst : α)
          (yc uc : P9Pt) (rt rsq rsqb : ℝ) (Ph Phb : H1PassiveParameterV1 k → P9Pt → P9Pt) (cc : H1PassiveParameterV1 k → P9Pt → ℂ)
          (kq ki : H1PassiveParameterV1 k → F1ZSym → F1ZSym) (qc qcb : H3ModQ) (rmod rmid rsqa rmodb rmidb : ℝ)
          (rZm rThm rZmi rThmi rZsq rThsq rZmb rThmb rZmib rThmib : ℝ) (Urev Urevb : Set F1PhasePt)
          (pst psti pstb pstib : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
          (st sti stb stib : H1PassiveParameterV1 k → F1ZSym → F1ZSym) (is isi : H1PassiveParameterV1 k → OpModSec → OpModSec)
          (Vt1 Vs1 : Set H3ModQ) (rZt1 rTht1 rZs1 rThs1 : ℝ)
          (ch chi : H1PassiveParameterV1 k → H3ModQ → H3ModQ) (lm jj : H1PassiveParameterV1 k → H3ModQ → ℂ)
          (AA AAI : H1PassiveParameterV1 k → OpModSec → OpModSec) =>
        let Vm := Metric.ball qc rmod; let Vmi := Metric.ball qc rmid; let Vsq := Metric.ball qc rsqa
        let Vmb := Metric.ball qcb rmodb; let Vmib := Metric.ball qcb rmidb
        let Φ_s := fun p => f1ContactSymplect (Ph p) (cc p)
        let ΦI_s := fun p => f1ContactSymplect (fun w => conjVec (Phb (h4ConjParamV1 p) (conjVec w))) (fun w => (cc p (conjVec (Phb (h4ConjParamV1 p) (conjVec w))))⁻¹)
        let Φ_st := fun p pt => swapConjPhase (pstib (h4ConjParamV1 p) (g5ConjPhasePt (Φ_s p (pst p pt))))
        let Φ_stI := fun p z => psti p (ΦI_s p (g5ConjPhasePt (pstb (h4ConjParamV1 p) (swapConjPhase z))))
        let ψ_st := fun p S => st p (kq p (f1ZConj (stib (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
        let ψ_stI := fun p T => h4LinearBaseOp swapM (f1ZConj (stb (h4ConjParamV1 p) (f1ZConj (ki p (sti p T)))))
        F.base.rootAtlas.index cst = a1 ∧
        (∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X cst ∧ (O p.1 p.2).modPatch a1 = (O pc.1 pc.2).modPatch a1) ∧
        (0 < rsqa ∧ rsqa < rmid ∧ rmid < rmod ∧ Vm ⊆ F.base.rootAtlas.V cst) ∧
        (0 < rZsq ∧ rZsq ≤ rZmi ∧ rZmi ≤ rZm ∧ rZm ≤ rZt1) ∧
        (0 < rThsq ∧ rThsq ≤ rThmi ∧ rThmi ≤ rThm ∧ rThm ≤ rTht1) ∧
        (rZmb ≤ rZs1 ∧ rThmb ≤ rThs1) ∧
        IsOpen Urev ∧ f1IsConic Urev ∧ Urev ⊆ h2ConicTube (p9ToH2Pt yc) rt ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => pst x.1 x.2) (Ω_s ×ˢ h3Tube Vm rZm rThm) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => psti x.1 x.2) (Ω_s ×ˢ Urev) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp a1) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube Vm rZm rThm → (∀ p ∈ Ω'', Set.MapsTo (pst p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => st p (P p))) ∧
        (∀ p ∈ Ω_s,
          H1ChosenStraighteningV1 (O p.1 p.2) 0 a1 (qc 0, qc 1) Vm rZm rThm (pst p) (st p) (is p) (isi p) ∧
          Set.MapsTo (pst p) (h3Tube Vm rZm rThm) Urev ∧
          Set.MapsTo (pst p) (h3Tube Vsq rZsq rThsq) (h2ConicTube (p9ToH2Pt yc) rsq) ∧
          (∀ pt ∈ h3Tube Vm rZm rThm, psti p (pst p pt) = pt) ∧ (∀ z ∈ Urev, pst p (psti p z) = z) ∧
          (∀ z ∈ Urev, ∀ c' : ℂ, c' ≠ 0 → psti p (z.1, c' • z.2) = ((psti p z).1, c' • (psti p z).2)) ∧
          f1IsSheafLocalOpMap (h3Tube Vm rZm rThm) (Urev ∩ psti p ⁻¹' h3Tube Vm rZm rThm) (sti p) (psti p) ∧
          (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vm rZm rThm → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st p (sti p Q)) Q) ∧
          (∀ q ∈ Vm, let σ := (O p.1 p.2).modPatch a1; AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1 ∧
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1 ∈ Metric.ball yc rt) ∧
          (∀ q ∈ Vsq, let σ := (O p.1 p.2).modPatch a1
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1 ∈ Metric.ball yc rsq ∧
            conjVec (Ph p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1)) ∈ Metric.ball uc rsqb) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Vm → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (is p v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard cst (p, (0 : MPt)) v) pt.1 pt.2) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Vm → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard cst (p, (0 : MPt)) (isi p w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)) ∧
        IsOpen Vt1 ∧ Vm ⊆ Vt1 ∧ IsOpen Vs1 ∧ conjAng ⁻¹' Vmb ⊆ Vs1 ∧ 0 < rZt1 ∧ 0 < rTht1 ∧ 0 < rZs1 ∧ 0 < rThs1 ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_st x.1 x.2) (Ω_s ×ˢ h3Tube Vt1 rZt1 rTht1) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stI x.1 x.2) (Ω_s ×ˢ h3Tube Vs1 rZs1 rThs1) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => ch x.1 x.2) (Ω_s ×ˢ Vt1) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => chi x.1 x.2) (Ω_s ×ˢ Vs1) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => jj x.1 x.2) (Ω_s ×ˢ Vt1) ∧
        h4JointModuleFamilyV1 Ω_s Vt1 0 (fun p => AA p opModGen0) ∧
        (∀ p ∈ Ω_s,
          Set.MapsTo (fun pt => Φ_s p (pst p pt)) (h3Tube Vmi rZmi rThmi) (f1ConjPhaseSet Urevb) ∧
          Set.MapsTo (ch p) Vmi (conjAng ⁻¹' Vmb) ∧
          Set.MapsTo (Φ_st p) (h3Tube Vmi rZmi rThmi) (h3Tube (conjAng ⁻¹' Vmb) rZmb rThmb) ∧
          Set.MapsTo (ch p) Vsq (conjAng ⁻¹' Vmib) ∧
          Set.MapsTo (Φ_st p) (h3Tube Vsq rZsq rThsq) (h3Tube (conjAng ⁻¹' Vmib) rZmib rThmib) ∧
          (∀ q ∈ Vt1, ch p q ∈ Vs1 ∧ chi p (ch p q) = q ∧ lm p q ≠ 0 ∧ jj p q ≠ 0 ∧
            (jj p q) ^ 2 = (fderiv ℂ (fun w => ch p w 0) q ![1, 0] * fderiv ℂ (fun w => ch p w 1) q ![0, 1] -
              fderiv ℂ (fun w => ch p w 0) q ![0, 1] * fderiv ℂ (fun w => ch p w 1) q ![1, 0]) ∧
            ∀ t : ℂ, t ≠ 0 → Φ_st p (![0, q 0, q 1], ![t, 0, 0]) = (![0, ch p q 0, ch p q 1], ![lm p q * t, 0, 0])) ∧
          Set.MapsTo (Φ_st p) (h3Tube Vt1 rZt1 rTht1) (h3Tube Vs1 rZs1 rThs1) ∧
          (∀ pt ∈ h3Tube Vt1 rZt1 rTht1, Φ_stI p (Φ_st p pt) = pt) ∧
          (∀ pt ∈ h3Tube Vt1 rZt1 rTht1, ∀ c' : ℂ, c' ≠ 0 → Φ_st p (pt.1, c' • pt.2) = ((Φ_st p pt).1, c' • (Φ_st p pt).2)) ∧
          (∀ z ∈ h3Tube Vs1 rZs1 rThs1, Φ_st p (Φ_stI p z) = z) ∧
          (∀ pt ∈ h1SymbolCone Vt1, opModPrincipal 0 (AA p opModGen0) pt.1 pt.2 = jj p ![pt.1.1, pt.1.2]) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 →
            0 < rZ1 → rZ1 ≤ rZs1 → 0 < rTh1 → rTh1 ≤ rThs1 → 0 < rZ2 → rZ2 ≤ rZt1 → 0 < rTh2 → rTh2 ≤ rTht1 →
            Set.MapsTo (ch p) V2 V1 → Set.MapsTo (Φ_st p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
            h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψ_st p) (AA p)) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 →
            0 < rZ1 → rZ1 ≤ rZs1 → 0 < rTh1 → rTh1 ≤ rThs1 → 0 < rZ2 → rZ2 ≤ rZt1 → 0 < rTh2 → rTh2 ≤ rTht1 →
            Set.MapsTo (chi p) V1 V2 → Set.MapsTo (Φ_stI p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
            h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψ_stI p) (AAI p)) ∧
          (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 → Set.MapsTo (ch p) V2 V1 → Set.MapsTo (chi p) V1 V2 →
            (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AAI p (AA p v)) v) ∧
            (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (AA p (AAI p w)) w))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Vs1 rZs1 rThs1 →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vt1 rZt1 rTht1 → (∀ p ∈ Ω'', Set.MapsTo (Φ_st p) V2 V1) →
          f4FamilyIsAnalytic m Ω'' V1 P → f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_st p (P p)))
      ∃ (W :
        (Set (H1PassiveParameterV1 k) × Set Sky × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        ((H1PassiveParameterV1 k → P9Pt → P9Pt) × (H1PassiveParameterV1 k → P9Pt → P9Pt) ×
          (H1PassiveParameterV1 k → P9Pt → ℂ) × (H1PassiveParameterV1 k → P9Pt → ℂ) ×
          Set F1PhasePt × Set F1PhasePt × Set F1PhasePt × Set F1PhasePt ×
          Set F1PhasePt × Set F1PhasePt × Set F1PhasePt × Set F1PhasePt ×
          (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
          (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym)) ×
        (α × α × H3ModQ × H3ModQ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        (Set F1PhasePt × Set F1PhasePt ×
          (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) × (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) ×
          (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) × (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) ×
          (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
          (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
          (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec) ×
          (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec)) ×
        (Set H3ModQ × Set H3ModQ × Set H3ModQ × Set H3ModQ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
        ((H1PassiveParameterV1 k → H3ModQ → H3ModQ) × (H1PassiveParameterV1 k → H3ModQ → H3ModQ) ×
          (H1PassiveParameterV1 k → H3ModQ → H3ModQ) × (H1PassiveParameterV1 k → H3ModQ → H3ModQ) ×
          (H1PassiveParameterV1 k → H3ModQ → ℂ) × (H1PassiveParameterV1 k → H3ModQ → ℂ) ×
          (H1PassiveParameterV1 k → H3ModQ → ℂ) × (H1PassiveParameterV1 k → H3ModQ → ℂ) ×
          (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec) ×
          (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec))),
        let G1 := W.1; let G2 := W.2.1; let G3 := W.2.2.1; let G4 := W.2.2.2.1; let G5 := W.2.2.2.2.1; let G6 := W.2.2.2.2.2
        let Ω_cell := G1.1; let W_open := G1.2.1; let r_0 := G1.2.2.1; let r_0_bar := G1.2.2.2.1; let r_tgt := G1.2.2.2.2.1; let r_tgt_bar := G1.2.2.2.2.2.1
        let r_ov := G1.2.2.2.2.2.2.1; let r_ov_bar := G1.2.2.2.2.2.2.2
        let Φ := G2.1; let Φ_bar := G2.2.1; let c := G2.2.2.1; let c_bar := G2.2.2.2.1; let U_src_q := G2.2.2.2.2.1; let U_tgt_q := G2.2.2.2.2.2.1
        let U_rev_q := G2.2.2.2.2.2.2.1; let U_inv_q := G2.2.2.2.2.2.2.2.1; let U_src_q_bar := G2.2.2.2.2.2.2.2.2.1; let U_tgt_q_bar := G2.2.2.2.2.2.2.2.2.2.1; let U_rev_q_bar := G2.2.2.2.2.2.2.2.2.2.2.1; let U_inv_q_bar := G2.2.2.2.2.2.2.2.2.2.2.2.1
        let kQ := G2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kQ_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        let c_st := G3.1; let c_st_bar := G3.2.1; let q_c := G3.2.2.1; let q_c_bar := G3.2.2.2.1; let r_mod := G3.2.2.2.2.1; let r_mid := G3.2.2.2.2.2.1
        let r_sq_ang := G3.2.2.2.2.2.2.1; let r_mod_bar := G3.2.2.2.2.2.2.2.1; let r_mid_bar := G3.2.2.2.2.2.2.2.2.1; let r_sq_ang_bar := G3.2.2.2.2.2.2.2.2.2.1; let rZ_mod := G3.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod := G3.2.2.2.2.2.2.2.2.2.2.2.1
        let rZ_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let rZ_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        let U_st_rev := G4.1; let U_st_rev_bar := G4.2.1; let phi_st := G4.2.2.1; let phiInv_st := G4.2.2.2.1; let phi_st_bar := G4.2.2.2.2.1; let phiInv_st_bar := G4.2.2.2.2.2.1
        let straight := G4.2.2.2.2.2.2.1; let straightInv := G4.2.2.2.2.2.2.2.1; let straight_bar := G4.2.2.2.2.2.2.2.2.1; let straightInv_bar := G4.2.2.2.2.2.2.2.2.2.1; let iso := G4.2.2.2.2.2.2.2.2.2.2.1; let isoInv := G4.2.2.2.2.2.2.2.2.2.2.2.1
        let iso_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.1; let isoInv_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.2
        let V_t1 := G5.1; let V_s1 := G5.2.1; let V_t1_bar := G5.2.2.1; let V_s1_bar := G5.2.2.2.1; let rZ_t1 := G5.2.2.2.2.1; let rTh_t1 := G5.2.2.2.2.2.1
        let rZ_s1 := G5.2.2.2.2.2.2.1; let rTh_s1 := G5.2.2.2.2.2.2.2.1; let rZ_t1_bar := G5.2.2.2.2.2.2.2.2.1; let rTh_t1_bar := G5.2.2.2.2.2.2.2.2.2.1; let rZ_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.1; let rTh_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.2
        let χ := G6.1; let χInv := G6.2.1; let χ_bar := G6.2.2.1; let χInv_bar := G6.2.2.2.1; let lam := G6.2.2.2.2.1; let J := G6.2.2.2.2.2.1
        let lam_bar := G6.2.2.2.2.2.2.1; let J_bar := G6.2.2.2.2.2.2.2.1; let A := G6.2.2.2.2.2.2.2.2.1; let AInv := G6.2.2.2.2.2.2.2.2.2.1; let A_bar := G6.2.2.2.2.2.2.2.2.2.2.1; let AInv_bar := G6.2.2.2.2.2.2.2.2.2.2.2
        let K_cell : Set Sky := closure W_open ∩ (K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j)
        let Ω_cell_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_cell
        IsOpen Ω_cell ∧ p₀ ∈ Ω_cell ∧ Ω_cell ⊆ Ω_m ∧ IsOpen W_open ∧ s₀ ∈ W_open ∧
        (0 < r_ov ∧ r_ov < r_tgt ∧ r_tgt < r_0 ∧ r_0 ≤ ρ_op_min / 2 ∧ r_0 ≤ r_sep_min) ∧
        (0 < r_ov_bar ∧ r_ov_bar < r_tgt_bar ∧ r_tgt_bar < r_0_bar ∧ r_0_bar ≤ ρ_op_min / 2 ∧ r_0_bar ≤ r_sep_min) ∧
        (∀ s', AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) i →
          atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) i ∈ Metric.closedBall y_c (r_ov / 2 / 2) → s' ∈ Metric.ball s₀ ρ_sky) ∧
        (∀ s', AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j →
          atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.closedBall u_c (r_ov_bar / 2 / 2) → s' ∈ Metric.ball (ψ_sky s₀) ρ_sky) ∧
        SideProp J_aff_orig J_aff_orig_bar Ω_cell i j y_c u_c r_0 r_0_bar r_tgt r_tgt_bar r_ov Φ Φ_bar c c_bar U_src_q U_tgt_q U_rev_q U_inv_q kQ kInv ∧
        SideProp J_aff_orig_bar J_aff_orig Ω_cell_bar j i u_c y_c r_0_bar r_0 r_tgt_bar r_tgt r_ov_bar Φ_bar Φ c_bar c U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar kQ_bar kInv_bar ∧
        StraightProp p₀ Ω_cell i c_st y_c u_c r_tgt (r_ov / 2 / 2) (r_ov_bar / 2 / 2) Φ Φ_bar c kQ kInv q_c q_c_bar
          r_mod r_mid r_sq_ang r_mod_bar r_mid_bar rZ_mod rTh_mod rZ_mid rTh_mid rZ_sq rTh_sq rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar
          U_st_rev U_st_rev_bar phi_st phiInv_st phi_st_bar phiInv_st_bar straight straightInv straight_bar straightInv_bar iso isoInv
          V_t1 V_s1 rZ_t1 rTh_t1 rZ_s1 rTh_s1 χ χInv lam J A AInv ∧
        StraightProp p₀bar Ω_cell_bar j c_st_bar u_c y_c r_tgt_bar (r_ov_bar / 2 / 2) (r_ov / 2 / 2) Φ_bar Φ c_bar kQ_bar kInv_bar q_c_bar q_c
          r_mod_bar r_mid_bar r_sq_ang_bar r_mod r_mid rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar rZ_sq_bar rTh_sq_bar rZ_mod rTh_mod rZ_mid rTh_mid
          U_st_rev_bar U_st_rev phi_st_bar phiInv_st_bar phi_st phiInv_st straight_bar straightInv_bar straight straightInv iso_bar isoInv_bar
          V_t1_bar V_s1_bar rZ_t1_bar rTh_t1_bar rZ_s1_bar rTh_s1_bar χ_bar χInv_bar lam_bar J_bar A_bar AInv_bar ∧
        (∀ p ∈ Ω_cell, ∀ s ∈ K_cell,
          AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c (r_ov / 2 / 2) ∧
          conjVec (Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball u_c (r_ov_bar / 2 / 2) ∧
          (∃ q ∈ Metric.ball q_c r_sq_ang, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1))) ∧
        (∀ pbar ∈ Ω_cell_bar, ∀ s' ∈ ψ_sky '' K_cell,
          AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∧
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.ball u_c (r_ov_bar / 2 / 2) ∧
          conjVec (Φ_bar pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j)) ∈ Metric.ball y_c (r_ov / 2 / 2) ∧
          (∃ q ∈ Metric.ball q_c_bar r_sq_ang_bar, P1P1Same (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2 ((O pbar.1 pbar.2).modPatch j).1 ((O pbar.1 pbar.2).modPatch j).2 (q 0, q 1))))

end ProjectiveTwistorEinsteinGerms.Cards

end
