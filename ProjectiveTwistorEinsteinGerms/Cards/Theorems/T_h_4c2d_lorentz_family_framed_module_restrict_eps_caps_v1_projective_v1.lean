module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

/-!
# Appendix H.4 / S3 Helper Card S3.3x-D1: Restriction-Stable Paired Framed-Module Chart with
Sky-Core Glue (`T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; single public
proposition; `set_option autoImplicit false`; zero division by `Λ`).

Variant of Clause (2) of `T_h_4c2d_lorentz_family_framed_module_v1` (S3.3) for the S3.3x local
chart producer (Thm. H.4 L4717–4719).  For every `ε > 0` the paired chart `(Ω_fin, Ω_fin_bar)`
around `p₀ ∈ Ω_m` additionally satisfies:
- `IsRootedOpRealFamilyChartV1` on EVERY open `Ω'' ⊆ Ω_fin` (resp. `Ω'' ⊆ Ω_fin_bar`)
  (restriction stability; the `phiOp`/`COp` restriction and `f4ParamJet` items are dropped);
- (2e)/(2f) sky-core glue on both sides: exact `O`/`R` sky-coordinate comparison, `U_sq j` over
  `R.UY j` inside `R.UOp j`, the partner phase map as a jointly continuous contact
  symplectomorphism over `R.UY j`, `ε`-proximity of every `U_sq j` to one `F.base.labelledCore`
  point at `p₀` (resp. `p₀bar`), B1 at the centre with `t = 1`, and openness/conicity of the
  tubes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3x-D1: restriction-stable complete paired rooted operator & framed-module chart
around `p₀ ∈ Ω_m` with B8 and sky-core glue (centre B1, phase-map continuity, labelled-core
`ε`-proximity) on both sides. -/
def T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
      (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (p₀ : H1PassiveParameterV1 k) (ε : ℝ),
      let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
        fun w => (O w.1.1 w.1.2).coneLocSys w.2
      let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
      let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
      let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
      let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
      h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ →
      Ω_m ⊆ F.param → Ωbar_m ⊆ F.param →
      p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore →
      (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
      (∀ p ∈ Ω_m ∪ Ωbar_m, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
      IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
      IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig →
      ∀ (Ω_g : Set (H1PassiveParameterV1 k))
        (r_g : Setoid (Sigma fun i : ι => ↥(h4c2dActualGermChartV1 O Ω_g i)))
        (W_g : Set (Quotient r_g)),
      (∀ i, IsOpen (h4c2dActualGermCapV1 O Ω_g r_g W_g i)) →
      let cap (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
        {x | (p, x) ∈ h4c2dActualGermCapV1 O Ω_g r_g W_g i}
      (∀ p ∈ Ω_m ∪ Ωbar_m, (p, (0 : MPt)) ∈ F.base.pointCore →
        ∀ (i : ι) (b c : Bool) (w : ℂ × ℂ),
          let q := (O p.1 p.2).Q 0 b c w
          AtlasInChart (O p.1 p.2).OY q i →
          atlasCoord (O p.1 p.2).phiY q i ∈ cap p i) →
      (∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω_m ∪ Ωbar_m →
        ∀ (y₁ : P9Pt), y₁ ∈ cap p i →
        ∀ (y₂ : P9Pt), y₂ ∈ cap p j →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_m ∪ Ωbar_m ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
      0 < ε →
      ∃ (Ω_fin : Set (H1PassiveParameterV1 k)) (n : ℕ)
        (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
        (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
        (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
        (h_from h_from_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
        (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
        (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
        (U_ov U_ov_bar : Fin n → Fin n → Set F1PhasePt)
        (JOp JOpInv JOp_bar JOpInv_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (TOp TOp_bar : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
        (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (comp comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
        (V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar : Fin n → Set H3ModQ)
        (q0 q0_bar : Fin n → ℂ × ℂ) (rZ rTh : ℝ)
        (phi_st phi_st_bar : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
        (straight straight_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (iso isoInv iso_bar isoInv_bar τ_J τ_J_bar :
          H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec),
        let Ω_fin_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_fin
        -- (2a) Open paired subchart, symmetry, and literal self-conjugate equality
        IsOpen Ω_fin ∧ p₀ ∈ Ω_fin ∧ Ω_fin ⊆ Ω_m ∧ 0 < n ∧
        (∀ p ∈ Ω_fin, (p, (0 : MPt)) ∈ S₁ ∧ (h4ConjParamV1 p, (0 : MPt)) ∈ S₁) ∧
        (p₀bar = p₀ → Ω_fin_bar = Ω_fin) ∧
        (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig →
          refBar = ref ∧ chartSwapBar = chartSwap ∧
          R_bar = R ∧ h_to_bar = h_to ∧ h_from_bar = h_from ∧ J_aff_bar = J_aff ∧
          U_tgt_bar = U_tgt ∧ U_sq_bar = U_sq ∧ U_ov_bar = U_ov ∧
          JOp_bar = JOp ∧ JOpInv_bar = JOpInv ∧ TOp_bar = TOp ∧ ZOp_bar = ZOp ∧
          jMod_bar = jMod ∧ comp_bar = comp ∧
          V_mod_bar = V_mod ∧ V_mid_bar = V_mid ∧ V_sq_bar = V_sq ∧ q0_bar = q0 ∧
          phi_st_bar = phi_st ∧ straight_bar = straight ∧
          iso_bar = iso ∧ isoInv_bar = isoInv ∧ τ_J_bar = τ_J) ∧
        -- (2b) `IsRootedOpRealFamilyChartV1Projective` verbatim on EVERY open `Ω'' ⊆ Ω_fin` and `Ω'' ⊆ Ω_fin_bar`
        (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_fin →
        IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_base n ref refBar chartSwap chartSwapBar R R_bar
          h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
          U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
          jMod jMod_bar comp V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh
          phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar) ∧
        (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_fin_bar →
        IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_base n refBar ref chartSwapBar chartSwap R_bar R
          h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff
          U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar ZOp_bar ZOp
          jMod_bar jMod comp_bar V_mod_bar V_mod V_mid_bar V_mid V_sq_bar q0_bar rZ rTh
          phi_st_bar straight_bar iso_bar isoInv_bar isoInv τ_J_bar τ_J) ∧
        -- (2c) B8 induced sky-chart membership on BOTH `Ω_fin` and `Ω_fin_bar`
        (∀ p ∈ Ω_fin, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
          y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j) ∧
        (∀ pbar ∈ Ω_fin_bar, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
          AtlasSame (O pbar.1 pbar.2).OY (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') (refBar j, y) →
          y ∈ (R_bar pbar).UY j → AtlasInChart (R_bar pbar).OY ((R_bar pbar).Q 0 ab1' ab2' z') j) ∧
        -- (2e) Sky-core glue on `Ω_fin` (forward side, centre `p₀`)
        (∀ p ∈ Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
          AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) →
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∈ (R p).UY j →
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
          atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j =
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j)) ∧
        (∀ p ∈ Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j →
          AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) =
            atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) ∧
        (∀ p ∈ Ω_fin, ∀ (j : Fin n), ∀ q ∈ U_sq j, q ∈ (R p).UOp j ∧ f1PhaseToContact q ∈ (R p).UY j) ∧
        (∃ (Φ : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt) (c : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ),
          ∀ p ∈ Ω_fin, ∀ (j : Fin n),
            (∀ q ∈ (R p).UOp j,
              opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p)))
                (chartSwapBar j) j q = f1ContactSymplect (Φ j p) (c j p) q) ∧
            (∀ y ∈ (R p).UY j, c j p y ≠ 0 ∧
              ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => Φ j x.1 x.2) (p, y))) ∧
        (∀ (j : Fin n), ∃ v : H3ModQ, ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore (ref j) ∧
          ∀ q ∈ U_sq j, dist (f1PhaseToContact q)
            (atlasCoord (O p₀.1 p₀.2).phiY
              ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
                ((O p₀.1 p₀.2).modPatch (ref j)).2 (v 0, v 1)) (ref j)) < ε) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
          AtlasInChart (R p₀).OY ((R p₀).Q 0 ab1 ab2 z) j ∧
          f1ContactToPhase (atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z) j) 1 ∈ U_sq j ∧
          opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p₀))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p₀)))
            (chartSwapBar j) j (f1ContactToPhase (atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z) j) 1) ∈
            f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j)) ∧
        (∀ (j : Fin n), IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ IsOpen (U_tgt j) ∧ f1IsConic (U_tgt j)) ∧
        -- (2f) Sky-core glue on `Ω_fin_bar` (barred side, centre `p₀bar`)
        (∀ pb ∈ Ω_fin_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : Fin n),
          AtlasInChart (O pb.1 pb.2).OY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) →
          atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) ∈ (R_bar pb).UY i →
          AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i ∧
          atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i =
            atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i)) ∧
        (∀ pb ∈ Ω_fin_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : Fin n),
          AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i →
          AtlasInChart (O pb.1 pb.2).OY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) ∧
          atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) =
            atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i) ∧
        (∀ pb ∈ Ω_fin_bar, ∀ (i : Fin n), ∀ q ∈ U_sq_bar i, q ∈ (R_bar pb).UOp i ∧ f1PhaseToContact q ∈ (R_bar pb).UY i) ∧
        (∃ (Φ_bar : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt) (c_bar : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ),
          ∀ pb ∈ Ω_fin_bar, ∀ (i : Fin n),
            (∀ q ∈ (R_bar pb).UOp i,
              opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pb))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb)))
                (chartSwap i) i q = f1ContactSymplect (Φ_bar i pb) (c_bar i pb) q) ∧
            (∀ u ∈ (R_bar pb).UY i, c_bar i pb u ≠ 0 ∧
              ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => Φ_bar i x.1 x.2) (pb, u))) ∧
        (∀ (i : Fin n), ∃ v : H3ModQ, ((p₀bar, (0 : MPt)), v) ∈ F.base.labelledCore (refBar i) ∧
          ∀ q ∈ U_sq_bar i, dist (f1PhaseToContact q)
            (atlasCoord (O p₀bar.1 p₀bar.2).phiY
              ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
                ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v 0, v 1)) (refBar i)) < ε) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
          AtlasInChart (R_bar p₀bar).OY ((R_bar p₀bar).Q 0 ab1 ab2 z) i ∧
          f1ContactToPhase (atlasCoord (R_bar p₀bar).phiY ((R_bar p₀bar).Q 0 ab1 ab2 z) i) 1 ∈ U_sq_bar i ∧
          opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 p₀bar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p₀bar)))
            (chartSwap i) i (f1ContactToPhase (atlasCoord (R_bar p₀bar).phiY ((R_bar p₀bar).Q 0 ab1 ab2 z) i) 1) ∈
            f1ConjPhaseSet (U_sq (chartSwap i) ∩ U_tgt i)) ∧
        (∀ (i : Fin n), IsOpen (U_sq_bar i) ∧ f1IsConic (U_sq_bar i) ∧ IsOpen (U_tgt_bar i) ∧ f1IsConic (U_tgt_bar i))

end ProjectiveTwistorEinsteinGerms.Cards

end
