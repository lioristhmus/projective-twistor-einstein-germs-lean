module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_real_chart_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- On a nonempty compact conjugation-invariant parameter set with local
paired rooted charts at arbitrary precision, choose a finite paired cover
with a uniform positive buffer and a common chart size. Every open
restriction of a chosen chart keeps its old labelled center, closed sky
cores, base germ and both moving-coordinate estimates. -/
def T_h_4c2d_lorentz_family_paired_fine_cover_pad_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point),
    IsCompact K_sym → K_sym.Nonempty →
    (∀ p ∈ K_sym, h4ConjParamV1 p ∈ K_sym) →
    IsOpen Ω₀ → K_sym ⊆ Ω₀ → Ω₀ ⊆ F.param →
    (∀ p ∈ Ω₀, h4ConjParamV1 p ∈ Ω₀) →
    -- Local paired rooted real-structure chart producer around every `p₀ ∈ K_sym` for any `ε > 0`
    -- (matching S3.3 Clause 2 + S3.1 base-map identity + `labelledCore`-close closed sky-cores)
    (∀ (p₀ : H1PassiveParameterV1 k), p₀ ∈ K_sym → ∀ ε : ℝ, 0 < ε →
      ∃ (Ω_p : Set (H1PassiveParameterV1 k)) (ρ_p ρ_bar : ℝ) (n₀ : ℕ)
        (ref refBar : Fin n₀ → ι) (chartSwap chartSwapBar : Fin n₀ → Fin n₀)
        (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₀))
        (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₀))
        (h_from h_from_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) ι)
        (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
        (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) (Fin n₀))
        (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n₀ → Set F1PhasePt)
        (U_ov U_ov_bar : Fin n₀ → Fin n₀ → Set F1PhasePt)
        (JOp JOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
        (TOp TOp_bar : H1PassiveParameterV1 k → Fin n₀ → Fin n₀ → F1ZSym)
        (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym)
        (jMod jMod_bar : H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
        (comp comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₀) (Fin n₀))
        (V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar : Fin n₀ → Set H3ModQ)
        (q0 q0_bar : Fin n₀ → ℂ × ℂ) (rZ rTh rZ_bar rTh_bar : ℝ)
        (phi_st phi_st_bar : H1PassiveParameterV1 k → Fin n₀ → F1PhasePt → F1PhasePt)
        (straight straight_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
        (iso isoInv iso_bar isoInv_bar τ_J τ_J_bar :
          H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
        (InCore InCore_bar : H1PassiveParameterV1 k → Fin n₀ → Bool → Bool → ℂ × ℂ → Prop),
        let Ω_pb := h4ConjParamV1 ⁻¹' Ω_p
        let p₀bar := h4ConjParamV1 p₀
        IsOpen Ω_p ∧ p₀ ∈ Ω_p ∧ Ω_p ⊆ Ω₀ ∧ 0 < n₀ ∧
        (p₀bar = p₀ → Ω_pb = Ω_p ∧
          refBar = ref ∧ chartSwapBar = chartSwap ∧
          R_bar = R ∧ h_to_bar = h_to ∧ h_from_bar = h_from ∧
          J_aff_orig_bar = J_aff_orig ∧ J_aff_bar = J_aff ∧
          U_tgt_bar = U_tgt ∧ U_sq_bar = U_sq ∧ U_ov_bar = U_ov ∧
          JOp_bar = JOp ∧ TOp_bar = TOp ∧ ZOp_bar = ZOp ∧ jMod_bar = jMod ∧ comp_bar = comp ∧
          V_mod_bar = V_mod ∧ V_mid_bar = V_mid ∧ V_sq_bar = V_sq ∧ q0_bar = q0 ∧
          rZ_bar = rZ ∧ rTh_bar = rTh ∧ ρ_bar = ρ_p ∧
          phi_st_bar = phi_st ∧ straight_bar = straight ∧
          iso_bar = iso ∧ isoInv_bar = isoInv ∧ τ_J_bar = τ_J ∧ InCore_bar = InCore) ∧
        (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_p →
          IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_p n₀ ref refBar chartSwap chartSwapBar R R_bar
            h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
            U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
            V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar) ∧
        (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_pb →
          IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_bar n₀ refBar ref chartSwapBar chartSwap R_bar R
            h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff
            U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar ZOp_bar ZOp jMod_bar jMod comp_bar
            V_mod_bar V_mod V_mid_bar V_mid V_sq_bar q0_bar rZ_bar rTh_bar phi_st_bar straight_bar
            iso_bar isoInv_bar isoInv τ_J_bar τ_J) ∧
        -- Base-map identity on `Ω_p` and `Ω_pb`
        (∀ p ∈ Ω_p, (J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
        (∀ pb ∈ Ω_pb, (J_aff_orig_bar pb).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 pb, y)) (ψ_exp (pb, x)))) ∧
        -- B8 induced sky-chart membership on `Ω_p` and `Ω_pb`
        (∀ p ∈ Ω_p, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₀) (y : P9Pt),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
          y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j) ∧
        (∀ pb ∈ Ω_pb, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₀) (y : P9Pt),
          AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (refBar j, y) →
          y ∈ (R_bar pb).UY j → AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1' ab2' z') j) ∧
        -- Closed sky-core predicates `InCore` / `InCore_bar` within `ε` of `F.base.labelledCore` at `p₀` / `p₀bar`
        (∀ (j : Fin n₀) (ab1 ab2 : Bool),
          IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_p ∧ ¬ InCore x.1 j ab1 ab2 x.2}) ∧
        (∀ (j : Fin n₀) (ab1 ab2 : Bool),
          IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_pb ∧ ¬ InCore_bar x.1 j ab1 ab2 x.2}) ∧
        (∀ p ∈ Ω_p, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∃ j : Fin n₀, InCore p j ab1 ab2 z) ∧
        (∀ pb ∈ Ω_pb, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∃ j : Fin n₀, InCore_bar pb j ab1 ab2 z) ∧
        (∀ p ∈ Ω_p, ∀ (j : Fin n₀) (ab1 ab2 : Bool) (z : ℂ × ℂ), InCore p j ab1 ab2 z →
          let i := chartSwapBar j
          let q₁ := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) 1
          let qbar₁ := opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p)))
            (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i j q₁
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
          q₁ ∈ U_sq j ∧
          qbar₁ ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) ∧
          (∃ v₁ : H3ModQ, ((p₀, (0 : MPt)), v₁) ∈ F.base.labelledCore (ref j) ∧
            dist (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j)
              (atlasCoord (O p₀.1 p₀.2).phiY
                ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
                  ((O p₀.1 p₀.2).modPatch (ref j)).2 (v₁ 0, v₁ 1)) (ref j)) < ε) ∧
          (∃ v₂ : H3ModQ, ((p₀bar, (0 : MPt)), v₂) ∈ F.base.labelledCore (refBar i) ∧
            dist (conjVec (f1PhaseToContact qbar₁))
              (atlasCoord (O p₀bar.1 p₀bar.2).phiY
                ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
                  ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v₂ 0, v₂ 1)) (refBar i)) < ε)) ∧
        (∀ pb ∈ Ω_pb, ∀ (i : Fin n₀) (ab1 ab2 : Bool) (z : ℂ × ℂ), InCore_bar pb i ab1 ab2 z →
          let j := chartSwap i
          let r₁ := f1ContactToPhase (atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i) 1
          let rbar₁ := opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pb)))
            (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb))) j i r₁
          AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i ∧
          r₁ ∈ U_sq_bar i ∧
          rbar₁ ∈ f1ConjPhaseSet (U_sq j ∩ U_tgt i) ∧
          (∃ v₁ : H3ModQ, ((p₀bar, (0 : MPt)), v₁) ∈ F.base.labelledCore (refBar i) ∧
            dist (atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i)
              (atlasCoord (O p₀bar.1 p₀bar.2).phiY
                ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
                  ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v₁ 0, v₁ 1)) (refBar i)) < ε) ∧
          (∃ v₂ : H3ModQ, ((p₀, (0 : MPt)), v₂) ∈ F.base.labelledCore (ref j) ∧
            dist (conjVec (f1PhaseToContact rbar₁))
              (atlasCoord (O p₀.1 p₀.2).phiY
                ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
                  ((O p₀.1 p₀.2).modPatch (ref j)).2 (v₂ 0, v₂ 1)) (ref j)) < ε))) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (M₀ : ℕ) (swap₀ : Fin M₀ → Fin M₀)
      (Ω_raw Ω_mid : Fin M₀ → Set (H1PassiveParameterV1 k))
      (n : ℕ) (A : Fin M₀ → H4FineRealChartV1 (k := k) (ι := ι) n)
      (d_pad : ℝ),
      0 < n ∧ 0 < d_pad ∧
      K_sym ⊆ ⋃ m : Fin M₀, Ω_mid m ∧
      ∀ m : Fin M₀,
        let m' := swap₀ m
        swap₀ m' = m ∧
        IsOpen (Ω_raw m) ∧ IsOpen (Ω_mid m) ∧ Ω_raw m ⊆ Ω₀ ∧
        Ω_raw m' = h4ConjParamV1 ⁻¹' (Ω_raw m) ∧
        Ω_mid m' = h4ConjParamV1 ⁻¹' (Ω_mid m) ∧
        (∀ x ∈ Ω_mid m, Metric.ball x d_pad ⊆ Ω_raw m) ∧
        (∀ p ∈ Ω_raw m, h4ConjParamV1 p = p → m' = m) ∧
        (A m').center = h4ConjParamV1 (A m).center ∧
        (∀ p ∈ Ω_raw m, ((A m).J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
        ∀ Ω' : Set (H1PassiveParameterV1 k), IsOpen Ω' → Ω' ⊆ Ω_raw m →
          ∀ δ : ℝ, ε ≤ δ → IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ δ Ω' (A m) (A m')

end ProjectiveTwistorEinsteinGerms.Cards

end
