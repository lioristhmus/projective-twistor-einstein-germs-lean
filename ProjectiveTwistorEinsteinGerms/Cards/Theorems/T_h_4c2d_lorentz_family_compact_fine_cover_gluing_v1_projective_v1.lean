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

/-- H.4 for the Lorentz family. Assume the relative graph condition on the
original labelled central skies and a local paired rooted construction at
arbitrary precision. At each prescribed positive tolerance a single finite
paired cover of the entire compact parameter set works for all the data
below. Both sides of each actual chart satisfy the fine comparison hypotheses.
Every active pair of cores in the unit bidisk lies in the chosen comparison
domains. The same units satisfy the triple equation on domains covering the
whole sky, and the square operators have common Gevrey bounds. -/
def T_h_4c2d_lorentz_family_compact_fine_cover_gluing_v1_projective_v1 : Prop :=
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
    -- Relative B2 only at the same two original retained labelled endpoints.
      (∀ (i j : ι) (p : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ), p ∈ Ω₀ →
        ((p, (0 : MPt)), v₁) ∈ F.base.labelledCore i →
        ((p, (0 : MPt)), v₂) ∈ F.base.labelledCore j →
        let Q := O p.1 p.2
        let y₁ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch i).1 (Q.modPatch i).2 (v₁ 0,v₁ 1)) i
        let y₂ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch j).1 (Q.modPatch j).2 (v₂ 0,v₂ 1)) j
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω₀ ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
    -- Local paired rooted real-structure chart producer around every `p₀ ∈ K_sym` for any `ε > 0`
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
        (∀ p ∈ Ω_p, (J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
        (∀ pb ∈ Ω_pb, (J_aff_orig_bar pb).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 pb, y)) (ψ_exp (pb, x)))) ∧
        (∀ p ∈ Ω_p, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₀) (y : P9Pt),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
          y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j) ∧
        (∀ pb ∈ Ω_pb, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₀) (y : P9Pt),
          AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (refBar j, y) →
          y ∈ (R_bar pb).UY j → AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1' ab2' z') j) ∧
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
    ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
      (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
      (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
      (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
      (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
      let Ω_cov : Set (H1PassiveParameterV1 k) := ⋃ m : Fin M, Ω m
      (∀ m : Fin M,
        let m' := paramSwap m
        (A m').center = h4ConjParamV1 (A m).center ∧
        IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ ε (Ω m) (A m) (A m') ∧
        IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ ε (h4ConjParamV1 ⁻¹' Ω m) (A m') (A m)) ∧
      (∀ m₁ m₂ : Fin M,
        ∀ p ∈ Ω m₁ ∩ Ω m₂, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∀ j₁ j₂ : Fin n, (A m₁).InCore p j₁ ab1 ab2 z → (A m₂).InCore p j₂ ab1 ab2 z →
            AtlasInChart ((A m₁).R p).OY (((A m₁).R p).Q 0 ab1 ab2 z) j₁ ∧
            AtlasInChart ((A m₂).R p).OY (((A m₂).R p).Q 0 ab1 ab2 z) j₂ ∧
            ∀ t : ℂ, t ≠ 0 →
              f1ContactToPhase (atlasCoord ((A m₁).R p).phiY (((A m₁).R p).Q 0 ab1 ab2 z) j₁) t ∈
                W_gl m₁ m₂ ((A (paramSwap m₁)).chartSwap j₁) ((A (paramSwap m₂)).chartSwap j₂)) ∧
      -- Clause (b): Finite paired parameter-chart cover of `K_sym`
      0 < n ∧ IsOpen Ω_cov ∧ K_sym ⊆ Ω_cov ∧ Ω_cov ⊆ Ω₀ ∧
      (∀ m : Fin M,
        paramSwap (paramSwap m) = m ∧
        Ω m ⊆ Ω₀ ∧
        Ω (paramSwap m) = h4ConjParamV1 ⁻¹' (Ω m) ∧
        (∀ p ∈ Ω m, h4ConjParamV1 p = p → paramSwap m = m)) ∧
      -- Clause (c): Full `IsRootedOpRealFamilyChartV1Projective` + base-map + `J6LorentzDualityNaturality` + B8
      (∀ m : Fin M,
        let m' : Fin M := paramSwap m
        IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (A m).ρ_base n (A m).ref (A m').ref
          (A m).chartSwap (A m').chartSwap (A m).R (A m').R (A m).h_to (A m').h_to (A m).h_from
          (A m).J_aff_orig (A m').J_aff_orig (A m).J_aff (A m').J_aff
          (A m).U_tgt (A m').U_tgt (A m).U_sq (A m').U_sq (A m).U_ov
          (A m).JOp (A m').JOp (A m).TOp (A m).ZOp (A m').ZOp (A m).jMod (A m').jMod (A m).comp
          (A m).V_mod (A m').V_mod (A m).V_mid (A m').V_mid (A m).V_sq (A m).q0 (A m).rZ (A m).rTh
          (A m).phi_st (A m).straight (A m).iso (A m).isoInv (A m').isoInv (A m).τ_J (A m').τ_J ∧
        (∀ p ∈ Ω m,
          let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
          ((A m).J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
            (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (pbar, y)) (ψ_exp (p, x))) ∧
          J6LorentzDualityNaturality (L p.1 p.2) ((A m).comp p)) ∧
        (∀ p ∈ Ω m, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') ((A m).ref j, y) →
          y ∈ ((A m).R p).UY j → AtlasInChart ((A m).R p).OY (((A m).R p).Q 0 ab1' ab2' z') j)) ∧
      -- Clause (d): Pairwise `IsRootedOpRealFamilyOverlapGluingV1` + B5 `W3` coverage + triple cocycle
      (∀ m₁ m₂ : Fin M,
        let m₁' : Fin M := paramSwap m₁
        let m₂' : Fin M := paramSwap m₂
        IsRootedOpRealFamilyOverlapGluingV1 O (Ω m₁) (Ω m₂) n n
          (A m₁).ref (A m₁').ref (A m₂).ref (A m₂').ref
          (A m₁).chartSwap (A m₁').chartSwap (A m₂).chartSwap (A m₂').chartSwap
          (A m₁).R (A m₁').R (A m₂).R (A m₂').R (A m₁).J_aff (A m₁').J_aff (A m₂).J_aff (A m₂').J_aff
          (A m₁).JOp (A m₂).JOp (A m₁).ZOp (A m₂).ZOp (A m₁).jMod (A m₂).jMod
          (W_gl m₁ m₂) (W_gl m₁' m₂') (P_gl m₁ m₂) (P_gl m₁' m₂')) ∧
      (∀ (m₁ m₂ m₃ : Fin M) (p : H1PassiveParameterV1 k),
        p ∈ Ω m₁ ∩ Ω m₂ ∩ Ω m₃ →
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
          let m₁' : Fin M := paramSwap m₁
          let m₂' : Fin M := paramSwap m₂
          let m₃' : Fin M := paramSwap m₃
          let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
          let O_p : IndependentOperatorTuple ι := O p.1 p.2
          let Obar_p : IndependentOperatorTuple ι := h4ConjParamOpV1 O p
          ∃ i₁ i₂ i₃ : Fin n,
            let a₁ : ι := (A m₁').ref i₁
            let a₂ : ι := (A m₂').ref i₂
            let a₃ : ι := (A m₃').ref i₃
            let b₁ : ι := (A m₁).ref ((A m₁).chartSwap i₁)
            let b₂ : ι := (A m₂).ref ((A m₂).chartSwap i₂)
            let b₃ : ι := (A m₃).ref ((A m₃).chartSwap i₃)
            let q₁ : F1PhasePt :=
              f1ContactToPhase (atlasCoord ((A m₁).R p).phiY (((A m₁).R p).Q 0 ab1 ab2 z) ((A m₁).chartSwap i₁)) t
            AtlasInChart ((A m₁).R p).OY (((A m₁).R p).Q 0 ab1 ab2 z) ((A m₁).chartSwap i₁) ∧
            AtlasInChart ((A m₂).R p).OY (((A m₂).R p).Q 0 ab1 ab2 z) ((A m₂).chartSwap i₂) ∧
            AtlasInChart ((A m₃).R p).OY (((A m₃).R p).Q 0 ab1 ab2 z) ((A m₃).chartSwap i₃) ∧
            q₁ ∈ W_gl m₁ m₂ i₁ i₂ ∩ W_gl m₁ m₃ i₁ i₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
            f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q₁ ∈ W_gl m₂ m₃ i₂ i₃ ∧
            opCompPhaseMap (conjOpTuple ((A m₁').R pbar)) (conjCalibratedAffineHom ((A m₁').J_aff pbar))
              i₁ ((A m₁).chartSwap i₁) q₁ ∈ Obar_p.O3Op a₁ a₂ a₃) ∧
      (∀ (m₁ m₂ m₃ : Fin M) (i₁ i₂ i₃ : Fin n),
        let m₁' : Fin M := paramSwap m₁
        let m₂' : Fin M := paramSwap m₂
        let m₃' : Fin M := paramSwap m₃
        let a₁ : ι := (A m₁').ref i₁
        let a₂ : ι := (A m₂').ref i₂
        let a₃ : ι := (A m₃').ref i₃
        let b₁ : ι := (A m₁).ref ((A m₁).chartSwap i₁)
        let b₂ : ι := (A m₂).ref ((A m₂).chartSwap i₂)
        let b₃ : ι := (A m₃).ref ((A m₃).chartSwap i₃)
        ∀ p ∈ Ω m₁ ∩ Ω m₂ ∩ Ω m₃,
          let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
          let O_p : IndependentOperatorTuple ι := O p.1 p.2
          let Obar_p : IndependentOperatorTuple ι := h4ConjParamOpV1 O p
          let W3 : Set F1PhasePt :=
            {q : F1PhasePt |
              q ∈ W_gl m₁ m₂ i₁ i₂ ∩ W_gl m₁ m₃ i₁ i₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
              f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q ∈ W_gl m₂ m₃ i₂ i₃ ∧
              opCompPhaseMap (conjOpTuple ((A m₁').R pbar)) (conjCalibratedAffineHom ((A m₁').J_aff pbar))
                i₁ ((A m₁).chartSwap i₁) q ∈ Obar_p.O3Op a₁ a₂ a₃}
          f1ZEqOn W3
            (f1ZProd 0 0
              (f1ZProd 0 0 (P_gl m₁ m₂ p i₁ i₂) (O_p.phiOp b₁ b₂ (P_gl m₂ m₃ p i₂ i₃)))
              (O_p.COp b₁ b₂ b₃))
            (f1ZProd 0 0 ((A m₁).JOp p i₁ (Obar_p.COp a₁ a₂ a₃)) (P_gl m₁ m₃ p i₁ i₃))) ∧
      -- Clause (e): Common uniform Gevrey-1 bounds across all finite charts `m : Fin M`
      (∀ (K_p : Fin M → Set (H1PassiveParameterV1 k))
        (K_sq : Fin M → Fin n → Set F1PhasePt),
        (∀ m, IsCompact (K_p m) ∧ K_p m ⊆ Ω m) →
        (∀ m j, IsCompact (K_sq m j) ∧ K_sq m j ⊆ (A m).U_sq j) →
        ∃ M_bd A_bd : ℝ, ∀ m j,
          f1DropHasUniformGevrey (K_p m) (K_sq m j)
            (fun p : H1PassiveParameterV1 k => f1ToDrop 0 ((A m).ZOp p j)) M_bd A_bd)

end ProjectiveTwistorEinsteinGerms.Cards

end
