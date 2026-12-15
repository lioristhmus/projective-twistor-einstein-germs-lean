module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4b: Finite Paired Compact Cover, Global Overlap Gluing, Non-Vacuous B5 Triple Cocycle, and Common Gevrey-1 Bounds
(`T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) delivering the complete
Parts 1–2 compact-cover gluing package (`IsPairedLorentzRealFamilyLiftV1` Clauses `(b)`, `(c)`,
`(d)`, `(e)` verbatim, plus B8 induced sky-chart membership on every chart `Ω m`):
1. Finite `h4ConjParamV1`-paired open cover `{Ω m}_{m : Fin M}` of compact `K_sym` inside `Ω₀`,
   with uniform refinement size `n > 0` and `paramSwap` fixed on real-intersecting charts;
2. Full `IsRootedOpRealFamilyChartV1`, base-map identity, `J6LorentzDualityNaturality`, and B8
   induced sky-chart membership on every chart `Ω m`;
3. Global pairwise `IsRootedOpRealFamilyOverlapGluingV1` for ALL `(m₁, m₂) : Fin M × Fin M` via
   unique jointly holomorphic normalized unitary comparison families `P_gl m₁ m₂`;
4. Non-vacuous B5 `W3` triple-overlap sky coverage AND exact triple-overlap associator cocycle
   `(P₁₂ * O_p.phiOp b₁ b₂ P₂₃) * O_p.COp b₁ b₂ b₃ = JOp₁ (Obar_p.COp a₁ a₂ a₃) * P₁₃` on `W3`;
5. Common uniform Gevrey-1 bounds `(M_bd, A_bd)` across all finite charts `m : Fin M` and indices
   `j : Fin n`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4b: finite paired compact cover `{Ω m}_{m : Fin M}` of `K_sym`, full
`IsRootedOpRealFamilyChartV1Projective` + `J6LorentzDualityNaturality` + B8 on every chart, global pairwise
`IsRootedOpRealFamilyOverlapGluingV1`, non-vacuous B5 `W3` sky coverage & triple-overlap associator
cocycle, and common uniform Gevrey-1 bounds (`IsPairedLorentzRealFamilyLiftV1Projective` Clauses b–e). -/
def T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1 : Prop :=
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
    ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
      (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
      (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
      (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
      (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
      (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
      (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
      (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
      (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
      (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
      (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
      (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
      let Ω_cov : Set (H1PassiveParameterV1 k) := ⋃ m : Fin M, Ω m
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
        IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (ρ_base m) n (ref m) (ref m')
          (chartSwap m) (chartSwap m') (R m) (R m') (h_to m) (h_to m') (h_from m)
          (J_aff_orig m) (J_aff_orig m') (J_aff m) (J_aff m')
          (U_tgt m) (U_tgt m') (U_sq m) (U_sq m') (U_ov m)
          (JOp m) (JOp m') (TOp m) (ZOp m) (ZOp m') (jMod m) (jMod m') (comp m)
          (V_mod m) (V_mod m') (V_mid m) (V_mid m') (V_sq m) (q0 m) (rZ m) (rTh m)
          (phi_st m) (straight m) (iso m) (isoInv m) (isoInv m') (τ_J m) (τ_J m') ∧
        (∀ p ∈ Ω m,
          let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
          (J_aff_orig m p).base =ᶠ[𝓝 (0 : MPt)]
            (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (pbar, y)) (ψ_exp (p, x))) ∧
          J6LorentzDualityNaturality (L p.1 p.2) (comp m p)) ∧
        (∀ p ∈ Ω m, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref m j, y) →
          y ∈ (R m p).UY j → AtlasInChart (R m p).OY ((R m p).Q 0 ab1' ab2' z') j)) ∧
      -- Clause (d): Pairwise `IsRootedOpRealFamilyOverlapGluingV1` + B5 `W3` coverage + triple cocycle
      (∀ m₁ m₂ : Fin M,
        let m₁' : Fin M := paramSwap m₁
        let m₂' : Fin M := paramSwap m₂
        IsRootedOpRealFamilyOverlapGluingV1 O (Ω m₁) (Ω m₂) n n
          (ref m₁) (ref m₁') (ref m₂) (ref m₂')
          (chartSwap m₁) (chartSwap m₁') (chartSwap m₂) (chartSwap m₂')
          (R m₁) (R m₁') (R m₂) (R m₂') (J_aff m₁) (J_aff m₁') (J_aff m₂) (J_aff m₂')
          (JOp m₁) (JOp m₂) (ZOp m₁) (ZOp m₂) (jMod m₁) (jMod m₂)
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
            let a₁ : ι := ref m₁' i₁
            let a₂ : ι := ref m₂' i₂
            let a₃ : ι := ref m₃' i₃
            let b₁ : ι := ref m₁ (chartSwap m₁ i₁)
            let b₂ : ι := ref m₂ (chartSwap m₂ i₂)
            let b₃ : ι := ref m₃ (chartSwap m₃ i₃)
            let q₁ : F1PhasePt :=
              f1ContactToPhase (atlasCoord (R m₁ p).phiY ((R m₁ p).Q 0 ab1 ab2 z) (chartSwap m₁ i₁)) t
            AtlasInChart (R m₁ p).OY ((R m₁ p).Q 0 ab1 ab2 z) (chartSwap m₁ i₁) ∧
            AtlasInChart (R m₂ p).OY ((R m₂ p).Q 0 ab1 ab2 z) (chartSwap m₂ i₂) ∧
            AtlasInChart (R m₃ p).OY ((R m₃ p).Q 0 ab1 ab2 z) (chartSwap m₃ i₃) ∧
            q₁ ∈ W_gl m₁ m₂ i₁ i₂ ∩ W_gl m₁ m₃ i₁ i₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
            f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q₁ ∈ W_gl m₂ m₃ i₂ i₃ ∧
            opCompPhaseMap (conjOpTuple (R m₁' pbar)) (conjCalibratedAffineHom (J_aff m₁' pbar))
              i₁ (chartSwap m₁ i₁) q₁ ∈ Obar_p.O3Op a₁ a₂ a₃) ∧
      (∀ (m₁ m₂ m₃ : Fin M) (i₁ i₂ i₃ : Fin n),
        let m₁' : Fin M := paramSwap m₁
        let m₂' : Fin M := paramSwap m₂
        let m₃' : Fin M := paramSwap m₃
        let a₁ : ι := ref m₁' i₁
        let a₂ : ι := ref m₂' i₂
        let a₃ : ι := ref m₃' i₃
        let b₁ : ι := ref m₁ (chartSwap m₁ i₁)
        let b₂ : ι := ref m₂ (chartSwap m₂ i₂)
        let b₃ : ι := ref m₃ (chartSwap m₃ i₃)
        ∀ p ∈ Ω m₁ ∩ Ω m₂ ∩ Ω m₃,
          let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
          let O_p : IndependentOperatorTuple ι := O p.1 p.2
          let Obar_p : IndependentOperatorTuple ι := h4ConjParamOpV1 O p
          let W3 : Set F1PhasePt :=
            {q : F1PhasePt |
              q ∈ W_gl m₁ m₂ i₁ i₂ ∩ W_gl m₁ m₃ i₁ i₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
              f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q ∈ W_gl m₂ m₃ i₂ i₃ ∧
              opCompPhaseMap (conjOpTuple (R m₁' pbar)) (conjCalibratedAffineHom (J_aff m₁' pbar))
                i₁ (chartSwap m₁ i₁) q ∈ Obar_p.O3Op a₁ a₂ a₃}
          f1ZEqOn W3
            (f1ZProd 0 0
              (f1ZProd 0 0 (P_gl m₁ m₂ p i₁ i₂) (O_p.phiOp b₁ b₂ (P_gl m₂ m₃ p i₂ i₃)))
              (O_p.COp b₁ b₂ b₃))
            (f1ZProd 0 0 (JOp m₁ p i₁ (Obar_p.COp a₁ a₂ a₃)) (P_gl m₁ m₃ p i₁ i₃))) ∧
      -- Clause (e): Common uniform Gevrey-1 bounds across all finite charts `m : Fin M`
      (∀ (K_p : Fin M → Set (H1PassiveParameterV1 k))
        (K_sq : Fin M → Fin n → Set F1PhasePt),
        (∀ m, IsCompact (K_p m) ∧ K_p m ⊆ Ω m) →
        (∀ m j, IsCompact (K_sq m j) ∧ K_sq m j ⊆ U_sq m j) →
        ∃ M_bd A_bd : ℝ, ∀ m j,
          f1DropHasUniformGevrey (K_p m) (K_sq m j)
            (fun p : H1PassiveParameterV1 k => f1ToDrop 0 (ZOp m p j)) M_bd A_bd)

end ProjectiveTwistorEinsteinGerms.Cards

end
