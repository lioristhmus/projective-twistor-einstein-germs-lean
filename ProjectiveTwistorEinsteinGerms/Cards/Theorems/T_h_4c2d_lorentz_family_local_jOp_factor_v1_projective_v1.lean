module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a2a1: Sky-Point `(p, z)` Continuity (under B8) & Local Subchart `JOp` Factorization
(`T_h_4c2d_lorentz_family_local_jOp_factor_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) providing two local
analytic building blocks for S3.4:

1. **Sky-point `(p, z)` continuity (with B8 induced sky-chart membership)**: for any
   `IsRootedOpRealFamilyChartV1` obeying the B8 induced sky-chart property, any `p₀ ∈ Ω_m`, any
   sky point `(ab1, ab2, z₀)` in chart `j₁` whose symplectization lift lies in an open conic
   `U_open ⊆ U_tgt (chartSwapBar j₁)`, there exist open `Ω' ∋ p₀` and open `W_z ∋ z₀` on which
   `AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j₁` holds and the lifted ray stays in `U_open`.
2. **Local subchart `JOp` factorization & `Ω''`-preservation**: given a paired pair of charts
   `hCh` on `Ω_m` and `hCh_bar` on `Ωbar_m := h4ConjParamV1 ⁻¹' Ω_m`, and any `(p₀, i, q₀)` with
   `q₀ ∈ U_sq (chartSwap i)` and `Φ_J p₀ q₀ ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar (chartSwap i))`,
   constructs open `Ω' ∋ p₀` (`⊆ Ω_m`) and open conic `(V_src, V_tgt)` around `(Φ_J p₀ q₀, q₀)`
   on which `Φ_J` is jointly analytic (`AnalyticOnNhd ℂ`), `Φ_J` and `Φ_J_inv` are mutual inverses,
   and `JOp p i` preserves `f4FamilyIsAnalytic` on **every** open subset `Ω'' ⊆ Ω'`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a2a1: sky-point `(p, z)` continuity (under B8) and local `Ω''`-subchart `f4FamilyIsAnalytic`
preservation + mutual-inverse joint holomorphy for `JOp`. -/
def T_h_4c2d_lorentz_family_local_jOp_factor_v1_projective_v1 : Prop :=
  -- (1) Local sky-point `(p, z)` continuity & open conic tube stability (under B8)
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
      (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
      (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
      (U_ov : Fin n → Fin n → Set F1PhasePt)
      (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
      (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
      (V_mod V_mod_bar V_mid V_mid_bar V_sq : Fin n → Set H3ModQ)
      (q0 : Fin n → ℂ × ℂ) (rZ rTh : ℝ)
      (phi_st : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
      (straight : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (iso isoInv isoInv_bar τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (p₀ : H1PassiveParameterV1 k) (ab1 ab2 : Bool) (z₀ : ℂ × ℂ) (j₁ : Fin n)
      (U_open : Set F1PhasePt),
      IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n ref refBar chartSwap chartSwapBar R R_bar
        h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
        U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
        jMod jMod_bar comp V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh
        phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar →
      (∀ p ∈ Ω_m, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
        AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
        y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j) →
      p₀ ∈ Ω_m →
      AtlasInChart (R p₀).OY ((R p₀).Q 0 ab1 ab2 z₀) j₁ →
      IsOpen U_open → f1IsConic U_open → U_open ⊆ U_tgt (chartSwapBar j₁) →
      f1ContactToPhase (atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z₀) j₁) 1 ∈ U_open →
      ∃ (Ω' : Set (H1PassiveParameterV1 k)) (W_z : Set (ℂ × ℂ)),
        IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_m ∧
        IsOpen W_z ∧ z₀ ∈ W_z ∧
        ∀ p ∈ Ω', ∀ z ∈ W_z,
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j₁ ∧
          ∀ t : ℂ, t ≠ 0 →
            f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j₁) t ∈ U_open) ∧
  -- (2) Local `Ω''`-subchart `f4FamilyIsAnalytic` preservation & mutual-inverse phase maps for `JOp`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base ρ_bar : ℝ)
      (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
      (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from h_from_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
      (U_ov U_ov_bar : Fin n → Fin n → Set F1PhasePt)
      (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (TOp TOp_bar : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
      (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
      (V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar : Fin n → Set H3ModQ)
      (q0 q0_bar : Fin n → ℂ × ℂ) (rZ rTh rZ_bar rTh_bar : ℝ)
      (phi_st phi_st_bar : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
      (straight straight_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (iso isoInv iso_bar isoInv_bar τ_J τ_J_bar :
        H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (p₀ : H1PassiveParameterV1 k) (i : Fin n) (q₀ : F1PhasePt),
      let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
      let j : Fin n := chartSwap i
      let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
        fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
      let Rbar_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
        fun pb => conjOpTuple (R (h4ConjParamV1 pb))
      let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
        fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
      let J_rev_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
        fun pb => conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb))
      let Φ_J : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p => opCompPhaseMap (Rbar p) (J_rev p) i j
      let Φ_J_inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p r =>
          let s := opCompPhaseMap (Rbar_bar (h4ConjParamV1 p)) (J_rev_bar (h4ConjParamV1 p))
            j i (conjVec r.1, conjVec r.2)
          (conjVec s.1, conjVec s.2)
      IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n ref refBar chartSwap chartSwapBar R R_bar
        h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
        U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
        jMod jMod_bar comp V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh
        phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar →
      IsRootedOpRealFamilyChartV1Projective F f₁ Ωbar_m ρ_bar n refBar ref chartSwapBar chartSwap R_bar R
        h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff
        U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar ZOp_bar ZOp
        jMod_bar jMod comp_bar V_mod_bar V_mod V_mid_bar V_mid V_sq_bar q0_bar
        rZ_bar rTh_bar phi_st_bar straight_bar iso_bar isoInv_bar isoInv τ_J_bar τ_J →
      p₀ ∈ Ω_m →
      q₀ ∈ U_sq j →
      Φ_J p₀ q₀ ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) →
      ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r_in : ℝ) (V_src V_tgt : Set F1PhasePt),
        IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_m ∧ 0 < r_in ∧
        IsOpen V_src ∧ f1IsConic V_src ∧ V_src ⊆ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) ∧
        IsOpen V_tgt ∧ f1IsConic V_tgt ∧
        h2ConicTube (p9ToH2Pt (f1PhaseToContact q₀)) r_in ⊆ V_tgt ∧ V_tgt ⊆ U_sq j ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J x.1 x.2) (Ω' ×ˢ V_tgt) ∧
        (∀ p ∈ Ω', Set.MapsTo (Φ_J p) V_tgt V_src) ∧
        (∀ p ∈ Ω', ∀ q ∈ V_tgt, Φ_J_inv p (Φ_J p q) = q) ∧
        (∀ p ∈ Ω', ∀ r ∈ V_src, Φ_J p (Φ_J_inv p r) = r) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt)
            (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω' →
          IsOpen W_src → f1IsConic W_src → W_src ⊆ V_src →
          IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ V_tgt →
          (∀ p ∈ Ω'', Set.MapsTo (Φ_J p) W_tgt W_src) →
          f4FamilyIsAnalytic m Ω'' W_src P →
          f4FamilyIsAnalytic m Ω'' W_tgt (fun p => JOp p i (P p))))

end ProjectiveTwistorEinsteinGerms.Cards

end
