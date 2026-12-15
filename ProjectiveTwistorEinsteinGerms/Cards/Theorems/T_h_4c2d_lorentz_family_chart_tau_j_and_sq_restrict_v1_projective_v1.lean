module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2c2: Uniform Straightening on `R`, Holomorphic Normalized `τ_J`,
Acyclic Matching `B = τ_J`, and Standardized Module Real Square
(`T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1`)

Restriction-stable variant of `T_h_4c2d_lorentz_family_chart_tau_j_and_sq_v1`: the final
Clause (4) package holds on EVERY open `Ω ⊆ Ω_fin` (resp. `Ω ⊆ Ω_fin_bar`), not only on
`Ω_fin` itself; all other data and conclusions are unchanged.

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given a paired refined operator chart `(R, R_bar, J_aff, J_aff_bar, JOp, JOp_bar, ZOp, ZOp_bar)`
with paired straightenings & raw intertwiners (from `s3-3b2b1b` + `s3-3b2b2a` + `s3-3b2b2b`) and
intrinsic framed module comparison `(jMod, jMod_bar, comp, comp_bar)` with full root-atlas
anchoring & slice-window mark comparison (from `s3-3b2c1`):
1. Shrinks to a paired open subchart `Ω_fin ⊆ Ω_ep` (`p₀ ∈ Ω_fin`, symmetric when `p₀bar = p₀`)
   and uniform tube radii `0 < rZ`, `0 < rTh`;
2. Transfers `H1ChosenStraighteningV1` from `(O p, ref j)` to `(R p, j)` (and barred) at uniform
   `(rZ, rTh)` and proves `h1SymbolCone (V_sq j) ⊆ opPairedRealDmodSqV1` on BOTH sides;
3. Constructs jointly holomorphic normalized standard-coordinate module comparisons `(τ_J, τ_J_bar)`
   (with literal equality `τ_J_bar = τ_J` when self-conjugate), proving ALL of Clause (4) of
   `IsRootedOpRealFamilyChartV1` (straightening, sky coverage of `{V_sq j}`, acyclic `B = τ_J`
   matching and `h4JointModuleFamilyV1` preservation on `V_mid` and `V_sq`, and the standardized
   module real square `τ_J ∘ conj ∘ τ_J_bar ∘ conj = opStdModAct 0 d (straight ZOp)`) on BOTH
   `Ω_fin` and `Ω_fin_bar`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2c2: uniform straightening on `(R, R_bar)`, normalized `(τ_J, τ_J_bar)`,
acyclic `B = τ_J` matching, and standardized module real square on EVERY open `Ω ⊆ Ω_fin` and
`Ω ⊆ Ω_fin_bar`. -/
def T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_ep : Set (H1PassiveParameterV1 k)) (p₀ : H1PassiveParameterV1 k)
    (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (y_c u_c : Fin n → P9Pt)
    (r_0 r_0_bar r_tgt r_tgt_bar r_sq r_sq_bar : Fin n → ℝ)
    (Φ Φ_bar : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c c_bar : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_sq U_sq_bar : Fin n → Set F1PhasePt)
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (c_st c_st_bar : Fin n → α) (q_c q_c_bar : Fin n → H3ModQ)
    (r_mod r_mid r_sq_ang r_mod_bar r_mid_bar r_sq_ang_bar : Fin n → ℝ)
    (rZ_mod rTh_mod rZ_mid rTh_mid rZ_sq rTh_sq : Fin n → ℝ)
    (rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar rZ_sq_bar rTh_sq_bar : Fin n → ℝ)
    (U_st_rev U_st_rev_bar : Fin n → Set F1PhasePt)
    (phi_st phiInv_st phi_st_bar phiInv_st_bar : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight straightInv straight_bar straightInv_bar : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (iso isoInv iso_bar isoInv_bar : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec)
    (V_t1 V_s1 V_t1_bar V_s1_bar : Fin n → Set H3ModQ)
    (rZ_t1 rTh_t1 rZ_s1 rTh_s1 rZ_t1_bar rTh_t1_bar rZ_s1_bar rTh_s1_bar : Fin n → ℝ)
    (χ χInv χ_bar χInv_bar : Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ)
    (lam J lam_bar J_bar : Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ)
    (A AInv A_bar AInv_bar : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec),
    let Ω_ep_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_ep
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let SideHyp := fun (Ω_s : Set (H1PassiveParameterV1 k))
        (rf rfb : Fin n → ι) (sw swb : Fin n → Fin n)
        (yc _uc : Fin n → P9Pt) (r0 rt rsq : Fin n → ℝ)
        (Ph Phb : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt)
        (cc : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ)
        (RR RRb : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
        (Ja Jab : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
        (Usq : Fin n → Set F1PhasePt)
        (Jop : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (Zop : H1PassiveParameterV1 k → Fin n → F1ZSym)
        (jm jmb : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (cmp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
        (cst : Fin n → α) (qc qcb : Fin n → H3ModQ)
        (rmod rmid rsqa rmodb rmidb : Fin n → ℝ)
        (rZm rThm rZmi rThmi rZsq rThsq rZmb rThmb rZmib rThmib : Fin n → ℝ)
        (Urev Urevb : Fin n → Set F1PhasePt)
        (pst psti pstb pstib : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
        (st sti _stb stib : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym)
        (is isi : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec)
        (Vt1 Vs1 : Fin n → Set H3ModQ) (rZt1 rTht1 rZs1 rThs1 : Fin n → ℝ)
        (ch chi : Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ)
        (lm jj : Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ)
        (AA AAI : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) =>
      let RRbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) := fun p => conjOpTuple (RRb (h4ConjParamV1 p))
      let Jrev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) := fun p => conjCalibratedAffineHom (Jab (h4ConjParamV1 p))
      let Vm : Fin n → Set H3ModQ := fun j => Metric.ball (qc j) (rmod j)
      let Vmi : Fin n → Set H3ModQ := fun j => Metric.ball (qc j) (rmid j)
      let Vsq : Fin n → Set H3ModQ := fun j => Metric.ball (qc j) (rsqa j)
      let Vmb : Fin n → Set H3ModQ := fun i => Metric.ball (qcb i) (rmodb i)
      let Vmib : Fin n → Set H3ModQ := fun i => Metric.ball (qcb i) (rmidb i)
      let Φs : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun j p => f1ContactSymplect (Ph j p) (cc j p)
      let ΦIs : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun j p =>
        f1ContactSymplect (fun w => conjVec (Phb (swb j) (h4ConjParamV1 p) (conjVec w)))
          (fun w => (cc j p (conjVec (Phb (swb j) (h4ConjParamV1 p) (conjVec w))))⁻¹)
      let Φst : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun j p pt =>
        swapConjPhase (pstib (swb j) (h4ConjParamV1 p) (g5ConjPhasePt (Φs j p (pst j p pt))))
      let ΦstI : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun j p z =>
        psti j p (ΦIs j p (g5ConjPhasePt (pstb (swb j) (h4ConjParamV1 p) (swapConjPhase z))))
      let ψst : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun j p S =>
        st j p (Jop p (swb j) (f1ZConj (stib (swb j) (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
      (∀ j : Fin n,
        let i := swb j
        0 < rsq j ∧ rsq j < rt j ∧ rt j < r0 j ∧
        Usq j = h2ConicTube (p9ToH2Pt (yc j)) (rsq j) ∧
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Ph j q.1 q.2) (Ω_s ×ˢ Metric.ball (yc j) (r0 j)) ∧
        (∀ p ∈ Ω_s, ∀ y ∈ Metric.ball (yc j) (r0 j),
          cc j p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Ph j p y) (fderiv ℂ (Ph j p) y v) = cc j p y * p81ContactForm y v) ∧
          conjVec (Phb i (h4ConjParamV1 p) (conjVec (Ph j p y))) = y) ∧
        F.base.rootAtlas.index (cst j) = rf j ∧
        (∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X (cst j)) ∧
        (0 < rsqa j ∧ rsqa j < rmid j ∧ rmid j < rmod j ∧ Vm j ⊆ F.base.rootAtlas.V (cst j)) ∧
        (0 < rZsq j ∧ rZsq j ≤ rZmi j ∧ rZmi j ≤ rZm j ∧ rZm j ≤ rZt1 j) ∧
        (0 < rThsq j ∧ rThsq j ≤ rThmi j ∧ rThmi j ≤ rThm j ∧ rThm j ≤ rTht1 j) ∧
        (rZmb i ≤ rZs1 j ∧ rThmb i ≤ rThs1 j) ∧
        IsOpen (Urev j) ∧ f1IsConic (Urev j) ∧ Urev j ⊆ h2ConicTube (p9ToH2Pt (yc j)) (rt j) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => pst j x.1 x.2) (Ω_s ×ˢ h3Tube (Vm j) (rZm j) (rThm j)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => psti j x.1 x.2) (Ω_s ×ˢ Urev j) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp (rf j)) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Vm j) (rZm j) (rThm j) →
          (∀ p ∈ Ω'', Set.MapsTo (pst j p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun p => st j p (P p))) ∧
        (∀ p ∈ Ω_s,
          H1ChosenStraighteningV1 (O p.1 p.2) 0 (rf j) (qc j 0, qc j 1) (Vm j) (rZm j) (rThm j) (pst j p) (st j p) (is j p) (isi j p) ∧
          Set.MapsTo (pst j p) (h3Tube (Vm j) (rZm j) (rThm j)) (Urev j) ∧
          Set.MapsTo (pst j p) (h3Tube (Vsq j) (rZsq j) (rThsq j)) (Usq j) ∧
          (∀ pt ∈ h3Tube (Vm j) (rZm j) (rThm j), psti j p (pst j p pt) = pt) ∧
          (∀ z ∈ Urev j, pst j p (psti j p z) = z) ∧
          (∀ z ∈ Urev j, ∀ c' : ℂ, c' ≠ 0 → psti j p (z.1, c' • z.2) = ((psti j p z).1, c' • (psti j p z).2)) ∧
          f1IsSheafLocalOpMap (h3Tube (Vm j) (rZm j) (rThm j)) (Urev j ∩ psti j p ⁻¹' h3Tube (Vm j) (rZm j) (rThm j)) (sti j p) (psti j p) ∧
          (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vm j) (rZm j) (rThm j) →
            ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st j p (sti j p Q)) Q) ∧
          (∀ q ∈ Vm j, let σ := (O p.1 p.2).modPatch (rf j)
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (rf j) ∧
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (rf j) ∈ Metric.ball (yc j) (rt j)) ∧
          (∀ q ∈ Vsq j, let σ := (O p.1 p.2).modPatch (rf j)
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (rf j) ∈ Metric.ball (yc j) (rsq j)) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Vm j → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (is j p v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard (cst j) (p, (0 : MPt)) v) pt.1 pt.2) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Vm j → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard (cst j) (p, (0 : MPt)) (isi j p w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)) ∧
        IsOpen (Vt1 j) ∧ Vm j ⊆ Vt1 j ∧ IsOpen (Vs1 j) ∧ conjAng ⁻¹' Vmb i ⊆ Vs1 j ∧
        0 < rZt1 j ∧ 0 < rTht1 j ∧ 0 < rZs1 j ∧ 0 < rThs1 j ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φst j x.1 x.2) (Ω_s ×ˢ h3Tube (Vt1 j) (rZt1 j) (rTht1 j)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => ΦstI j x.1 x.2) (Ω_s ×ˢ h3Tube (Vs1 j) (rZs1 j) (rThs1 j)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => ch j x.1 x.2) (Ω_s ×ˢ Vt1 j) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => chi j x.1 x.2) (Ω_s ×ˢ Vs1 j) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => jj j x.1 x.2) (Ω_s ×ˢ Vt1 j) ∧
        h4JointModuleFamilyV1 Ω_s (Vt1 j) 0 (fun p => AA j p opModGen0) ∧
        (∃ ψstI : H1PassiveParameterV1 k → F1ZSym → F1ZSym,
          ∀ p ∈ Ω_s,
            Set.MapsTo (fun pt => Φs j p (pst j p pt)) (h3Tube (Vmi j) (rZmi j) (rThmi j)) (f1ConjPhaseSet (Urevb i)) ∧
            Set.MapsTo (ch j p) (Vmi j) (conjAng ⁻¹' Vmb i) ∧
            Set.MapsTo (Φst j p) (h3Tube (Vmi j) (rZmi j) (rThmi j)) (h3Tube (conjAng ⁻¹' Vmb i) (rZmb i) (rThmb i)) ∧
            Set.MapsTo (ch j p) (Vsq j) (conjAng ⁻¹' Vmib i) ∧
            Set.MapsTo (Φst j p) (h3Tube (Vsq j) (rZsq j) (rThsq j)) (h3Tube (conjAng ⁻¹' Vmib i) (rZmib i) (rThmib i)) ∧
            (∀ q ∈ Vt1 j, ch j p q ∈ Vs1 j ∧ chi j p (ch j p q) = q ∧ lm j p q ≠ 0 ∧ jj j p q ≠ 0 ∧
              (jj j p q) ^ 2 = (fderiv ℂ (fun w => ch j p w 0) q ![1, 0] * fderiv ℂ (fun w => ch j p w 1) q ![0, 1] -
                fderiv ℂ (fun w => ch j p w 0) q ![0, 1] * fderiv ℂ (fun w => ch j p w 1) q ![1, 0]) ∧
              ∀ t : ℂ, t ≠ 0 → Φst j p (![0, q 0, q 1], ![t, 0, 0]) = (![0, ch j p q 0, ch j p q 1], ![lm j p q * t, 0, 0])) ∧
            Set.MapsTo (Φst j p) (h3Tube (Vt1 j) (rZt1 j) (rTht1 j)) (h3Tube (Vs1 j) (rZs1 j) (rThs1 j)) ∧
            (∀ pt ∈ h3Tube (Vt1 j) (rZt1 j) (rTht1 j), ΦstI j p (Φst j p pt) = pt) ∧
            (∀ pt ∈ h3Tube (Vt1 j) (rZt1 j) (rTht1 j), ∀ c' : ℂ, c' ≠ 0 → Φst j p (pt.1, c' • pt.2) = ((Φst j p pt).1, c' • (Φst j p pt).2)) ∧
            (∀ z ∈ h3Tube (Vs1 j) (rZs1 j) (rThs1 j), Φst j p (ΦstI j p z) = z) ∧
            (∀ pt ∈ h1SymbolCone (Vt1 j), opModPrincipal 0 (AA j p opModGen0) pt.1 pt.2 = jj j p ![pt.1.1, pt.1.2]) ∧
            (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 j → IsOpen V2 → V2 ⊆ Vt1 j →
              0 < rZ1 → rZ1 ≤ rZs1 j → 0 < rTh1 → rTh1 ≤ rThs1 j → 0 < rZ2 → rZ2 ≤ rZt1 j → 0 < rTh2 → rTh2 ≤ rTht1 j →
              Set.MapsTo (ch j p) V2 V1 → Set.MapsTo (Φst j p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
              h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψst j p) (AA j p)) ∧
            (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 j → IsOpen V2 → V2 ⊆ Vt1 j →
              0 < rZ1 → rZ1 ≤ rZs1 j → 0 < rTh1 → rTh1 ≤ rThs1 j → 0 < rZ2 → rZ2 ≤ rZt1 j → 0 < rTh2 → rTh2 ≤ rTht1 j →
              Set.MapsTo (chi j p) V1 V2 → Set.MapsTo (ΦstI j p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
              h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψstI p) (AAI j p)) ∧
            (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Vs1 j → IsOpen V2 → V2 ⊆ Vt1 j →
              Set.MapsTo (ch j p) V2 V1 → Set.MapsTo (chi j p) V1 V2 →
              (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AAI j p (AA j p v)) v) ∧
              (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (AA j p (AAI j p w)) w))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs1 j) (rZs1 j) (rThs1 j) →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt1 j) (rZt1 j) (rTht1 j) →
          (∀ p ∈ Ω'', Set.MapsTo (Φst j p) V2 V1) → f4FamilyIsAnalytic m Ω'' V1 P →
          f4FamilyIsAnalytic m Ω'' V2 (fun p => ψst j p (P p)))) ∧
      (∀ p ∈ Ω_s,
        let pbar := h4ConjParamV1 p
        let Dsq : Fin n → Set F1PhasePt := fun j => opPairedRealDsqV1 (RR p) (RRb pbar) (Ja p) (Jab pbar) swb j
        let DmodSq : Fin n → Set ((ℂ × ℂ) × ℂ) := fun j => opPairedRealDmodSqV1 (RR p) (RRb pbar) (Ja p) (Jab pbar) swb j
        IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
        IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) (O pbar.1 pbar.2) ∧
        IsIndependentOperatorObjectV2 (L p.1 p.2) (RR p) ∧
        IsIndependentOperatorObjectV2 (L p.1 p.2) (RRbar p) ∧
        IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) (RRb pbar) ∧
        IsOpFiniteRefinementV2 (O p.1 p.2) (RR p) rf ∧
        IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (RRb pbar) rfb ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (RRbar p)) (opToCalibratedAffine (RR p)) (Jrev p) ∧
        (Jrev p).base 0 = 0 ∧
        (∀ a b : Fin n,
          (RR p).OY a b = {y ∈ (O p.1 p.2).OY (rf a) (rf b) | y ∈ (RR p).UY a ∧ (O p.1 p.2).phiY (rf a) (rf b) y ∈ (RR p).UY b} ∧
          (RR p).phiY a b = (O p.1 p.2).phiY (rf a) (rf b)) ∧
        (∀ j : Fin n,
          Metric.ball (yc j) (rt j) ⊆ (RR p).UY j ∧ (RR p).UY j ⊆ Metric.ball (yc j) (r0 j) ∧
          h2ConicTube (p9ToH2Pt (yc j)) (rt j) ⊆ (RR p).UOp j ∧ (RR p).UOp j ⊆ h2ConicTube (p9ToH2Pt (yc j)) (r0 j) ∧
          Usq j ⊆ Dsq j ∧ f1ZIsAnalytic 0 (Dsq j) (Zop p j)) ∧
        (∀ i : Fin n,
          (Jrev p).Vsrc i = (RRbar p).UY i ∧
          opCompDtgt (RRbar p) (RR p) (Jrev p) i (sw i) = (RR p).UOp (sw i) ∧
          (∀ q ∈ (RR p).UOp (sw i), opCompPhaseMap (RRbar p) (Jrev p) i (sw i) q = Φs (sw i) p q) ∧
          f1IsSheafLocalOpMap ((RRbar p).UOp i) (opCompDtgt (RRbar p) (RR p) (Jrev p) i (sw i)) (Jop p i) (opCompPhaseMap (RRbar p) (Jrev p) i (sw i)) ∧
          (∀ W_src W_tgt, OpCompModPair (RRbar p) (RR p) (Jrev p) i (sw i) W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (jm p i m1) (jm p i m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (jm p i (opModAdd m1 m2)) (opModAdd (jm p i m1) (jm p i m2))) ∧
            (∀ d (c' : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (jm p i (opModSmul c' v)) (opModSmul c' (jm p i v))) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jm p i v))) ∧
          (∀ U_src U_tgt W_src W_tgt, OpCompModPair (RRbar p) (RR p) (Jrev p) i (sw i) W_src W_tgt →
            OpModDomLiftsInto (RRbar p) 0 i U_src W_src → OpModDomLiftsInto (RR p) 0 (sw i) U_tgt W_tgt →
            U_tgt ⊆ opCompDtgt (RRbar p) (RR p) (Jrev p) i (sw i) →
            Set.MapsTo (opCompPhaseMap (RRbar p) (Jrev p) i (sw i)) U_tgt U_src →
            ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
              opModEqOn W_tgt (jm p i ((RRbar p).modAct 0 i P v)) ((RR p).modAct 0 (sw i) (Jop p i P) (jm p i v)))) ∧
        (∀ j : Fin n, (Jrev p).Vtgt j = (RR p).UY j ∧
          ∀ W_sq, IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_sq) →
            W_sq ⊆ DmodSq j → ∀ d v, opModIsAnalytic d W_sq v →
              opModEqOn W_sq (jm p (swb j) (opModSecConj (jmb pbar j (opModSecConj v)))) ((RR p).modAct 0 j (Zop p j) v)) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ),
          P1P1Same ab1 ab2 z ((RR p).modPatch j).1 ((RR p).modPatch j).2 (q 0, q 1) ∧ q ∈ Vsq j) ∧
        (let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (RR p).modDom 0 c
         let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (RRbar p).modDom 0 c
         ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
           (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
           (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
           letI := fγ; letI := fγBar
           ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => RR p) (fun _ : MPt => (Jrev p).base 0) keepP)
             (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => RRbar p) (fun _ : MPt => (0 : MPt)) keepPBar)
             (old_p : γ → α) (oldBar_p : γBar → α),
             (cmp p).affHom = Jrev p ∧ (∀ i : Fin n, (cmp p).FMod i (sw i) = jm p i) ∧
             h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
             h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
             (∀ c : γ, F.base.rootAtlas.index (old_p c) = rf (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
             h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
             (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = rfb (Cbar_p.index c) ∧ (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
               Cbar_p.V c ⊆ {q : H3ModQ | conjAng q ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
             (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ) (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
               (v : H1RootGermRepV1 (RRbar p) 0 (Cbar_p.index c) pt), v.W ⊆ h1SymbolCone (Cbar_p.V c) →
               h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
                 star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                   opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) ∧
             (∀ (i j : Fin n) (q : ℂ × ℂ), (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (RRbar p) (RR p) (Jrev p) 0 i j →
               ∃ Rw : H4RootedPhysicalSliceWindowV1 (h := Jrev p) (k := (cmp p).kOp) Cbar_p C_p,
                 Rw.P.i = i ∧ Rw.P.j = j ∧ Rw.center = ![q.1, q.2] ∧ h4GluedSliceWindowSlitMarkComparisonV1 Rw (cmp p).FMod)))
    let SideOut := fun (Ω_s : Set (H1PassiveParameterV1 k)) (rZ rTh : ℝ)
        (sw swb : Fin n → Fin n)
        (RR RRb : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
        (Ja Jab : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
        (Zop : H1PassiveParameterV1 k → Fin n → F1ZSym)
        (jm : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (qc qcb : Fin n → H3ModQ) (rmod rmid rsqa rmodb rmidb : Fin n → ℝ)
        (pst : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
        (st : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym)
        (is isi isib : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec)
        (τJ τJb : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec) =>
      let Vm : Fin n → Set H3ModQ := fun j => Metric.ball (qc j) (rmod j)
      let Vmi : Fin n → Set H3ModQ := fun j => Metric.ball (qc j) (rmid j)
      let Vsq : Fin n → Set H3ModQ := fun j => Metric.ball (qc j) (rsqa j)
      let Vmb : Fin n → Set H3ModQ := fun i => Metric.ball (qcb i) (rmodb i)
      let Vmib : Fin n → Set H3ModQ := fun i => Metric.ball (qcb i) (rmidb i)
      (∀ j : Fin n,
        IsOpen (Vm j) ∧ IsPreconnected (Vm j) ∧ IsOpen (Vmi j) ∧ Vmi j ⊆ Vm j ∧ IsOpen (Vsq j) ∧ Vsq j ⊆ Vmi j ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => pst j x.1 x.2) (Ω_s ×ˢ h3Tube (Vm j) rZ rTh) ∧
        (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_s, V_src ⊆ (RR p).UOp j) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Vm j) rZ rTh →
          (∀ p ∈ Ω_s, Set.MapsTo (pst j p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω_s V_src P → f4FamilyIsAnalytic m Ω_s V_tgt (fun p => st j p (P p))) ∧
        (∀ p ∈ Ω_s,
          H1ChosenStraighteningV1 (RR p) 0 j (qc j 0, qc j 1) (Vm j) rZ rTh (pst j p) (st j p) (is j p) (isi j p) ∧
          h1SymbolCone (Vsq j) ⊆ opPairedRealDmodSqV1 (RR p) (RRb (h4ConjParamV1 p)) (Ja p) (Jab (h4ConjParamV1 p)) swb j) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 Ω_s (Vm j) d w →
          h4JointModuleFamilyV1 Ω_s (Vsq j) d (fun p => τJ p (swb j) (opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
          h4JointModuleFamilyV1 Ω_s (Vsq j) d (fun p => opStdModAct 0 d (st j p (Zop p j)) (w p)) ∧
          ∀ p ∈ Ω_s, opModEqOn (h1SymbolCone (Vsq j))
            (τJ p (swb j) (opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p)))))
            (opStdModAct 0 d (st j p (Zop p j)) (w p)))) ∧
      (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ),
        P1P1Same ab1 ab2 z ((RR p).modPatch j).1 ((RR p).modPatch j).2 (q 0, q 1) ∧ q ∈ Vsq j) ∧
      (∀ i : Fin n,
        (∀ p ∈ Ω_s,
          (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone {q : H3ModQ | conjAng q ∈ Vmb i}) v →
            opModEqOn (h1SymbolCone (Vmi (sw i))) (is (sw i) p (jm p i (opModSecConj (isib i (h4ConjParamV1 p) (opModSecConj v))))) (τJ p i v)) ∧
          (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone {q : H3ModQ | conjAng q ∈ Vmib i}) v →
            opModEqOn (h1SymbolCone (Vsq (sw i))) (is (sw i) p (jm p i (opModSecConj (isib i (h4ConjParamV1 p) (opModSecConj v))))) (τJ p i v))) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 Ω_s {q : H3ModQ | conjAng q ∈ Vmb i} d w →
          h4JointModuleFamilyV1 Ω_s (Vmi (sw i)) d (fun p => τJ p i (w p))) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 Ω_s {q : H3ModQ | conjAng q ∈ Vmib i} d w →
          h4JointModuleFamilyV1 Ω_s (Vsq (sw i)) d (fun p => τJ p i (w p))))
    IsOpen Ω_ep → p₀ ∈ Ω_ep → 0 < n →
    (∀ p ∈ Ω_ep, p ∈ F.param ∧ h4ConjParamV1 p ∈ F.param ∧
      (p, (0 : MPt)) ∈ F.base.pointParent ∧ (h4ConjParamV1 p, (0 : MPt)) ∈ F.base.pointParent) →
    (p₀bar = p₀ → Ω_ep_bar = Ω_ep) →
    (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
    SideHyp Ω_ep ref refBar chartSwap chartSwapBar y_c u_c r_0 r_tgt r_sq Φ Φ_bar c R R_bar J_aff J_aff_bar U_sq JOp ZOp jMod jMod_bar comp
      c_st q_c q_c_bar r_mod r_mid r_sq_ang r_mod_bar r_mid_bar rZ_mod rTh_mod rZ_mid rTh_mid rZ_sq rTh_sq rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar
      U_st_rev U_st_rev_bar phi_st phiInv_st phi_st_bar phiInv_st_bar straight straightInv straight_bar straightInv_bar iso isoInv
      V_t1 V_s1 rZ_t1 rTh_t1 rZ_s1 rTh_s1 χ χInv lam J A AInv →
    SideHyp Ω_ep_bar refBar ref chartSwapBar chartSwap u_c y_c r_0_bar r_tgt_bar r_sq_bar Φ_bar Φ c_bar R_bar R J_aff_bar J_aff U_sq_bar JOp_bar ZOp_bar jMod_bar jMod comp_bar
      c_st_bar q_c_bar q_c r_mod_bar r_mid_bar r_sq_ang_bar r_mod r_mid rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar rZ_sq_bar rTh_sq_bar rZ_mod rTh_mod rZ_mid rTh_mid
      U_st_rev_bar U_st_rev phi_st_bar phiInv_st_bar phi_st phiInv_st straight_bar straightInv_bar straight straightInv iso_bar isoInv_bar
      V_t1_bar V_s1_bar rZ_t1_bar rTh_t1_bar rZ_s1_bar rTh_s1_bar χ_bar χInv_bar lam_bar J_bar A_bar AInv_bar →
    ∃ (Ω_fin : Set (H1PassiveParameterV1 k)) (rZ rTh : ℝ)
      (τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec),
      let Ω_fin_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_fin
      IsOpen Ω_fin ∧ p₀ ∈ Ω_fin ∧ Ω_fin ⊆ Ω_ep ∧ 0 < rZ ∧ 0 < rTh ∧
      (p₀bar = p₀ → Ω_fin_bar = Ω_fin) ∧
      (p₀bar = p₀ → chartSwapBar = chartSwap → q_c_bar = q_c → iso_bar = iso → isoInv_bar = isoInv →
        jMod_bar = jMod → J_bar = J → A_bar = A → τ_J_bar = τ_J) ∧
      (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_fin →
        SideOut Ω'' rZ rTh chartSwap chartSwapBar R R_bar J_aff J_aff_bar ZOp jMod q_c q_c_bar r_mod r_mid r_sq_ang r_mod_bar r_mid_bar
          phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar) ∧
      (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_fin_bar →
        SideOut Ω'' rZ rTh chartSwapBar chartSwap R_bar R J_aff_bar J_aff ZOp_bar jMod_bar q_c_bar q_c r_mod_bar r_mid_bar r_sq_ang_bar r_mod r_mid
          phi_st_bar straight_bar iso_bar isoInv_bar isoInv τ_J_bar τ_J)

end ProjectiveTwistorEinsteinGerms.Cards

end
