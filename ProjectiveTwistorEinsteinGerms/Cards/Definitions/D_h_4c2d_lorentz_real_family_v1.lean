module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_analytic_cone_flat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Appendix H.4 Block C2d Family Definitions: Paired Complex & Real-Slice Coupled Lorentz Real-Structure Families, Gluing, J.7 Curved Duality, Finite Jets, and Conditioned Diagrams
(`D_h_4c2d_lorentz_real_family_v1`, `stmt-v002`)

Pure definition card (imports ONLY 8 registered `D_*` cards inside `T_9_12` verify-core; zero
`T_*`, `C_*`, or `S_*` imports; zero proof terms; zero legacy V2/order-0 predicates; zero division
by `Λ`) formalizing the shared interfaces for Audit Item S3 (manuscript Def. 2.1 L168–170,
Prop. 8.4 L1681–1697, Thm. 9.12 L2021, Thm. G.5 L4508–4535, Def. H.1 L4557–4567, Thm. H.4 L4760,
Prop. J.7 L5326–5367):

1. **Parameter conjugation & paired domains**: `h4ConjParamV1`, `h4OfRealParamV1`,
   `h4ConjParamOpV1`, `h4LorentzRayInvV1`, `opPairedRealDsqV1`, and `opPairedRealDmodSqV1`
   (specializing definitionally to `conjOpTuple`, `opRealDsqV2`, and `opRealDmodSqV2` on the
   real slice `h4ConjParamV1 p = p`).
2. **Manuscript Lorentz compatibility predicates on bounded operator families** (NOT merely real
   `Λ` and NOT assuming `J_aff`):
   - `IsPairedLorentzCompatibleOpFamilyV1` (paired complex parameters `p ↦ h4ConjParamV1 p`:
     `L p̄ = star (L p)` and `Up p̄ = 𝔠(Um p)`, `Um p̄ = 𝔠(Up p)` on recovered Einstein germs);
   - `IsRealSliceLorentzCompatibleOpFamilyV1` (real slice `(realBase, realRetained)`:
     `IsLorentzRealRecordPair` on `realBase × (-Tin, Tin)` plus `IsRealCompatibleDiagram`).
3. **Derived holomorphic calibrated-affine real comparison family**:
   `IsPairedCalibratedAffineRealFamilyV1` over paired open parameter charts `(Ω_m, h4ConjParamV1 ⁻¹' Ω_m)`
   (self-conjugate on real-slice charts, disjoint conjugate balls off the real slice so fixed
   coordinate cells never intersect disjoint distant charts `(O p₀).UY` and `(O p₀bar).UY`).
4. **Rooted operator/module real-structure chart family & overlap gluing**:
   - `IsRootedOpRealFamilyChartV1`: over paired open charts `(Ω_m, h4ConjParamV1 ⁻¹' Ω_m)` and
     common finite symmetric refinements `(n, ref, refBar, chartSwap, chartSwapBar, R, R_bar)`,
     with buffered symmetric `∃ j` sky coverage on `(U_tgt, U_sq, U_ov)` (**B1**), acyclic 3-level
     sky-covering angular windows `V_sq ⊆ V_mid ⊆ V_mod` (**B2**), full original root-atlas
     anchoring of BOTH `C_p` (to `K_ep.atlas`) and `Cbar_p` (to `K_epBar.atlas`, **B3**),
     jointly holomorphic `(JOp, TOp, ZOp, jMod, τ_J)` with `f4FamilyIsAnalytic` on `f4CoordDiff ψ_sq`,
     and verbatim real-slice `IsRootedOpRealStructureV1` + `s ≠ 1` framing rigidity.
   - `IsRootedOpRealFamilyOverlapGluingV1`: unique jointly holomorphic normalized unitary
     comparison units `P` gluing two chart families across `Ω₁ ∩ Ω₂`, with full `Set.MapsTo` /
     `opCompModDtgtV2` guards and a `p`-independent paired complex real-square gluing cocycle
     directly on `(ZOp₁, ZOp₂, JOp₁, P, P_bar, O.phiOp)` (**B4**, Design A).
5. **Direct J.7 curved rank-4 antilinear duality family (`IsCurvedLorentzDualityFamilyV1`)**
   including infinity-form, curved raywise flag exchange, and curved transported point-plane
   duality (**M2**), **finite-jet / conditioned-diagram restriction
   (`IsLorentzRealFamilyJetsAndDiagramCompatV1`, `IsRealSliceDiagramAndRealAnalyticCompatV1`)**,
   and the shared lift package **`IsPairedLorentzRealFamilyLiftV1`** (**B5**, **M1**, **M3**).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Parameter Conjugation, Real Slice Inclusion, and Paired Complex Real-Square Loci -/

/-- Canonical antilinear complex conjugation involution on the passive parameter-amplitude space
`H1PassiveParameterV1 k = GenerationParam k × ℂ`. Strictly involutive. -/
def h4ConjParamV1 {k : ℕ} (p : H1PassiveParameterV1 k) : H1PassiveParameterV1 k :=
  (conjVec p.1, star p.2)

/-- Real-to-complex parameter-amplitude inclusion `ℝ^k × ℝ ↪ ℂ^k × ℂ`. Fixed pointwise by
`h4ConjParamV1`. -/
def h4OfRealParamV1 {k : ℕ} (s : (Fin k → ℝ) × ℝ) : H1PassiveParameterV1 k :=
  (ofRealVec s.1, (s.2 : ℂ))

/-- Schwarz-reflected conjugate operator object `Ō(p) := conjOpTuple (O p̄)` at parameter `p`.
Depends holomorphically on `p` whenever `O` does, and equals `conjOpTuple (O p.1 p.2)` on the
real slice `h4ConjParamV1 p = p`. -/
def h4ConjParamOpV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (p : H1PassiveParameterV1 k) : IndependentOperatorTuple ι :=
  let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
  conjOpTuple (O pbar.1 pbar.2)

/-- Canonical antiholomorphic ray-space involution `ι_ray` on hit-atlas coordinates `ℂ⁵`,
exchanging the two `ℙ¹` rulings and conjugating base coordinates via `LorentzWavePair.sigma`. -/
def h4LorentzRayInvV1 (w : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]

/-- Open conic paired complex real-square phase locus for `(O_p, O_pbar)` and paired comparisons
`(J_aff_p, J_aff_pbar)` along `chartSwapBar : ι → ι` (mapping each chart `j` of `O_p` to the
paired chart `chartSwapBar j` of `O_pbar`). Definitionally identical to
`opRealDsqV2 O_p J_aff_p chartSwap i` on the real slice `O_pbar = O_p`, `J_aff_pbar = J_aff_p`,
`chartSwapBar = chartSwap`. -/
def opPairedRealDsqV1 {ι : Type}
    (O_p O_pbar : IndependentOperatorTuple ι)
    (J_aff_p J_aff_pbar : CalibratedAffineHom ι ι)
    (chartSwapBar : ι → ι) (j : ι) : Set F1PhasePt :=
  let Obar_p : IndependentOperatorTuple ι := conjOpTuple O_pbar
  let Obar_pbar : IndependentOperatorTuple ι := conjOpTuple O_p
  let J_rev_p : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_pbar
  let J_rev_pbar : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_p
  let Dtgt_pbar : ι → Set F1PhasePt :=
    fun r => opCompDtgt Obar_pbar O_pbar J_rev_pbar r (chartSwapBar r)
  interior
    {q : F1PhasePt |
      q ∈ opCompDtgt Obar_p O_p J_rev_p (chartSwapBar j) j ∧
      let q1 : F1PhasePt := opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j q
      q1 ∈ f1ConjPhaseSet (Dtgt_pbar j) ∧
      opCompPhaseMap Obar_pbar J_rev_pbar j (chartSwapBar j) (conjVec q1.1, conjVec q1.2) =
        (conjVec q.1, conjVec q.2)}

/-- Open conic paired complex real-square module locus over `opPairedRealDsqV1`. Definitionally
identical to `opRealDmodSqV2 O_p J_aff_p chartSwap j` on the real slice. -/
def opPairedRealDmodSqV1 {ι : Type}
    (O_p O_pbar : IndependentOperatorTuple ι)
    (J_aff_p J_aff_pbar : CalibratedAffineHom ι ι)
    (chartSwapBar : ι → ι) (j : ι) : Set ((ℂ × ℂ) × ℂ) :=
  let Obar_p : IndependentOperatorTuple ι := conjOpTuple O_pbar
  let Obar_pbar : IndependentOperatorTuple ι := conjOpTuple O_p
  let J_rev_p : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_pbar
  let J_rev_pbar : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_p
  let σ : Bool × Bool := O_p.modPatch j
  {pt : (ℂ × ℂ) × ℂ |
    pt ∈ opCompModDtgtV2 Obar_p O_p J_rev_p (chartSwapBar j) j ∧
    let p : ι × P9Pt := O_p.Q 0 σ.1 σ.2 pt.1
    AtlasInChart O_p.OY p j ∧
    (conjAngular pt.1, star pt.2) ∈ opCompModDsrcV2 Obar_pbar O_pbar J_rev_pbar j (chartSwapBar j) ∧
    f1ContactToPhase (atlasCoord O_p.phiY p j) pt.2 ∈
      opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j}

/-! ### 2. Manuscript Lorentz Compatibility Conditions on Bounded Independent Operator Families -/

/-- Paired complex Lorentz compatibility for a relative bounded independent operator family `F`
over a `h4ConjParamV1`-symmetric compact retained subset `K_sym` and open neighborhood
`Ω₀ ⊆ F.param`: conjugates `Λ(p̄) = star (Λ p)` AND exchanges the recovered complete curvature
records `(U⁺, U⁻)` at `p` and `p̄` via the antilinear involution `𝔠` (`recordConjPlus` /
`recordConjMinus`). No calibrated-affine comparison `J_aff` or metric family is assumed. -/
def IsPairedLorentzCompatibleOpFamilyV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k)) : Prop :=
  IsCompact K_sym ∧ K_sym.Nonempty ∧
  K_sym ⊆ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ∧
  (∀ p ∈ K_sym, h4ConjParamV1 p ∈ K_sym) ∧
  IsOpen Ω₀ ∧ K_sym ⊆ Ω₀ ∧ Ω₀ ⊆ F.param ∧
  (∀ p ∈ Ω₀, h4ConjParamV1 p ∈ Ω₀) ∧
  (∀ p ∈ Ω₀,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    L pbar.1 pbar.2 = star (L p.1 p.2) ∧
    ∀ g gbar : MetricField,
      CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
      CalibratedAffineRecovers (opToCalibratedAffine (O pbar.1 pbar.2)) gbar →
      ∀ r : ℕ,
        germPlusRecord (L pbar.1 pbar.2) gbar r =
          recordConjPlus r (germMinusRecord (L p.1 p.2) g r) ∧
        germMinusRecord (L pbar.1 pbar.2) gbar r =
          recordConjMinus r (germPlusRecord (L p.1 p.2) g r))

/-- Real-slice Lorentz compatibility for a relative bounded independent operator family `F` over
`(realBase, realRetained)` (manuscript Def. 2.1 L168–170 & Prop. 8.4): requires real-slice
`IsLorentzRealRecordPair` on recovered Einstein metrics over `realBase × (-Tin, Tin)` (NOT merely
real `Λ`) together with `IsRealCompatibleDiagram a Tin realBase D`. No complex paired condition or
`J_aff` is assumed; both are derived via the Identity Theorem and normal geodesic coordinates. -/
def IsRealSliceLorentzCompatibleOpFamilyV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (realBase realRetained : Set (Fin k → ℝ)) : Prop :=
  IsOpen realBase ∧ IsCompact realRetained ∧ realRetained.Nonempty ∧
  realRetained ⊆ realBase ∧
  ofRealVec '' realBase ⊆ a.base ∧
  ofRealVec '' realRetained ⊆ a.retained ∧
  IsRealCompatibleDiagram a Tin realBase D ∧
  ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
    let p : H1PassiveParameterV1 k := h4OfRealParamV1 (s, t)
    p ∈ F.param →
    ∀ g : MetricField,
      CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
      IsLorentzRealRecordPair (L p.1 p.2)
        (germPlusRecord (L p.1 p.2) g) (germMinusRecord (L p.1 p.2) g)

/-! ### 3. Holomorphic Paired Calibrated-Affine Real Comparison Family -/

/-- Jointly holomorphic paired calibrated-affine comparison family
`J_aff(p) : Cf(p) → conjCalibratedAffineTuple (Cf p̄)` on an open parameter chart `Ω_m` paired with
its conjugate partner `J_aff_bar(p̄)` on `h4ConjParamV1 ⁻¹' Ω_m`, with fixed sky-covering open
coordinate cells on `Ω_m` on which `f`, `unit`, and `shift` are jointly holomorphic in `(p, y)`.
When `Ω_m` is a self-conjugate real-slice chart (`J_aff_bar = J_aff`), specializes to
`IsCalibratedAffineRealityInvolution` at every real parameter `h4ConjParamV1 p = p`. -/
def IsPairedCalibratedAffineRealFamilyV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι) : Prop :=
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
    fun p => opToCalibratedAffine (O p.1 p.2)
  let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
    fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
  IsOpen Ω_m ∧ 0 < ρ_base ∧
  AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × MPt => (J_aff z.1).base z.2)
    (Ω_m ×ˢ Metric.ball (0 : MPt) ρ_base) ∧
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let J_rev : CalibratedAffineHom ι ι := conjCalibratedAffineHom (J_aff_bar pbar)
    IsCalibratedAffineComparison (Cf p) (CfBar p) (J_aff p) ∧
    IsCalibratedAffineComparison (CfBar p) (Cf p) J_rev ∧
    (fun x : MPt => J_rev.base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
    (fun x : MPt => (J_aff p).base (J_rev.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
    CalibratedAffineComparisonGermEq (Cf p) (Cf p)
      (h4CompAffHom (CfBar p) (J_aff p) J_rev) (idCalibratedAffineHom (Cf p)) ∧
    (pbar = p → J_aff_bar p = J_aff p → IsCalibratedAffineRealityInvolution (Cf p) (J_aff p))) ∧
  ∃ (n_c : ℕ) (srcIdx tgtIdx : Fin n_c → ι) (cell : Fin n_c → Set P9Pt),
    (∀ a, IsOpen (cell a)) ∧
    (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : Fin n_c,
      AtlasInChart (Cf p).O ((Cf p).Q 0 ab1 ab2 z) (srcIdx a) ∧
      atlasCoord (Cf p).phi ((Cf p).Q 0 ab1 ab2 z) (srcIdx a) ∈ cell a) ∧
    (∀ a,
      (∀ p ∈ Ω_m, ∀ y ∈ cell a,
        y ∈ (J_aff p).Vsrc (srcIdx a) ∧
        AtlasInChart (CfBar p).O ((J_aff p).f (srcIdx a, y)) (tgtIdx a)) ∧
      AnalyticOnNhd ℂ
        (fun z : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (CfBar z.1).phi ((J_aff z.1).f (srcIdx a, z.2)) (tgtIdx a))
        (Ω_m ×ˢ cell a) ∧
      AnalyticOnNhd ℂ
        (fun z : H1PassiveParameterV1 k × P9Pt => (J_aff z.1).unit (srcIdx a) (tgtIdx a) z.2)
        (Ω_m ×ˢ cell a) ∧
      AnalyticOnNhd ℂ
        (fun z : H1PassiveParameterV1 k × P9Pt => (J_aff z.1).shift (srcIdx a) (tgtIdx a) z.2)
        (Ω_m ×ˢ cell a))

/-! ### 4. Rooted Operator & Framed Module Real-Structure Family on One Paired Parameter Chart -/

/-- Complete rooted operator and framed module real-structure family on ONE open parameter chart
`Ω_m` paired with its conjugate partner chart `h4ConjParamV1 ⁻¹' Ω_m`, with common finite
refinements `(n, ref, refBar, chartSwap, chartSwapBar, R, R_bar)` and fixed sky-covering conic
phase tubes / acyclic 3-level angular module windows (all chosen BEFORE `p ∈ Ω_m`):
- **B1**: Buffered symmetric `∃ j` sky-tube coverage (`U_sq j ⊆ U_tgt (chartSwapBar j)` and
  `opCompPhaseMap ... q ∈ f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j)`) plus
  `U_ov` coverage buffered on `U_sq (chartSwap i₁)` / `U_sq (chartSwap i₂)`;
- **B2**: Acyclic 3-level angular windows `V_sq j ⊆ V_mid j ⊆ V_mod j` with non-vacuous compact
  sky coverage of `{V_sq j}` and acyclic `τ_J` typing `conj(V_mod_bar i) → V_mid (chartSwap i)`
  and `conj(V_mid_bar i) → V_sq (chartSwap i)` (standardized real-square evaluated on `V_sq j`
  for inputs `w` on `V_mod j`);
- **B3**: Full anchoring of BOTH `C_p` to `K_ep.atlas` (via `old_p : γ → α`) AND `Cbar_p` to
  `K_epBar.atlas` (via `oldBar_p : γBar → α`: `index`, `X`, `V`, `flat`, `line`, `standard`, and
  `h1GermAngularReadV1`), eliminating any unpinned phase/sign freedom in `jMod`;
- Jointly holomorphic `(JOp, TOp, ZOp)` with `f4FamilyIsAnalytic` on `f4CoordDiff ψ_sq` via
  Schwarz reflection `p ↦ h4ConjParamV1 p`, exact paired complex square/coherence/overlap/
  module-square equations, and verbatim real-slice `IsRootedOpRealStructureV1` + `s ≠ 1`
  framing rigidity whenever `Ω_m` is self-conjugate at `h4ConjParamV1 p = p`. -/
def IsRootedOpRealFamilyChartV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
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
    (iso isoInv isoInv_bar τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec) :
    Prop :=
  let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
    fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
  let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
    fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
  let ψ_sq : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
    fun j p P => JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))
  -- (0) Open paired chart, mutual-inverse chartSwap/chartSwapBar, paired J_aff, & common refinement
  IsOpen Ω_m ∧ Ω_m ⊆ F.param ∧ (∀ p ∈ Ω_m, h4ConjParamV1 p ∈ F.param) ∧
  (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) ∧
  IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar ∧
  0 < rZ ∧ 0 < rTh ∧
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let O_p : IndependentOperatorTuple ι := O p.1 p.2
    let Λ_p : ℂ := L p.1 p.2
    IsIndependentOperatorObjectV2 Λ_p (R p) ∧
    IsIndependentOperatorObjectV2 Λ_p (Rbar p) ∧
    IsOpFiniteRefinementV2 O_p (R p) ref ∧
    IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
    (h_to p).base = id ∧ (h_from p).base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O_p) (opToCalibratedAffine (R p)) (h_to p) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine O_p) (h_from p) ∧
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p)
      (h4CompAffHom (opToCalibratedAffine (R p)) (h_to p) (h_from p))
      (idCalibratedAffineHom (opToCalibratedAffine O_p)) ∧
    CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (R p))
      (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (h_to p))
      (idCalibratedAffineHom (opToCalibratedAffine (R p))) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
    (J_rev p).base 0 = 0 ∧
    (fun x : MPt => (J_rev p).base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
    (fun x : MPt => (J_aff p).base ((J_rev p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
    CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p))
      (J_aff p)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2)))
        (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (J_aff_orig p))
        (conjCalibratedAffineHom (h_to_bar pbar)))) ∧
  -- (1) Fixed sky-covering open conic phase tubes U_tgt, U_sq, U_ov (B1: buffered symmetric ∃ j)
  (∀ i : Fin n, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
    ∀ p ∈ Ω_m, U_tgt i ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
  (∀ j : Fin n, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧
    U_sq j ⊆ U_tgt (chartSwapBar j) ∧
    ∀ p ∈ Ω_m,
      U_sq j ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p))
        (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j) ∧
  (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∃ j : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      let q : F1PhasePt := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t
      q ∈ U_sq j ∧ q ∈ U_tgt (chartSwapBar j) ∧
      opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j q ∈
        f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j)) ∧
  (∀ i₁ i₂ : Fin n, IsOpen (U_ov i₁ i₂) ∧ f1IsConic (U_ov i₁ i₂) ∧ U_ov i₁ i₂ ⊆ f1ConicSector ∧
    ∀ p ∈ Ω_m, U_ov i₁ i₂ ⊆ opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂)) ∧
  (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∀ i₁ i₂ : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁) →
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₂) →
      let q : F1PhasePt :=
        f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁)) t
      q ∈ U_sq (chartSwap i₁) →
      f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
        ((R p).cY (chartSwap i₁) (chartSwap i₂)) q ∈ U_sq (chartSwap i₂) →
      q ∈ U_ov i₁ i₂) ∧
  -- (2) Joint holomorphy & uniform Gevrey-1 bounds of JOp, f4CoordDiff ψ_sq, ZOp, and TOp
  (∀ i : Fin n,
    (∀ c : Fin 3,
      f4FamilyIsAnalytic 0 Ω_m (U_tgt i) (fun p : H1PassiveParameterV1 k => JOp p i (f1ZCoordY c)) ∧
      f4FamilyIsAnalytic 1 Ω_m (U_tgt i) (fun p : H1PassiveParameterV1 k => JOp p i (f1ZCoordP c))) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_m, V_src ⊆ (Rbar p).UOp i) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
      (∀ p ∈ Ω_m, Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω_m V_src P →
      f4FamilyIsAnalytic m Ω_m V_tgt (fun p : H1PassiveParameterV1 k => JOp p i (P p)))) ∧
  (∀ j : Fin n,
    (∀ c : Fin 3,
      f4FamilyIsAnalytic 0 Ω_m (U_sq j) (fun p : H1PassiveParameterV1 k => f4CoordDiff (ψ_sq j) p c)) ∧
    f4FamilyIsAnalytic 0 Ω_m (U_sq j) (fun p : H1PassiveParameterV1 k => ZOp p j) ∧
    f4FamilyIsAnalytic 0 Ω_m (U_sq j) (fun p : H1PassiveParameterV1 k => f1ZAdjoint 0 (ZOp p j)) ∧
    (∀ p ∈ Ω_m, f1ZEqOn (U_sq j) (ZOp p j) (f1EulerInnerUnit (f4CoordDiff (ψ_sq j) p)))) ∧
  (∀ i₁ i₂ : Fin n,
    f4FamilyIsAnalytic 0 Ω_m (U_ov i₁ i₂) (fun p : H1PassiveParameterV1 k => TOp p i₁ i₂) ∧
    f4FamilyIsAnalytic 0 Ω_m (U_ov i₁ i₂)
      (fun p : H1PassiveParameterV1 k => f1ZAdjoint 0 (TOp p i₁ i₂))) ∧
  -- (3) Exact paired complex operator equations on THAT SAME family (for ALL complex p ∈ Ω_m)
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let Dsq : Fin n → Set F1PhasePt :=
      fun j => opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
    (∀ i : Fin n,
      f1IsSheafLocalOpMap ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i))
        (JOp p i) (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) ∧
      f1ZEqOn (Dsq (chartSwap i)) (JOp p i (f1ZConj (ZOp_bar pbar i))) (ZOp p (chartSwap i))) ∧
    (∀ j : Fin n,
      g5IsNormalizedUnitary (Dsq j) (ZOp p j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ (R p).UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq j → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (ψ_sq j p P) (g5Ad (ZOp p j) m P)) ∧
    (∀ i₁ i₂ : Fin n,
      let Dov : Set F1PhasePt :=
        opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂)
      g5IsNormalizedUnitary Dov (TOp p i₁ i₂) ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar p).UOp i₂ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q : F1PhasePt =>
          opCompPhaseMap (Rbar p) (J_rev p) i₂ (chartSwap i₂)
            (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
              ((R p).cY (chartSwap i₁) (chartSwap i₂)) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (JOp p i₁ ((Rbar p).phiOp i₁ i₂ P))
            (g5Ad (TOp p i₁ i₂) m ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (JOp p i₂ P)))) ∧
    (∀ i₁ i₂ i₃ : Fin n,
      let D3 : Set F1PhasePt :=
        opCompD3 (Rbar p) (R p) (J_rev p) i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)
      f1ZEqOn D3
        (f1ZProd 0 0
          (f1ZProd 0 0 (TOp p i₁ i₂) ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (TOp p i₂ i₃)))
          ((R p).COp (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)))
        (f1ZProd 0 0 (JOp p i₁ ((Rbar p).COp i₁ i₂ i₃)) (TOp p i₁ i₃)))) ∧
  -- (4) Jointly holomorphic sky-graph straightening & acyclic framed module real structure (B2)
  (∀ j : Fin n,
    IsOpen (V_mod j) ∧ IsPreconnected (V_mod j) ∧
    IsOpen (V_mid j) ∧ V_mid j ⊆ V_mod j ∧
    IsOpen (V_sq j) ∧ V_sq j ⊆ V_mid j ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 j x.2)
      (Ω_m ×ˢ h3Tube (V_mod j) rZ rTh) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_m, V_src ⊆ (R p).UOp j) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (V_mod j) rZ rTh →
      (∀ p ∈ Ω_m, Set.MapsTo (phi_st p j) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω_m V_src P →
      f4FamilyIsAnalytic m Ω_m V_tgt (fun p : H1PassiveParameterV1 k => straight p j (P p))) ∧
    (∀ p ∈ Ω_m,
      H1ChosenStraighteningV1 (R p) 0 j (q0 j) (V_mod j) rZ rTh
        (phi_st p j) (straight p j) (iso p j) (isoInv p j) ∧
      h1SymbolCone (V_sq j) ⊆
        opPairedRealDmodSqV1 (R p) (R_bar (h4ConjParamV1 p))
          (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j) ∧
    (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
      h4JointModuleFamilyV1 Ω_m (V_mod j) d w →
      h4JointModuleFamilyV1 Ω_m (V_sq j) d
        (fun p : H1PassiveParameterV1 k =>
          τ_J p (chartSwapBar j) (opModSecConj (τ_J_bar (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
      h4JointModuleFamilyV1 Ω_m (V_sq j) d
        (fun p : H1PassiveParameterV1 k => opStdModAct 0 d (straight p j (ZOp p j)) (w p)) ∧
      ∀ p ∈ Ω_m,
        opModEqOn (h1SymbolCone (V_sq j))
          (τ_J p (chartSwapBar j) (opModSecConj (τ_J_bar (h4ConjParamV1 p) j (opModSecConj (w p)))))
          (opStdModAct 0 d (straight p j (ZOp p j)) (w p)))) ∧
  -- Non-vacuous compact sky coverage of `{V_sq j}` across every `p ∈ Ω_m` (B2)
  (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ),
    P1P1Same ab1 ab2 z ((R p).modPatch j).1 ((R p).modPatch j).2 (q 0, q 1) ∧ q ∈ V_sq j) ∧
  -- Acyclic `τ_J` action `conj(V_mod_bar i) → V_mid (chartSwap i)` and `conj(V_mid_bar i) → V_sq (chartSwap i)` (B2)
  (∀ i : Fin n,
    (∀ p ∈ Ω_m,
      (∀ (d : ℤ) (v : OpModSec),
        opModIsAnalytic d
          (h1SymbolCone {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mod_bar i}) v →
        opModEqOn (h1SymbolCone (V_mid (chartSwap i)))
          (iso p (chartSwap i)
            (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) i (opModSecConj v)))))
          (τ_J p i v)) ∧
      (∀ (d : ℤ) (v : OpModSec),
        opModIsAnalytic d
          (h1SymbolCone {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mid_bar i}) v →
        opModEqOn (h1SymbolCone (V_sq (chartSwap i)))
          (iso p (chartSwap i)
            (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) i (opModSecConj v)))))
          (τ_J p i v))) ∧
    (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
      h4JointModuleFamilyV1 Ω_m
        {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mod_bar i} d w →
      h4JointModuleFamilyV1 Ω_m (V_mid (chartSwap i)) d
        (fun p : H1PassiveParameterV1 k => τ_J p i (w p))) ∧
    (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
      h4JointModuleFamilyV1 Ω_m
        {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V_mid_bar i} d w →
      h4JointModuleFamilyV1 Ω_m (V_sq (chartSwap i)) d
        (fun p : H1PassiveParameterV1 k => τ_J p i (w p)))) ∧
  -- Intrinsic framed module linearity, semilinearity, paired square, and overlap descent
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let DmodSq : Fin n → Set ((ℂ × ℂ) × ℂ) :=
      fun j => opPairedRealDmodSqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
    (∀ i : Fin n,
      (∀ W_src W_tgt, OpCompModPair (Rbar p) (R p) (J_rev p) i (chartSwap i) W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod p i m1) (jMod p i m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (jMod p i (opModAdd m1 m2)) (opModAdd (jMod p i m1) (jMod p i m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod p i (opModSmul c v)) (opModSmul c (jMod p i v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod p i v))) ∧
      (∀ U_src U_tgt W_src W_tgt,
        OpCompModPair (Rbar p) (R p) (J_rev p) i (chartSwap i) W_src W_tgt →
        OpModDomLiftsInto (Rbar p) 0 i U_src W_src →
        OpModDomLiftsInto (R p) 0 (chartSwap i) U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
        Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod p i ((Rbar p).modAct 0 i P v))
            ((R p).modAct 0 (chartSwap i) (JOp p i P) (jMod p i v)))) ∧
    (∀ j : Fin n,
      ∀ W_sq,
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ DmodSq j →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod p (chartSwapBar j) (opModSecConj (jMod_bar pbar j (opModSecConj v))))
            ((R p).modAct 0 j (ZOp p j) v)) ∧
    (∀ i₁ i₂ W_src W_ov,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 (Rbar p) (R p) (J_rev p) i₂ (chartSwap i₂) ∩
        opModDomOv (Rbar p) 0 i₂ i₁ →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
      (∀ pt' ∈ W_ov,
        ∀ q1 : ℂ × ℂ,
          AtlasMapsTo (Rbar p).OY (Rbar p).phiY (R p).OY (R p).phiY (J_rev p).Vsrc (J_rev p).f
            ((Rbar p).Q 0 ((Rbar p).modPatch i₁).1 ((Rbar p).modPatch i₁).2 q1)
            ((R p).Q 0 ((R p).modPatch (chartSwap i₁)).1 ((R p).modPatch (chartSwap i₁)).2 pt'.1) →
          (p1p1Coord ((Rbar p).modPatch i₁) ((Rbar p).modPatch i₂) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (jMod p i₁ ((Rbar p).tauMod 0 i₁ i₂ v))
          ((R p).modAct 0 (chartSwap i₁) (TOp p i₁ i₂)
            ((R p).tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod p i₂ v))))) ∧
  -- (5) Full original root-atlas anchoring of BOTH C_p (to K_ep) & Cbar_p (to K_epBar) (B3),
  --     whole-parameter cone frame f₁, paired comp, & real-slice IsRootedOpRealStructureV1 + s ≠ 1 rigidity
  (∀ p ∈ Ω_m,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let keepP : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
    let keepPBar : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple (R_bar pbar)).modDom 0 c
    ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
      (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
      (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
      letI := fγ
      letI := fγBar
      ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
          (fun _ : MPt => (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))).base 0) keepP)
        (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
          (fun _ : MPt => conjOpTuple (R_bar (h4ConjParamV1 p)))
          (fun _ : MPt => (0 : MPt)) keepPBar)
        (old_p : γ → α) (oldBar_p : γBar → α),
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
        h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
        (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧
          (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
        (∀ (c : γ) (s : MPt) (q : H3ModQ),
          (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
        (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
          (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
          (0 : MPt) ∈ Cbar_p.X c ∧
          Cbar_p.V c ⊆
            {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
        (∀ (c : γBar) (q : H3ModQ),
          (Cbar_p.line c).frame.line (0, q) 1 =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line
              (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (c : γBar) (s : MPt) (v : OpModSec),
          Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
        (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
          (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
          (v : H1RootGermRepV1 (conjOpTuple (R_bar pbar)) 0 (Cbar_p.index c) pt),
          v.W ⊆ h1SymbolCone (Cbar_p.V c) →
          h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line
              (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
              opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
                (conjAngular pt.1) (star pt.2))) ∧
        (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          C_p.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (comp p).affHom = J_rev p ∧ (comp p).spin = 1 ∧
        (∀ i : Fin n, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i) ∧
        (∀ i₁ i₂ : Fin n, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂) ∧
        (∀ h_eq : (comp p).affHom.base 0 = (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))).base 0,
          let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (comp p).affHom.base 0) keepP :=
            Eq.rec (motive := fun (x0 : MPt) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => x0) keepP)
              C_p h_eq.symm
          IsRootedOpPhysicalComparisonV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) 1
            (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp p) Cbar_p C_comp) ∧
        (h4ConjParamV1 p = p →
         ∀ (h_R : R_bar (h4ConjParamV1 p) = R p)
           (h_J : J_aff_bar (h4ConjParamV1 p) = J_aff p),
          chartSwapBar = chartSwap →
          JOp_bar p = JOp p → ZOp_bar p = ZOp p → jMod_bar p = jMod p →
          let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
              (fun _ : MPt => conjOpTuple (R p)) (fun _ : MPt => (0 : MPt))
              (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R p)).modDom 0 c) :=
            Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
                (fun _ : MPt => (0 : MPt))
                (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
              Cbar_p h_R
          let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (conjCalibratedAffineHom (J_aff p)).base 0) keepP :=
            Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP)
              C_p h_J
          IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (jMod p)
            Cbar_r C_r ∧
          ∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p)
              (fun i v => opModSmul s (jMod p i v)) Cbar_r C_r))

/-! ### 5. Parameter-Chart Overlap Gluing via Unique Jointly Holomorphic Normalized Units `P` -/

/-- Gluing of two parameter-chart real-structure families on `Ω_ov := Ω₁ ∩ Ω₂` (paired with their
conjugate partner charts on `h4ConjParamV1 ⁻¹' Ω_ov`) via unique jointly holomorphic normalized
comparison units `P : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym` (`f4FamilyIsAnalytic 0`):
- **B4** Design A: explicit `Set.MapsTo` guards on `W_gl` (into `opCompDtgt` of Chart 2 and into
  `(Obar p).OOp`), explicit `opCompModDtgtV2` guard on `W_tgt` for module gluing, and a
  **`p`-independent** paired complex real-square gluing cocycle on sky-covering tubes `W_sq_gl`
  written directly in terms of the actual `(ZOp₁, ZOp₂, JOp₁, P, P_bar, O_p.phiOp)` (valid for
  arbitrary `(ref₁, ref₂)` and nontrivial diagonal associators `O.COp`, with zero fiberwise
  refinement re-selection and zero unconstrained existentials). -/
def IsRootedOpRealFamilyOverlapGluingV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k))
    (n₁ n₂ : ℕ)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ chartSwap₁_bar : Fin n₁ → Fin n₁)
    (chartSwap₂ chartSwap₂_bar : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂))
    (J_aff₁ J_aff₁_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂ J_aff₂_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂))
    (JOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym)
    (JOp₂ : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym)
    (ZOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym)
    (ZOp₂ : H1PassiveParameterV1 k → Fin n₂ → F1ZSym)
    (jMod₁ : H1PassiveParameterV1 k → Fin n₁ → OpModSec → OpModSec)
    (jMod₂ : H1PassiveParameterV1 k → Fin n₂ → OpModSec → OpModSec)
    (W_gl W_gl_bar : Fin n₁ → Fin n₂ → Set F1PhasePt)
    (P P_bar : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym) : Prop :=
  let Ω_ov : Set (H1PassiveParameterV1 k) := Ω₁ ∩ Ω₂
  let Obar : H1PassiveParameterV1 k → IndependentOperatorTuple ι := h4ConjParamOpV1 O
  let Rbar₁ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁) :=
    fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
  let Rbar₂ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) :=
    fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
  let J_rev₁ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁) :=
    fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
  let J_rev₂ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) :=
    fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
  (∀ i₁ i₂,
    let a₁ : ι := ref₁_bar i₁
    let a₂ : ι := ref₂_bar i₂
    let b₁ : ι := ref₁ (chartSwap₁ i₁)
    let b₂ : ι := ref₂ (chartSwap₂ i₂)
    IsOpen (W_gl i₁ i₂) ∧ f1IsConic (W_gl i₁ i₂) ∧ W_gl i₁ i₂ ⊆ f1ConicSector ∧
    f4FamilyIsAnalytic 0 Ω_ov (W_gl i₁ i₂) (fun p : H1PassiveParameterV1 k => P p i₁ i₂) ∧
    f4FamilyIsAnalytic 0 Ω_ov (W_gl i₁ i₂)
      (fun p : H1PassiveParameterV1 k => f1ZAdjoint 0 (P p i₁ i₂)) ∧
    ∀ p ∈ Ω_ov,
      let O_p : IndependentOperatorTuple ι := O p.1 p.2
      g5IsNormalizedUnitary (W_gl i₁ i₂) (P p i₁ i₂) ∧
      W_gl i₁ i₂ ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ (chartSwap₁ i₁) ∧
      W_gl i₁ i₂ ⊆ O_p.OOp b₁ b₂ ∧
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (W_gl i₁ i₂)
        (opCompDtgt (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂)) ∧
      Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ (chartSwap₁ i₁)) (W_gl i₁ i₂)
        ((Obar p).OOp a₁ a₂) ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl i₁ i₂ →
        Set.MapsTo (fun q : F1PhasePt =>
          opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂)
            (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt
            (JOp₁ p i₁ ((Obar p).phiOp a₁ a₂ A))
            (g5Ad (P p i₁ i₂) m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) ∧
      -- Uniqueness of normalized unitary P p i₁ i₂ on W_gl i₁ i₂
      (∀ P' : F1ZSym,
        g5IsNormalizedUnitary (W_gl i₁ i₂) P' →
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl i₁ i₂ →
          Set.MapsTo (fun q : F1PhasePt =>
            opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂)
              (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt
              (JOp₁ p i₁ ((Obar p).phiOp a₁ a₂ A))
              (g5Ad P' m (O_p.phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
        f1ZEqOn (W_gl i₁ i₂) P' (P p i₁ i₂))) ∧
  -- Sky coverage of overlapping pairs (i₁, i₂) for every p ∈ Ω_ov
  (∀ p ∈ Ω_ov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∃ (i₁ : Fin n₁) (i₂ : Fin n₂),
      AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) (chartSwap₁ i₁) ∧
      AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) (chartSwap₂ i₂) ∧
      f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) (chartSwap₁ i₁)) t ∈
        W_gl i₁ i₂) ∧
  -- Module gluing preserving the same original root atlas & cone frame (with B4 opCompModDtgtV2 guard)
  (∀ p ∈ Ω_ov, ∀ i₁ i₂ W_src W_tgt,
    let O_p : IndependentOperatorTuple ι := O p.1 p.2
    let a₁ : ι := ref₁_bar i₁
    let a₂ : ι := ref₂_bar i₂
    let b₁ : ι := ref₁ (chartSwap₁ i₁)
    let b₂ : ι := ref₂ (chartSwap₂ i₂)
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂) ∩
      opModDomOv (Obar p) 0 a₂ a₁ →
    IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
    W_tgt ⊆ opCompModDtgtV2 (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ (chartSwap₁ i₁) ∩
      opModDomOv O_p 0 b₁ b₂ →
    (∀ pt' ∈ W_tgt,
      f1ContactToPhase (atlasCoord O_p.phiY
        (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt'.1) b₁) pt'.2 ∈ W_gl i₁ i₂ ∧
      (p1p1Coord (O_p.modPatch b₁) (O_p.modPatch b₂) pt'.1, pt'.2) ∈
        opCompModDtgtV2 (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ (chartSwap₂ i₂) ∧
      ∀ q1 : ℂ × ℂ,
        AtlasMapsTo (Rbar₁ p).OY (Rbar₁ p).phiY (R₁ p).OY (R₁ p).phiY (J_rev₁ p).Vsrc (J_rev₁ p).f
          ((Rbar₁ p).Q 0 ((Rbar₁ p).modPatch i₁).1 ((Rbar₁ p).modPatch i₁).2 q1)
          ((R₁ p).Q 0 ((R₁ p).modPatch (chartSwap₁ i₁)).1 ((R₁ p).modPatch (chartSwap₁ i₁)).2 pt'.1) →
        (p1p1Coord ((Obar p).modPatch a₁) ((Obar p).modPatch a₂) q1, pt'.2) ∈ W_src) →
    ∀ d v, opModIsAnalytic d W_src v →
      opModEqOn W_tgt
        (jMod₁ p i₁ ((Obar p).tauMod 0 a₁ a₂ v))
        (O_p.modAct 0 b₁ (P p i₁ i₂) (O_p.tauMod 0 b₁ b₂ (jMod₂ p i₂ v)))) ∧
  -- Direct p-independent paired complex real-square gluing cocycle on actual (ZOp₁, ZOp₂, JOp₁, P, P_bar, O.phiOp) (B4 Design A)
  ∃ W_sq_gl : Fin n₁ → Fin n₂ → Set F1PhasePt,
    (∀ j₁ j₂,
      let i₁ : Fin n₁ := chartSwap₁_bar j₁
      let i₂ : Fin n₂ := chartSwap₂_bar j₂
      let b₁ : ι := ref₁ j₁
      let b₂ : ι := ref₂ j₂
      IsOpen (W_sq_gl j₁ j₂) ∧ f1IsConic (W_sq_gl j₁ j₂) ∧ W_sq_gl j₁ j₂ ⊆ f1ConicSector ∧
      W_sq_gl j₁ j₂ ⊆ W_gl i₁ i₂ ∧
      ∀ p ∈ Ω_ov,
        let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
        let O_p : IndependentOperatorTuple ι := O p.1 p.2
        W_sq_gl j₁ j₂ ⊆
          opPairedRealDsqV1 (R₁ p) (R₁_bar pbar) (J_aff₁ p) (J_aff₁_bar pbar) chartSwap₁_bar j₁ ∧
        Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (W_sq_gl j₁ j₂)
          (opPairedRealDsqV1 (R₂ p) (R₂_bar pbar) (J_aff₂ p) (J_aff₂_bar pbar) chartSwap₂_bar j₂) ∧
        Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (W_sq_gl j₁ j₂)
          (f1ConjPhaseSet (W_gl_bar j₁ j₂)) ∧
        f1ZEqOn (W_sq_gl j₁ j₂) (ZOp₁ p j₁)
          (f1ZProd 0 0
            (f1ZProd 0 0 (JOp₁ p i₁ (f1ZConj (P_bar pbar j₁ j₂))) (P p i₁ i₂))
            (O_p.phiOp b₁ b₂ (ZOp₂ p j₂)))) ∧
    (∀ p ∈ Ω_ov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∃ (j₁ : Fin n₁) (j₂ : Fin n₂),
        AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab1 ab2 z) j₁ ∧
        AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab1 ab2 z) j₂ ∧
        f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab1 ab2 z) j₁) t ∈ W_sq_gl j₁ j₂)

/-! ### 6. Direct J.7 Curved Rank-4 Antilinear Duality Family on THAT SAME Family -/

/-- Direct Proposition J.7 curved rank-4 antilinear duality `(𝒯_{LT,ray}(p))_y → (𝒯_{LT,ray}^*(p̄))_{ι(y)}`
on THAT SAME bounded operator family `F` over `Ω_cov`:
- Jointly holomorphic normal-coordinate Einstein metric `gN(p, x)` obeying exact paired Schwarz
  symmetry `gN(p̄, σ x) = σ_mat (gN(p, x))` and fixed-mark isometric to the decoded metric `G(p, x)`
  via jointly holomorphic `(φ_exp(p), ψ_exp(p))` (matching `J_aff_orig(p).base`);
- Jointly holomorphic radial frame `F_N`, geodesic flow `γ_N`, hit atlas `φ_hit`, and curved
  Einstein local-twistor transport `P_LT(p, x, k, t)` solving `j6EinsteinLTConn (L p) (gN p) (F_N p)`
  (valid for ALL `Λ` including `Λ = 0`, zero division by `Λ`);
- Paired complex & real-ray Hermitian transport conservation, global `J6CurvedLorentzPairedCocycle`,
  infinity-form duality (including `Λ = 0`), curved raywise flag exchange (`j2FlagLine ↔ j2FlagAnnLine`),
  curved transported point-plane duality (`P_LT(U_X) ↔ Ann(P_LT(U_{X†}))`) (**M2**), and real-slice
  `IsMarkedRealLorentzEinsteinGerm` + `IsComplexificationOf`. -/
def IsCurvedLorentzDualityFamilyV1 {k : ℕ}
    (L : GenerationParam k → ℂ → ℂ)
    (Ω_cov : Set (H1PassiveParameterV1 k)) (r_G ρ_N r_N K_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ_hit : H1PassiveParameterV1 k → Bool × Bool → Bool × Bool → (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
    fun p => hitTransition (fun x : Point => F_N (p, x))
      (fun (x k : Point) (t : ℂ) => γ_N (p, x, k, t)) Tm_N r_N e
  let O_hit : H1PassiveParameterV1 k → Bool × Bool → Bool × Bool → Set (Fin 5 → ℂ) :=
    fun p i j => hitOverlap (fun x : Point => F_N (p, x))
      (fun (x k : Point) (t : ℂ) => γ_N (p, x, k, t)) Tm_N r_N i j
  let T_LT : H1PassiveParameterV1 k → Bool × Bool → Bool × Bool → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
    fun p => j2RayLTTransition (fun _ : Point => (1 : Matrix (Fin 4) (Fin 4) ℂ))
      (fun x : Point => F_N (p, x))
      (fun (x k : Point) (t : ℂ) => γ_N (p, x, k, t))
      (fun (x k : Point) (t : ℂ) => P_LT (p, x, k, t)) Tm_N e (φ_hit p)
  IsOpen Ω_cov ∧ (∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov) ∧
  0 < r_G ∧ 0 < ρ_N ∧ 0 < r_N ∧ r_N ≤ ρ_N ∧ 0 < K_N ∧ 3 * r_N ≤ Tm_N ∧
  -- Joint holomorphy of gN, φ_exp, ψ_exp, F_N, γ_N, P_LT
  (∀ a b : Index,
    AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => gN q a b)
      (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
    AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => F_N q a b)
      (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N)) ∧
  AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
  AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
  AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N K_N Tm_N) ∧
  (∀ a b : Fin 4,
    AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × (Point × Point × ℂ) => P_LT q a b)
      (Ω_cov ×ˢ flowDom r_N K_N Tm_N)) ∧
  -- Normal-coordinate Einstein family & exact paired Schwarz symmetry
  (∀ p ∈ Ω_cov,
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let Λ_p : ℂ := L p.1 p.2
    IsMarkedNormalEinsteinOn Λ_p (fun x : Point => gN (p, x)) ρ_N ∧
    IsMarkedEinsteinGerm Λ_p (fun x : Point => gN (p, x)) ∧
    IsRadialFrameOn (fun x : Point => gN (p, x)) ρ_N (fun x : Point => F_N (p, x)) ∧
    IsHitFlowData (fun x : Point => gN (p, x)) (fun x : Point => F_N (p, x))
      (fun (x k : Point) (t : ℂ) => γ_N (p, x, k, t)) ρ_N r_N K_N Tm_N ∧
    IsHitTransition (fun x : Point => F_N (p, x))
      (fun (x k : Point) (t : ℂ) => γ_N (p, x, k, t)) Tm_N r_N e (φ_hit p) ∧
    IsFixedMarkIsometryVia (fun x : Point => φ_exp (p, x))
      (fun x : Point => gN (p, x)) (fun x : Point => G (p, x)) ∧
    IsFixedMarkIsometryVia (fun y : Point => ψ_exp (p, y))
      (fun x : Point => G (p, x)) (fun x : Point => gN (p, x)) ∧
    (fun x : Point => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
    (fun y : Point => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id ∧
    (∀ x ∈ Metric.ball (0 : Point) ρ_N,
      gN (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x)) ∧
      F_N (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (F_N (p, x))) ∧
    -- Curved Einstein local-twistor ODE & infinity-form invariance (all Λ, incl. Λ = 0)
    (∀ x k : Point, ‖x‖ < r_N → ‖k‖ < K_N →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm_N)
        (fun t : ℂ => j6EinsteinLTConn Λ_p (fun y : Point => gN (p, y)) (fun y : Point => F_N (p, y))
          (γ_N (p, x, k, t)) (deriv (fun s : ℂ => γ_N (p, x, k, s)) t))
        (fun t : ℂ => P_LT (p, x, k, t)) ∧
      ∀ t : ℂ, ‖t‖ < Tm_N →
        j3PullbackTwoForm (P_LT (p, x, k, t)) (i3InfinityCov (Λ_p / 6)) = i3InfinityCov (Λ_p / 6) ∧
        j3PushforwardContraTwoForm (P_LT (p, x, k, t)) (i3InfinityContra (Λ_p / 6)) =
          i3InfinityContra (Λ_p / 6)) ∧
    -- Descended SL_4(ℂ) cocycle & paired complex / real-ray Hermitian conservation
    J2IsDescendedLTBundleCocycle (fun i : Bool × Bool => canonChart r_N i)
      (O_hit p) (φ_hit p) (T_LT p) ∧
    (∀ (x k : Point) (t : ℂ), ‖x‖ < r_N → ‖k‖ < K_N → ‖t‖ < Tm_N →
      γ_N (pbar, LorentzWavePair.sigma x, LorentzWavePair.sigma k, star t) =
        LorentzWavePair.sigma (γ_N (p, x, k, t)) ∧
      (P_LT (p, x, k, star t)).conjTranspose * j7HermitianH *
        P_LT (pbar, LorentzWavePair.sigma x, LorentzWavePair.sigma k, t) = j7HermitianH) ∧
    (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit p i j →
      h4LorentzRayInvV1 w ∈ O_hit pbar i.swap j.swap ∧
      φ_hit pbar i.swap j.swap (h4LorentzRayInvV1 w) = h4LorentzRayInvV1 (φ_hit p i j w) ∧
      hitTime (fun x : Point => F_N (pbar, x))
        (fun (x k : Point) (t : ℂ) => γ_N (pbar, x, k, t)) Tm_N e (φ_hit pbar)
        i.swap j.swap (h4LorentzRayInvV1 w) =
        star (hitTime (fun x : Point => F_N (p, x))
          (fun (x k : Point) (t : ℂ) => γ_N (p, x, k, t)) Tm_N e (φ_hit p) i j w)) ∧
    -- Global paired curved cocycle descending J_LT : (𝒯_{LT,ray}(p))_y → (𝒯_{LT,ray}^*(p̄))_{ι(y)}
    J6CurvedLorentzPairedCocycle (O_hit p) (T_LT p) (T_LT pbar) Prod.swap h4LorentzRayInvV1 ∧
    (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit p i j →
      ∀ Z : Fin 4 → ℂ,
        j7AntilinearDual ((T_LT p i j w).mulVec Z) =
          Matrix.vecMul (j7AntilinearDual Z) (T_LT pbar i.swap j.swap (h4LorentzRayInvV1 w))⁻¹ ∧
        j7AntilinearDualComp (j7AntilinearDual Z) = Z) ∧
    -- Infinity-form, curved raywise flag, and curved transported point-plane duality (including Λ = 0; M2)
    (j7HermitianH⁻¹ * (i3InfinityCov (Λ_p / 6)).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose =
      i3InfinityContra (L pbar.1 pbar.2 / 6)) ∧
    (∀ (i : Bool × Bool) (w : Fin 5 → ℂ),
      j7AntilinearDual '' (j2FlagLine (p1Spinor i.2 (w 4)) : Set (Fin 4 → ℂ)) =
        (j2FlagAnnLine (p1Spinor i.swap.1 ((h4LorentzRayInvV1 w) 3)) : Set (Fin 4 → ℂ)) ∧
      j7AntilinearDualComp '' (j2FlagAnnLine (p1Spinor i.1 (w 3)) : Set (Fin 4 → ℂ)) =
        (j2FlagLine (p1Spinor i.swap.2 ((h4LorentzRayInvV1 w) 4)) : Set (Fin 4 → ℂ))) ∧
    (∀ (x k : Point) (t : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      ‖x‖ < r_N → ‖k‖ < K_N → ‖t‖ < Tm_N →
      j7AntilinearDual ''
        (Matrix.toLin' (P_LT (p, x, k, star t)) '' j7PointPlane X) =
        {W : Fin 4 → ℂ |
          ∀ Z' ∈ Matrix.toLin'
            (P_LT (pbar, LorentzWavePair.sigma x, LorentzWavePair.sigma k, t)) ''
              j7PointPlane X.conjTranspose,
            dotProduct W Z' = 0}) ∧
    -- Real-slice specialization: real-analytic Lorentzian Einstein germ & self-dual J_LT
    (pbar = p →
      let gR : RealMetricField := restrictToRealMetric (fun x : Point => gN (p, x))
      IsLorentzRealGerm (fun x : Point => gN (p, x)) ∧
      IsMarkedRealLorentzEinsteinGerm Λ_p.re gR ∧
      IsComplexificationOf (fun x : Point => gN (p, x)) gR ∧
      J6CurvedLorentzPairedCocycle (O_hit p) (T_LT p) (T_LT p) Prod.swap h4LorentzRayInvV1 ∧
      ∀ (x k : Point) (t : ℝ), ‖x‖ < r_N → ‖k‖ < K_N → ‖(t : ℂ)‖ < Tm_N →
        LorentzWavePair.sigma x = x → LorentzWavePair.sigma k = k →
        (P_LT (p, x, k, (t : ℂ))).conjTranspose * j7HermitianH * P_LT (p, x, k, (t : ℂ)) =
          j7HermitianH))

/-! ### 7. Finite-Jet & Conditioned-Finite-Diagram Compatibility by Restriction of THAT SAME Family -/

/-- Finite-jet (`h5JetEq`, `iteratedFDeriv ℂ`, `iteratedFDeriv ℝ`, `f4ParamJet N`, `j7JetConj M`)
and conditioned-finite-diagram compatibility obtained strictly by restriction and truncation of
THAT SAME constructed real-structure and J.7 duality family (B2: module-square jets take inputs on
`V_mod` and conclude on the sky-covering `V_sq`). -/
def IsLorentzRealFamilyJetsAndDiagramCompatV1 {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k))
    (n : ℕ) (chartSwap : Fin M → Fin n → Fin n)
    (U_sq : Fin M → Fin n → Set F1PhasePt)
    (V_mod V_sq : Fin M → Fin n → Set H3ModQ)
    (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
    (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (ρ_N r_N K_N Tm_N : ℝ)
    (gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let Ω_cov : Set (H1PassiveParameterV1 k) := ⋃ m : Fin M, Ω m
  -- (1) Joint complex & real Fréchet jets of the operator real square, ZOp coherence, and
  --     standardized module real square on every paired chart Ω m
  (∀ (m : Fin M),
    let m' : Fin M := paramSwap m
    (∀ j : Fin n,
      let ψ_sq : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
        fun p P => JOp m p (chartSwap m' j) (f1ZConj (JOp m' (h4ConjParamV1 p) j (f1ZConj P)))
      (∀ (d : ℤ) (N : ℕ) (z : H1PassiveParameterV1 k × F1PhasePt),
        z ∈ Ω m ×ˢ U_sq m j →
        ∀ c : Fin 3,
          let fL : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
            fun w => ψ_sq w.1 (f1ZCoordY c) d w.2.1 w.2.2
          let fR : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
            fun w => g5Ad (ZOp m w.1 j) 0 (f1ZCoordY c) d w.2.1 w.2.2
          let gL : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
            fun w => ψ_sq w.1 (f1ZCoordP c) d w.2.1 w.2.2
          let gR : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
            fun w => g5Ad (ZOp m w.1 j) 1 (f1ZCoordP c) d w.2.1 w.2.2
          h5JetEq N z fL fR ∧
          h5JetEq N z gL gR ∧
          ∀ r ≤ N, iteratedFDeriv ℂ r fL z = iteratedFDeriv ℂ r fR z ∧
            iteratedFDeriv ℝ r fL z = iteratedFDeriv ℝ r fR z ∧
            iteratedFDeriv ℂ r gL z = iteratedFDeriv ℂ r gR z ∧
            iteratedFDeriv ℝ r gL z = iteratedFDeriv ℝ r gR z) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
        h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
        ∀ (r N : ℕ) (z : H1PassiveParameterV1 k × H3ModPt),
          z ∈ Ω m ×ˢ h3ConeDom (V_sq m j) →
          let fL : H1PassiveParameterV1 k × H3ModPt → ℂ :=
            fun u => opModToH3Form d
              (τ_J m u.1 (chartSwap m' j)
                (opModSecConj (τ_J m' (h4ConjParamV1 u.1) j (opModSecConj (w u.1)))))
              r u.2.1 u.2.2
          let fR : H1PassiveParameterV1 k × H3ModPt → ℂ :=
            fun u => opModToH3Form d
              (opStdModAct 0 d (straight m u.1 j (ZOp m u.1 j)) (w u.1))
              r u.2.1 u.2.2
          h5JetEq N z fL fR ∧
          ∀ s ≤ N, iteratedFDeriv ℂ s fL z = iteratedFDeriv ℂ s fR z ∧
            iteratedFDeriv ℝ s fL z = iteratedFDeriv ℝ s fR z) ∧
      -- 1-parameter algebraic microdifferential N-jet Euler inner-unit agreement & J.7 jet conjugation
      (∀ (N : ℕ) (a₀ : ℂ) (γ : ℂ → H1PassiveParameterV1 k),
        AnalyticAt ℂ γ a₀ → γ a₀ ∈ Ω m →
        (∀ (d : ℤ) (q : F1PhasePt), q ∈ U_sq m j →
          f4ParamJet N a₀ (fun a : ℂ => ZOp m (γ a) j) d q.1 q.2 =
            f4JetEulerInnerUnit N
              (fun c : Fin 3 => f4ParamJet N a₀ (fun a : ℂ => f4CoordDiff ψ_sq (γ a) c))
              d q.1 q.2) ∧
        (a₀ = 0 →
          let cN : Amplitude.JetAlgebra N :=
            jetTrunc N (fun a : ℂ => L (γ a).1 (γ a).2 / 6)
          let cN_bar : Amplitude.JetAlgebra N :=
            jetTrunc N (fun a : ℂ =>
              L (h4ConjParamV1 (γ (star a))).1 (h4ConjParamV1 (γ (star a))).2 / 6)
          j7JetConj N cN = cN_bar ∧
          j7HermitianHOver (Amplitude.JetAlgebra N) *
              j7JetMatConj N (i3InfinityCovOver (Amplitude.JetAlgebra N) cN) *
              (j7HermitianHOver (Amplitude.JetAlgebra N)).transpose =
            i3InfinityContraOver (Amplitude.JetAlgebra N) cN_bar))) ∧
    (∀ i : Fin n, ∀ (d : ℤ) (N : ℕ) (z : H1PassiveParameterV1 k × F1PhasePt),
      z ∈ Ω m ×ˢ U_sq m (chartSwap m i) →
      let fL : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
        fun w => JOp m w.1 i (f1ZConj (ZOp m' (h4ConjParamV1 w.1) i)) d w.2.1 w.2.2
      let fR : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
        fun w => ZOp m w.1 (chartSwap m i) d w.2.1 w.2.2
      h5JetEq N z fL fR ∧
      ∀ r ≤ N, iteratedFDeriv ℂ r fL z = iteratedFDeriv ℂ r fR z ∧
        iteratedFDeriv ℝ r fL z = iteratedFDeriv ℝ r fR z)) ∧
  -- (2) Complex conditioned finite diagram D compatibility simultaneously on Ω_cov
  ∃ (rCommon uCommon MCommon : ℝ),
    0 < rCommon ∧ 0 < uCommon ∧ 0 ≤ MCommon ∧
    rCommon ≤ ρ_N ∧ rCommon ≤ r_N ∧
    (∀ v : V,
      rCommon ≤ D.coordBuf v ∧ rCommon ≤ D.conicBuf v ∧
      (∀ z ∈ D.core v, Metric.closedBall z (rCommon / 2) ⊆ D.parent v) ∧
      (∀ z ∈ D.conicCore v, Metric.closedBall z (rCommon / 2) ⊆ D.conicParent v)) ∧
    (∀ e : E, D.mapBound e ≤ MCommon) ∧
    (∀ u : U,
      uCommon ≤ D.unitLower u ∧ D.unitUpper u ≤ MCommon ∧
      AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
          (D.unitVal u x.1.1 x.1.2 x.2)⁻¹)
        (Ω_cov ×ˢ D.parent (D.unitVertex u)) ∧
      ∀ p ∈ Ω_cov, ∀ z ∈ D.parent (D.unitVertex u),
        D.unitVal u p.1 p.2 z ≠ 0 ∧ ‖(D.unitVal u p.1 p.2 z)⁻¹‖ ≤ uCommon⁻¹) ∧
    (∀ c : C,
      rCommon ≤ D.compBuf c ∧
      AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.compStart c)) → ℂ) =>
          pathEval D x.1.1 x.1.2 (D.compPath c) x.2)
        (Ω_cov ×ˢ D.compDomain c) ∧
      ∀ p ∈ Ω_cov, ∀ z ∈ D.compDomain c,
        Metric.ball (pathEval D p.1 p.2 (D.compPath c) z) rCommon ⊆ D.parent (D.compEnd c) ∧
        Metric.closedBall (pathEval D p.1 p.2 (D.compPath c) z) (rCommon / 2) ⊆
          D.parent (D.compEnd c)) ∧
    -- Simultaneous order-d Fréchet derivative bounds on compact subsets of Ω_cov covering D & J.7
    (∀ (d : ℕ) (K_p : Set (H1PassiveParameterV1 k))
      (K_v : (v : V) → Set (Fin (D.dim v) → ℂ))
      (K_c : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℂ)),
      IsCompact K_p → K_p ⊆ Ω_cov →
      (∀ v : V, IsCompact (K_v v) ∧ K_v v ⊆ D.parent v) →
      (∀ c : C, IsCompact (K_c c) ∧ K_c c ⊆ D.compDomain c) →
      ∃ Cd : ℝ, 0 ≤ Cd ∧
        ∀ j ≤ d, ∀ p ∈ K_p,
          ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k => L q.1 q.2) p‖ ≤ Cd ∧
          (∀ e : E,
            (∀ z ∈ K_v (D.src e),
              ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.src e)) → ℂ) =>
                D.edgeMap e x.1.1 x.1.2 x.2) (p, z)‖ ≤ Cd) ∧
            (∀ w ∈ K_v (D.tgt e),
              ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.tgt e)) → ℂ) =>
                D.edgeInv e x.1.1 x.1.2 x.2) (p, w)‖ ≤ Cd)) ∧
          (∀ c : C, ∀ z ∈ K_c c,
            ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.compStart c)) → ℂ) =>
              pathEval D x.1.1 x.1.2 (D.compPath c) x.2) (p, z)‖ ≤ Cd) ∧
          (∀ x ∈ Metric.closedBall (0 : Point) (rCommon / 2), ∀ a b : Index,
            ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × Point => gN q a b) (p, x)‖ ≤ Cd ∧
            ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × Point => F_N q a b) (p, x)‖ ≤ Cd) ∧
          (∀ u ∈ Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
              (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2)),
            ‖iteratedFDeriv ℂ j γ_N (p, u)‖ ≤ Cd ∧
            ∀ a b : Fin 4,
              ‖iteratedFDeriv ℂ j
                (fun q : H1PassiveParameterV1 k × (Point × Point × ℂ) => P_LT q a b) (p, u)‖ ≤ Cd))

/-- Real-slice real-analyticity (`AnalyticOnNhd ℝ`), real Lorentzian Einstein family `gR`,
real-slice finite Fréchet jets (`iteratedFDeriv ℝ`), and real-compatible conditioned finite
diagram `D` accommodation (`realStepEval`, `realPathEval`, positive buffers, and simultaneous
order-`d` real derivative bounds) obtained strictly by restricting THAT SAME constructed family
to `realΩ_m := h4OfRealParamV1 ⁻¹' Ω m` (B2: standardized module real-analyticity takes inputs
on `V_mod` and concludes on the sky-covering `V_sq`). -/
def IsRealSliceDiagramAndRealAnalyticCompatV1 {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ)
    (realBase realRetained : Set (Fin k → ℝ)) (Rrad : ℝ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k))
    (n : ℕ) (chartSwap : Fin M → Fin n → Fin n)
    (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
    (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
    (V_mod V_sq : Fin M → Fin n → Set H3ModQ)
    (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
    (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (ρ_N r_N K_N Tm_N : ℝ)
    (gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let realΩ : Fin M → Set ((Fin k → ℝ) × ℝ) := fun m => h4OfRealParamV1 ⁻¹' Ω m
  let realΩ_cov : Set ((Fin k → ℝ) × ℝ) := ⋃ m : Fin M, realΩ m
  let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
    fun s t => restrictToRealMetric (fun x : Point => gN (h4OfRealParamV1 (s, t), x))
  IsOpen realΩ_cov ∧
  realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realΩ_cov ∧
  (∀ m : Fin M, IsOpen (realΩ m)) ∧
  -- (1) Real-analyticity of JOp, TOp, ZOp, and standardized module maps τ_J on every real chart realΩ m
  (∀ (m : Fin M),
    let m' : Fin M := paramSwap m
    ∀ j : Fin n,
      (∀ d : ℤ,
        AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
          ZOp m (h4OfRealParamV1 z.1) j d z.2.1 z.2.2) (realΩ m ×ˢ U_sq m j) ∧
        (∀ c : Fin 3,
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
            JOp m (h4OfRealParamV1 z.1) j (f1ZCoordY c) d z.2.1 z.2.2) (realΩ m ×ˢ U_tgt m j) ∧
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
            JOp m (h4OfRealParamV1 z.1) j (f1ZCoordP c) d z.2.1 z.2.2) (realΩ m ×ˢ U_tgt m j)) ∧
        (∀ r : Fin n,
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
            TOp m (h4OfRealParamV1 z.1) j r d z.2.1 z.2.2) (realΩ m ×ˢ U_ov m j r))) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
        h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
        ∀ r : ℕ,
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × H3ModPt =>
            opModToH3Form d (τ_J m (h4OfRealParamV1 z.1) (chartSwap m' j)
              (opModSecConj (τ_J m' (h4OfRealParamV1 z.1) j (opModSecConj (w (h4OfRealParamV1 z.1))))))
              r z.2.1 z.2.2)
            (realΩ m ×ˢ h3ConeDom (V_sq m j)) ∧
          AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × H3ModPt =>
            opModToH3Form d (opStdModAct 0 d (straight m (h4OfRealParamV1 z.1) j
              (ZOp m (h4OfRealParamV1 z.1) j)) (w (h4OfRealParamV1 z.1))) r z.2.1 z.2.2)
            (realΩ m ×ˢ h3ConeDom (V_sq m j)))) ∧
  -- (2) Real-analytic Lorentzian Einstein family gR & real-compatible conditioned diagram D on common realU
  ∃ (realU : Set ((Fin k → ℝ) × ℝ)) (rReal uReal MReal : ℝ),
    IsOpen realU ∧
    realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realU ∧
    realU ⊆ realΩ_cov ∧
    (∀ st ∈ realU, st.1 ∈ realBase) ∧
    0 < rReal ∧ rReal ≤ ρ_N ∧ rReal ≤ r_N ∧ 0 < uReal ∧ 0 ≤ MReal ∧
    (∀ u ∈ Metric.ball (0 : RealPoint) rReal,
      PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) ρ_N) ∧
    (∀ a b : Fin 4,
      AnalyticOnNhd ℝ (fun v : ((Fin k → ℝ) × ℝ) × RealPoint => gR v.1.1 v.1.2 v.2 a b)
        (realU ×ˢ Metric.ball (0 : RealPoint) rReal)) ∧
    (∀ st ∈ realU,
      let p : H1PassiveParameterV1 k := h4OfRealParamV1 st
      IsLorentzRealGerm (fun x : Point => gN (p, x)) ∧
      IsMarkedRealLorentzEinsteinGerm (L p.1 p.2).re (gR st.1 st.2) ∧
      IsComplexificationOf (fun x : Point => gN (p, x)) (gR st.1 st.2)) ∧
    -- Real-slice conditioned finite diagram D accommodation (Def. 2.1 L168–170)
    (∀ e : E,
      D.mapBound e ≤ MReal ∧
      AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
          realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
        (realU ×ˢ realSliceSet (D.parent (D.src e))) ∧
      AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
          realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
        (realU ×ˢ realSliceSet (D.parent (D.tgt e))) ∧
      ∀ st ∈ realU,
        (∀ x ∈ realSliceSet (D.core (D.src e)),
          realStepEval D st.1 st.2 (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) ∧
          realStepEval D st.1 st.2 (.bwd e) (realStepEval D st.1 st.2 (.fwd e) x) = x) ∧
        (∀ y ∈ realSliceSet (D.core (D.tgt e)),
          realStepEval D st.1 st.2 (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) ∧
          realStepEval D st.1 st.2 (.fwd e) (realStepEval D st.1 st.2 (.bwd e) y) = y)) ∧
    (∀ u : U, uReal ≤ D.unitLower u ∧ D.unitUpper u ≤ MReal) ∧
    (∀ c : C,
      rReal ≤ D.compBuf c ∧
      AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
          realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
        (realU ×ˢ realSliceSet (D.compDomain c)) ∧
      ∀ st ∈ realU, ∀ x ∈ realSliceSet (D.compDomain c),
        ofRealVec (realPathEval D st.1 st.2 (D.compPath c) x) =
          pathEval D (ofRealVec st.1) (st.2 : ℂ) (D.compPath c) (ofRealVec x) ∧
        Metric.ball (realPathEval D st.1 st.2 (D.compPath c) x) rReal ⊆
          realSliceSet (D.parent (D.compEnd c)) ∧
        Metric.closedBall (realPathEval D st.1 st.2 (D.compPath c) x) (rReal / 2) ⊆
          realSliceSet (D.parent (D.compEnd c))) ∧
    -- Simultaneous order-d real Fréchet derivative bounds on compact real subsets covering D, gR, & J.7
    (∀ (d : ℕ) (K_v : (v : V) → Set (Fin (D.dim v) → ℝ))
      (K_c : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℝ)),
      (∀ v : V, IsCompact (K_v v) ∧ K_v v ⊆ realSliceSet (D.parent v)) →
      (∀ c : C, IsCompact (K_c c) ∧ K_c c ⊆ realSliceSet (D.compDomain c)) →
      ∃ Cd : ℝ, 0 ≤ Cd ∧
        ∀ j ≤ d, ∀ st ∈ realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad,
          ‖iteratedFDeriv ℝ j (fun q : (Fin k → ℝ) × ℝ => (L (ofRealVec q.1) (q.2 : ℂ)).re) st‖ ≤ Cd ∧
          (∀ e : E,
            (∀ x ∈ K_v (D.src e),
              ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
                realStepEval D v.1.1 v.1.2 (.fwd e) v.2) (st, x)‖ ≤ Cd) ∧
            (∀ y ∈ K_v (D.tgt e),
              ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
                realStepEval D v.1.1 v.1.2 (.bwd e) v.2) (st, y)‖ ≤ Cd)) ∧
          (∀ c : C, ∀ x ∈ K_c c,
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              realPathEval D v.1.1 v.1.2 (D.compPath c) v.2) (st, x)‖ ≤ Cd) ∧
          (∀ x ∈ Metric.closedBall (0 : RealPoint) (rReal / 2), ∀ a b : Fin 4,
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × RealPoint =>
              gR v.1.1 v.1.2 v.2 a b) (st, x)‖ ≤ Cd) ∧
          (∀ x ∈ Metric.closedBall (0 : Point) (rReal / 2), ∀ a b : Index,
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × Point =>
              F_N (h4OfRealParamV1 v.1, v.2) a b) (st, x)‖ ≤ Cd) ∧
          (∀ u ∈ Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
              (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2)),
            ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
              γ_N (h4OfRealParamV1 v.1, v.2)) (st, u)‖ ≤ Cd ∧
            ∀ a b : Fin 4,
              ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
                P_LT (h4OfRealParamV1 v.1, v.2) a b) (st, u)‖ ≤ Cd))

/-! ### 8. Bundled Paired Lorentz Real-Structure Family Lift (Shared by Part 1 & Part 2; M1, B5, M3) -/

/-- Complete paired complex bounded holomorphic Lorentz real-structure family lift on `(F, K_sym, Ω₀)`,
shared verbatim by Part 1 and Part 2 (**M1**):
- (a) Whole-parameter normalized cone flat `f₁` matching `F.base.rootAtlas.flat`;
- (b) Finite paired parameter-chart cover `(M, paramSwap, Ω)` of `K_sym` (`paramSwap m = m` on
  every chart meeting the real slice) and germ-unique decoded holomorphic Einstein metric `G`;
- (c) Per-chart rooted real-structure family `IsRootedOpRealFamilyChartV1`, base-map identity
  `(J_aff_orig m p).base =ᶠ[𝓝 0] conjBaseMap (φ_exp p̄) ∘ ψ_exp p`, and flat-frame/central-spin
  `J6LorentzDualityNaturality (L p.1 p.2) (comp m p)` (**M3**: genuine curved J.7 duality lives
  in `IsCurvedLorentzDualityFamilyV1` in clause (f));
- (d) Overlap gluing `IsRootedOpRealFamilyOverlapGluingV1` across `Ω m₁ ∩ Ω m₂` and exact
  triple-overlap associator cocycle on `Ω m₁ ∩ Ω m₂ ∩ Ω m₃` WITH the `Obar_p.O3Op` preimage
  guard (**B5**);
- (e) Common uniform Gevrey-1 bounds across all finite charts `m : Fin M`;
- (f) Direct J.7 curved rank-4 antilinear duality `IsCurvedLorentzDualityFamilyV1`;
- (g) Finite-jet and complex conditioned-finite-diagram compatibility
  `IsLorentzRealFamilyJetsAndDiagramCompatV1`. -/
def IsPairedLorentzRealFamilyLiftV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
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
    (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (r_G ρ_N r_N K_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
    fun w => (O w.1.1 w.1.2).coneLocSys w.2
  let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
  let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
  let Ω_cov : Set (H1PassiveParameterV1 k) := ⋃ m : Fin M, Ω m
  -- (a) Whole-parameter normalized cone flat f₁ preserving F.base.rootAtlas
  IsOpen S₁ ∧ F.base.pointCore ⊆ S₁ ∧ h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ ∧
  (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
    ∀ I z, z ∈ f1SkyConeSlitDom I →
      (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
        F.base.rootAtlas.flat w I z = f₁ w I z) ∧
  -- (b) Finite paired parameter-chart cover of K_sym & germ-unique decoded holomorphic metric G
  IsOpen Ω_cov ∧ K_sym ⊆ Ω_cov ∧ Ω_cov ⊆ Ω₀ ∧
  (∀ m : Fin M,
    paramSwap (paramSwap m) = m ∧
    Ω m ⊆ Ω₀ ∧
    Ω (paramSwap m) = h4ConjParamV1 ⁻¹' (Ω m) ∧
    (∀ p ∈ Ω m, h4ConjParamV1 p = p → paramSwap m = m)) ∧
  (∀ j l : Index,
    AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => G q j l)
      (Ω_cov ×ˢ Metric.ball (0 : Point) r_G)) ∧
  (∀ p ∈ Ω_cov,
    G (p, 0) = FixedTangent.metric ∧
    CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x : Point => G (p, x)) ∧
    IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p, x)) ∧
    ∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g' →
      (fun x : Point => G (p, x)) =ᶠ[𝓝 (0 : Point)] g') ∧
  -- (c) On each paired parameter chart Ω m: derived J_aff_orig tied to (φ_exp, ψ_exp) & full
  --     rooted real-structure chart family (JOp, TOp, ZOp, jMod, τ_J, comp)
  (∀ m : Fin M,
    let m' : Fin M := paramSwap m
    IsRootedOpRealFamilyChartV1 F f₁ (Ω m) (ρ_base m) n (ref m) (ref m')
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
      -- Flat-frame / central-spin naturality on `comp m p` (`(comp m p).spin = 1`);
      -- genuine curved J.7 transport/cocycle/flag/point-plane duality lives in clause (f) (M3).
      J6LorentzDualityNaturality (L p.1 p.2) (comp m p))) ∧
  -- (d) Overlap gluing across parameter charts Ω m₁ ∩ Ω m₂ via unique holomorphic P_gl
  --     + exact triple-overlap associator cocycle on Ω m₁ ∩ Ω m₂ ∩ Ω m₃ (with B5 Obar_p.O3Op guard)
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
  -- (e) Common uniform Gevrey-1 bounds across all finite charts m : Fin M
  (∀ (K_p : Fin M → Set (H1PassiveParameterV1 k))
    (K_sq : Fin M → Fin n → Set F1PhasePt),
    (∀ m, IsCompact (K_p m) ∧ K_p m ⊆ Ω m) →
    (∀ m j, IsCompact (K_sq m j) ∧ K_sq m j ⊆ U_sq m j) →
    ∃ M_bd A_bd : ℝ, ∀ m j,
      f1DropHasUniformGevrey (K_p m) (K_sq m j)
        (fun p : H1PassiveParameterV1 k => f1ToDrop 0 (ZOp m p j)) M_bd A_bd) ∧
  -- (f) Direct J.7 curved rank-4 antilinear duality on THAT SAME family
  IsCurvedLorentzDualityFamilyV1 L Ω_cov r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT ∧
  -- (g) Finite-jet & complex conditioned-diagram compatibility on THAT SAME family
  IsLorentzRealFamilyJetsAndDiagramCompatV1 D L M paramSwap Ω n chartSwap U_sq V_mod V_sq
    JOp ZOp straight τ_J ρ_N r_N K_N Tm_N gN F_N γ_N P_LT

end ProjectiveTwistorEinsteinGerms.Cards

end
