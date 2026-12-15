module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator

/-!
# Appendix H.1 Corrected Independent Operator Domain Primitives (`D_h_1_operator_domain_v2`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) superseding the
Section 2 predicates of `D_h_1_independent_operator_v1` while retaining `IndependentOperatorTuple`,
`opToCalibratedAffine`, `OpPhysicalComparison`, `opCompPhaseMap`, `opCompSymbolMap`,
`opCompDtgt`/`opCompDov`/`opCompD3`, `conjOpTuple`, and all Sections 3–4 H.2/H.3 definitions
unchanged.

Fixes all five structural defects identified in `D_h_1_independent_operator_v1` Section 2:
1. **Analyticity guards (`opModIsAnalytic`) & local conic sub-domain `(U, W)` module action laws**:
   guards `modAct`, `iso`/`isoInv`, `tauMod`, `FMod`, and `jMod` by `opModIsAnalytic d W v`
   (matching `h3ModIsAnalytic` / `g1ModIsAnalytic`) so `IsIndependentOperatorObjectV2` is genuinely
   non-empty and supports local action by `COp`, `TOp`, and `P`, as well as `T_g_1`/`T_g_2`/`T_h_3`
   Part (4b/4c) framed Hom uniqueness.
2. **Genuinely local `ℳ_0` straightening around each `pt0 ∈ O.modDom x i`**: replaces the global
   uniform `(rZ, rTheta)` tube over all of `O.modDom x i` with a local open preconnected
   neighborhood `V ∋ pt0.1` so arbitrary open charts and metric closed-star refinements around
   curved skies `Q_x` are supported.
3. **Sheaf-locality (`f1IsSheafLocalOpMap`)**: strengthens `O.phiOp`, `comp.kOp`, and `JOp` to
   satisfy `f1IsLocalOpMap V_src V_tgt` simultaneously on all conic open sub-pairs `(V_src, V_tgt)`
   mapped into each other, matching `T_f_8` Clause (7) and enabling composition on `OOp`/`Dtgt`/`Dov`/`Dsq`.
4. **Darboux contact chart normalization**: requires `O.alphaY i y w = p81ContactForm y w` on
   `O.UY i`, matching `f1ContactSymplect` and `opCompPhaseMap` (invariant under `conjOpTuple`).
5. **Transitive sky-covering germ equivalence (`OpNormalizedCompIsoV2`, `OpPhysicalHomEquivV2`) &
   open involutive square locus (`opRealDsqV2`)**: quantifies `OpNormalizedCompIsoV2` over a conic
   open sky-covering germ neighborhood `W_op i j ⊆ opCompDtgt c1 ∩ opCompDtgt c2` with patch-aligned
   module domains `opCompModDsrcV2`/`opCompModDtgtV2`/`opCompModDovV2`, and uses the open conic
   involutive interior `opRealDsqV2` in `IsOpRealStructureV2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### 1. Analyticity for `OpModSec` and Sheaf-Local Microdifferential Algebra Maps -/

/-- Convert a module domain `W ⊆ (ℂ × ℂ) × ℂ` to `H3ModPt = (Fin 2 → ℂ) × ℂ`. -/
def opModToH3Set (W : Set ((ℂ × ℂ) × ℂ)) : Set H3ModPt :=
  {qt | ((qt.1 0, qt.1 1), qt.2) ∈ W}

/-- Analyticity of a local module section `m : OpModSec` of order `≤ d` on a conic open domain
`W ⊆ (ℂ × ℂ) × ℂ`, matching `h3ModIsAnalytic` (`g1ModIsAnalytic`). -/
def opModIsAnalytic (d : ℤ) (W : Set ((ℂ × ℂ) × ℂ)) (m : OpModSec) : Prop :=
  opModInFiltration d W m ∧ h3ModIsAnalytic d (opModToH3Set W) (opModToH3Form d m)

/-- Sheaf-local filtered, adjoint-preserving microdifferential algebra morphism along a classical
phase-space map `Φ : F1PhasePt → F1PhasePt` from conic open `D_src` to conic open `D_tgt`:
`φ` satisfies `f1IsLocalOpMap V_src V_tgt φ (fun f q => f (Φ q))` simultaneously on every pair of
conic open subsets `V_src ⊆ D_src`, `V_tgt ⊆ D_tgt` with `Φ(V_tgt) ⊆ V_src`. -/
def f1IsSheafLocalOpMap (D_src D_tgt : Set F1PhasePt)
    (φ : F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt) : Prop :=
  ∀ (V_src V_tgt : Set F1PhasePt),
    IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
    Set.MapsTo Φ V_tgt V_src →
    f1IsLocalOpMap V_src V_tgt φ (fun f q => f (Φ q))

/-! ### 2. Compatible Conic Open Sub-Domains for Local Module Actions and Overlap Descent -/

/-- Compatibility of a conic open phase-space subset `U ⊆ O.UOp i` with a conic open module domain
`W ⊆ O.modDom x i` over sky parameter `x`: every `(q, t) ∈ W` lies in chart `i` of `O.Q x` and
its symplectization lift lies in `U`. -/
def OpModDomLiftsInto {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) : Prop :=
  IsOpen U ∧ f1IsConic U ∧ U ⊆ O.UOp i ∧
  IsOpen W ∧ (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) ∧ W ⊆ O.modDom x i ∧
  ∀ pt ∈ W, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i ∧
    f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ U

/-- Compatible conic open source/target module overlap domains `(W_src, W_tgt)` for `O.tauMod x i j`,
mapping `W_tgt ⊆ opModDomOv O x i j` into `W_src ⊆ opModDomOv O x j i` via `p1p1Coord`. -/
def OpModOvPair {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i j : ι)
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) : Prop :=
  IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) ∧
  W_src ⊆ opModDomOv O x j i ∧
  IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) ∧
  W_tgt ⊆ opModDomOv O x i j ∧
  ∀ pt ∈ W_tgt, (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ W_src

/-- Patch-aligned target module comparison domain `Dmod_tgt^V2 ⊆ opCompModDtgt`: target sky points
`(q', t')` whose `h.fInv`-preimage on `O1.Q 0` also lies in patch `O1.modPatch i` and in
`opCompModDsrc`. -/
def opCompModDtgtV2 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  {pt' ∈ opCompModDtgt O1 O2 h i j |
    ∃ q : ℂ × ℂ, (q, pt'.2) ∈ opCompModDsrc O1 O2 h i j ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 σ.1 σ.2 q) (O2.Q (h.base 0) τ.1 τ.2 pt'.1)}

/-- Patch-aligned source module comparison domain `Dmod_src^V2 ⊆ opCompModDsrc`: source sky points
`(q, t)` whose `h.f`-image on `O2.Q (h.base 0)` also lies in patch `O2.modPatch j` and in
`opCompModDtgt`. -/
def opCompModDsrcV2 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  {pt ∈ opCompModDsrc O1 O2 h i j |
    ∃ q' : ℂ × ℂ, (q', pt.2) ∈ opCompModDtgt O1 O2 h i j ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 σ.1 σ.2 pt.1) (O2.Q (h.base 0) τ.1 τ.2 q')}

/-- Patch-aligned pairwise overlap module comparison domain `Dmod_ov^V2 ⊆ opCompModDov`. -/
def opCompModDovV2 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i1 i2 : ι) (j1 j2 : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let τ1 := O2.modPatch j1
  let τ2 := O2.modPatch j2
  {pt' ∈ opCompModDov O1 O2 h i1 i2 j1 j2 |
    pt' ∈ opCompModDtgtV2 O1 O2 h i1 j1 ∧
    (p1p1Coord τ1 τ2 pt'.1, pt'.2) ∈ opCompModDtgtV2 O1 O2 h i2 j2}

/-- Compatible conic open source/target module domains `(W_src, W_tgt)` for a physical comparison
`h : O1 → O2` on chart pair `(i, j)`. -/
def OpCompModPair {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) : Prop :=
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) ∧
  W_src ⊆ opCompModDsrcV2 O1 O2 h i j ∧
  IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) ∧
  W_tgt ⊆ opCompModDtgtV2 O1 O2 h i j ∧
  ∀ pt' ∈ W_tgt, ∃ q : ℂ × ℂ, (q, pt'.2) ∈ W_src ∧
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 σ.1 σ.2 q) (O2.Q (h.base 0) τ.1 τ.2 pt'.1)

/-- Bijectively matched conic open source/target module domains `(W_src, W_tgt)` for a physical
comparison `h : O1 → O2` on chart pair `(i, j)`. -/
def OpCompModBiPair {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) : Prop :=
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  OpCompModPair O1 O2 h i j W_src W_tgt ∧
  ∀ pt ∈ W_src, ∃ q' : ℂ × ℂ, (q', pt.2) ∈ W_tgt ∧
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 σ.1 σ.2 pt.1) (O2.Q (h.base 0) τ.1 τ.2 q')

/-! ### 3. Corrected Locally Standard Module Family and Independent Operator Object (`𝔒_Λ`, v2) -/

/-- Corrected fiberwise locally standard order-zero simple module predicate at sky parameter
`x : MPt`: conic sky-covering `O.modDom x`, analytic local `ℰ`-module action `O.modAct x` on
every compatible conic open pair `(U, W)` (guarded by `opModIsAnalytic`), genuinely local
straightening around each `pt0 ∈ O.modDom x i` onto `ℳ_0` via a sheaf-local `straight`,
sheaf-local invertible analytic `phiOp`-semilinear descent `O.tauMod x` with exact `rootTrans`
symbol and triple associator law, and chart-indexed local sky half-form frame `O.skyFrame x`. -/
def OpIsLocallyStandardModuleAtV2 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) : Prop :=
  -- (1) Exact conic open sky-covering chart domains lifting into O.UOp.
  (∀ i, IsOpen (O.modDom x i) ∧
    (∀ pt ∈ O.modDom x i, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ O.modDom x i)) ∧
  (∀ (i : ι) (q : ℂ × ℂ) (t : ℂ),
    (q, t) ∈ O.modDom x i ↔
      t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i) ∧
  (∀ i, ∀ pt ∈ O.modDom x i,
    f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈
      O.UOp i) ∧
  (∀ (ab1 ab2 : Bool) (q : ℂ × ℂ),
    ∃ i : ι,
      let τ := O.modPatch i
      (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) i) ∧
  -- (2) Analytic local ℰ-module action O.modAct x i on every compatible conic open pair (U, W).
  (∀ i U W m d P1 P2 m1 m2,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
    opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
    f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
    opModEqOn W (O.modAct x i P1 m1) (O.modAct x i P2 m2)) ∧
  (∀ i U W m d P v,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m U P → opModIsAnalytic d W v →
    opModIsAnalytic (m + d) W (O.modAct x i P v)) ∧
  (∀ i U W d v,
    OpModDomLiftsInto O x i U W →
    opModIsAnalytic d W v →
    opModEqOn W (O.modAct x i f1ZOne v) v) ∧
  (∀ i U W m1 m2 d P Q v,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
    opModEqOn W (O.modAct x i (f1ZProd m1 m2 P Q) v) (O.modAct x i P (O.modAct x i Q v))) ∧
  (∀ i U W m d P1 P2 v,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
    opModEqOn W (O.modAct x i (f1ZAdd P1 P2) v)
      (opModAdd (O.modAct x i P1 v) (O.modAct x i P2 v))) ∧
  (∀ i U W m d (c : ℂ) P v,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m U P → opModIsAnalytic d W v →
    opModEqOn W (O.modAct x i (f1ZSmul c P) v) (opModSmul c (O.modAct x i P v))) ∧
  (∀ i U W m d P m1 m2,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
    opModEqOn W (O.modAct x i P (opModAdd m1 m2))
      (opModAdd (O.modAct x i P m1) (O.modAct x i P m2))) ∧
  (∀ i U W m d (c : ℂ) P v,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic m U P → opModIsAnalytic d W v →
    opModEqOn W (O.modAct x i P (opModSmul c v)) (opModSmul c (O.modAct x i P v))) ∧
  (∀ i U W P v,
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic 0 U P → f1FirstUnitClass U P → opModIsAnalytic 0 W v →
    ∀ pt ∈ W, opModPrincipal 0 (O.modAct x i P v) pt.1 pt.2 = opModPrincipal 0 v pt.1 pt.2) ∧
  -- (3) Genuinely local isomorphism to ℳ_0 around every point pt0 ∈ O.modDom x i.
  (∀ (i : ι) (pt0 : (ℂ × ℂ) × ℂ), pt0 ∈ O.modDom x i →
    ∃ (V : Set H3ModQ) (rZ rTheta : ℝ) (φ_st : F1PhasePt → F1PhasePt)
      (straight : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec),
      IsOpen V ∧ IsPreconnected V ∧ (![pt0.1.1, pt0.1.2] : H3ModQ) ∈ V ∧
      0 < rZ ∧ 0 < rTheta ∧
      (∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) ∧
      AnalyticOnNhd ℂ φ_st (h3Tube V rZ rTheta) ∧
      Set.MapsTo φ_st (h3Tube V rZ rTheta) (O.UOp i) ∧
      (∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
        φ_st (q.1, c • q.2) = ((φ_st q).1, c • (φ_st q).2)) ∧
      (∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (φ_st q).2 a * (fderiv ℂ φ_st q v).1 a =
          ∑ a : Fin 3, q.2 a * v.1 a) ∧
      (∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧
          φ_st q = f1ContactToPhase
            (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') ∧
      f1IsSheafLocalOpMap (O.UOp i) (h3Tube V rZ rTheta) straight φ_st ∧
      (∀ (V' : Set H3ModQ), IsOpen V' → V' ⊆ V →
        let W' : Set ((ℂ × ℂ) × ℂ) := {pt ∈ O.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'}
        (∀ d m1 m2, opModIsAnalytic d W' m1 → opModIsAnalytic d W' m2 →
          opModEqOn W' m1 m2 →
          opModEqOn W' (iso m1) (iso m2) ∧ opModEqOn W' (isoInv m1) (isoInv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W' m1 → opModIsAnalytic d W' m2 →
          opModEqOn W' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
          opModEqOn W' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W' v →
          opModEqOn W' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
          opModEqOn W' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
        (∀ d v, opModIsAnalytic d W' v →
          opModIsAnalytic d W' (iso v) ∧ opModIsAnalytic d W' (isoInv v)) ∧
        (∀ d v, opModIsAnalytic d W' v →
          opModEqOn W' (isoInv (iso v)) v ∧ opModEqOn W' (iso (isoInv v)) v) ∧
        (∀ (U' : Set F1PhasePt) (rZ' rTheta' : ℝ),
          0 < rZ' → rZ' ≤ rZ → 0 < rTheta' → rTheta' ≤ rTheta →
          IsOpen U' → f1IsConic U' → U' ⊆ O.UOp i →
          Set.MapsTo φ_st (h3Tube V' rZ' rTheta') U' →
          ∀ (m d : ℤ) P v, f1ZIsAnalytic m U' P → opModIsAnalytic d W' v →
            opModEqOn W' (iso (O.modAct x i P v))
              (opStdModAct m d (straight P) (iso v))))) ∧
  -- (4) Sheaf-local invertible analytic phiOp-semilinear module descent tauMod x.
  (∀ i j W_src W_tgt, OpModOvPair O x i j W_src W_tgt →
    (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
      opModEqOn W_src m1 m2 →
      opModEqOn W_tgt (O.tauMod x i j m1) (O.tauMod x i j m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
      opModEqOn W_tgt (O.tauMod x i j (opModAdd m1 m2))
        (opModAdd (O.tauMod x i j m1) (O.tauMod x i j m2))) ∧
    (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
      opModEqOn W_tgt (O.tauMod x i j (opModSmul c v)) (opModSmul c (O.tauMod x i j v))) ∧
    (∀ d v, opModIsAnalytic d W_src v →
      opModIsAnalytic d W_tgt (O.tauMod x i j v))) ∧
  (∀ i j, ∃ inv : OpModSec → OpModSec,
    ∀ W_src W_tgt, OpModOvPair O x i j W_src W_tgt → OpModOvPair O x j i W_tgt W_src →
      (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
        opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
        opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
        opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
      (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (O.tauMod x i j v)) v) ∧
      (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (O.tauMod x i j (inv v)) v)) ∧
  (∀ i j U_src U_tgt W_src W_tgt,
    OpModOvPair O x i j W_src W_tgt →
    OpModDomLiftsInto O x j U_src W_src →
    OpModDomLiftsInto O x i U_tgt W_tgt →
    U_tgt ⊆ O.OOp i j →
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) U_tgt U_src →
    ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
      opModEqOn W_tgt
        (O.tauMod x i j (O.modAct x j P v))
        (O.modAct x i (O.phiOp i j P) (O.tauMod x i j v))) ∧
  (∀ i W d v, OpModOvPair O x i i W W → opModIsAnalytic d W v →
    opModEqOn W (O.tauMod x i i v) v) ∧
  (∀ i j k W_k W_3,
    IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_k) →
    W_k ⊆ opModDomOv O x k j ∩ opModDomOv O x k i →
    IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_3) →
    W_3 ⊆ opModDom3 O x i j k →
    (∀ pt ∈ W_3, (p1p1Coord (O.modPatch i) (O.modPatch k) pt.1, pt.2) ∈ W_k) →
    ∀ d v, opModIsAnalytic d W_k v →
      opModEqOn W_3
        (O.tauMod x i j (O.tauMod x j k v))
        (O.modAct x i (O.COp i j k) (O.tauMod x i k v))) ∧
  (∀ i j (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O x i j →
    opModPrincipal 0 (O.tauMod x i j opModGen0) q t =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 q) ∧
  -- (5) Chart-indexed local sky half-form frame `skyFrame x : 𝓛⁻¹|_{Q_x} ≃ R_x`.
  (∀ i, ∀ pt ∈ O.modDom x i, AnalyticAt ℂ (O.skyFrame x i) pt.1 ∧ O.skyFrame x i pt.1 ≠ 0) ∧
  (∀ i j, ∀ pt ∈ opModDomOv O x i j,
    let σ := O.modPatch i
    let τ := O.modPatch j
    O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 =
      O.rootTrans i j x σ.1 σ.2 pt.1 * O.skyFrame x j (p1p1Coord σ τ pt.1))

/-- Corrected locally standard order-zero simple module family predicate over `W ∈ 𝓝 (0 : MPt)`
using `OpIsLocallyStandardModuleAtV2`. -/
def OpIsLocallyStandardModuleV2 {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧
    (∀ x ∈ W, OpIsLocallyStandardModuleAtV2 O x) ∧
    (∀ i, ∀ x ∈ W, ∀ pt ∈ O.modDom x i,
      AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
    (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
      O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
      (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
      O.totalCanonCocycle i j x ab1 ab2 p =
        O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
    (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
      O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
    (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
      O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
      O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
        O.rootSquareId i k x ab1 ab2 p) ∧
    (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ W →
      (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
      AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
      O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
      O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
    (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) W ∧
      ∀ x ∈ W, O.baseCanonFactor i j x ≠ 0) ∧
    (∀ i, ∀ x ∈ W, O.baseCanonFactor i i x = 1) ∧
    (∀ i j k, ∀ x ∈ W,
      O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
    (∀ x ∈ W, f1IsConeLocalSystem (O.coneLocSys x)) ∧
    (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
      AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) W) ∧
    AnalyticOnNhd ℂ O.coneFrame W ∧
    (∀ x ∈ W, O.coneFrame x ≠ 0) ∧
    (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
      (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) W) ∧
      ∀ x ∈ W, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x)

/-- Corrected independent admission predicate for an operator object `O` of `𝔒_Λ` (Definition H.1,
v2): fixes all five Section 2 defects (analyticity guards, genuinely local straightening,
sheaf-local `O.phiOp` + symmetric overlap maps, Darboux contact form `p81ContactForm`, and
sheaf-local triple conjugation), with zero metric, rank-6 tractor, Einstein-equation, or
dual-twistor inputs. -/
def IsIndependentOperatorObjectV2 {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι) : Prop :=
  f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    (opClassicalSymbolMap O.phiY O.cY) ∧
  -- Sheaf-locality of overlap morphisms and sheaf-local triple associator conjugation.
  (∀ i j,
    f1IsSheafLocalOpMap (O.UOp j) (O.OOp i j) (O.phiOp i j)
      (f1ContactSymplect (O.phiY i j) (O.cY i j))) ∧
  (∀ i j k V_k V_i,
    IsOpen V_k → f1IsConic V_k → V_k ⊆ O.UOp k →
    IsOpen V_i → f1IsConic V_i → V_i ⊆ O.O3Op i j k →
    Set.MapsTo (f1ContactSymplect (O.phiY i k) (O.cY i k)) V_i V_k →
    ∀ m P, f1ZIsAnalytic m V_k P →
      f1ZEqOn V_i (O.phiOp i j (O.phiOp j k P))
        (f1ZProd m 0 (f1ZProd 0 m (O.COp i j k) (O.phiOp i k P)) (f1ZAdjoint 0 (O.COp i j k)))) ∧
  -- Exact Darboux contact form normalization matching f1ContactSymplect and opCompPhaseMap.
  (∀ i, ∀ y ∈ O.UY i, ∀ w : Fin 5 → ℂ, O.alphaY i y w = p81ContactForm y w) ∧
  -- Conic chart / symmetric overlap / triple / quadruple phase-space compatibility.
  (∀ i, O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i)) ∧
  (∀ i j, Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i)) ∧
  (∀ i j k,
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O3Op i j k) (O.OOp j k)) ∧
  (∀ i j k l,
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O4Op i j k l) (O.O3Op j k l)) ∧
  -- Phase-space sky coverage of the symplectization lift of O.Q x near 0.
  (∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
    (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
    (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
    (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
  -- Intrinsic 𝒰₁-torsor cocycle linked directly to phiOp and affine shift u1Shift.
  (∀ i j,
    f1ZIsAnalytic 0 (O.OOp i j) (O.u1Torsor i j) ∧
    f1FirstUnitClass (O.OOp i j) (O.u1Torsor i j) ∧
    ∀ q ∈ O.OOp i j,
      f1UnitLog (O.u1Torsor i j) q =
        O.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift i j (f1PhaseToContact q)) ∧
  (∀ i, f1ModFNeg2 (O.OOp i i) (O.u1Torsor i i) f1ZOne) ∧
  (∀ i j k,
    f1ModFNeg2 (O.O3Op i j k) (O.u1Torsor i k)
      (f1ZProd 0 0 (O.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j))) ∧
  IsCalibratedAffineObject Lam (opToCalibratedAffine O) ∧
  OpIsLocallyStandardModuleV2 O ∧
  OpHasSymbolAndRootMargins O

/-- Corrected bounded holomorphic family of independently admitted operator objects (`v2`),
replacing `IsIndependentOperatorObject` with `IsIndependentOperatorObjectV2`. -/
def IsOpBoundedFamilyV2 {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C)
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) : Prop :=
  let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  IsConditionedFiniteDiagram a Tin D ∧
  (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
    IsIndependentOperatorObjectV2 (a.label p) (O p eps)) ∧
  (∃ (chartVert : ι → V) (overlapEdge : ι → ι → Option E)
      (multUnit : ι → ι → Option U) (frameUnit : U),
      (∀ i, (D.parent (chartVert i)).Nonempty ∧
        ∃ hdim : D.dim (chartVert i) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            ∀ y : Fin (D.dim (chartVert i)) → ℂ, y ∈ D.parent (chartVert i) →
              (fun r : Fin 5 => y (r.cast hdim.symm)) ∈ (O p eps).UY i) ∧
      (∀ i j,
        (∃ p ∈ a.base, ∃ eps ∈ Metric.ball (0 : ℂ) Tin, ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasInChart (O p eps).OY ((O p eps).Q 0 ab1 ab2 z) i ∧
          AtlasInChart (O p eps).OY ((O p eps).Q 0 ab1 ab2 z) j) →
        (overlapEdge i j).isSome ∧ (multUnit i j).isSome) ∧
      (∀ i j e, overlapEdge i j = some e →
        (D.parent (D.src e)).Nonempty ∧ (D.parent (D.tgt e)).Nonempty ∧
        ∃ hsrc : D.dim (D.src e) = 5, ∃ htgt : D.dim (D.tgt e) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            (∀ y : Fin (D.dim (D.src e)) → ℂ, y ∈ D.parent (D.src e) →
              (fun r : Fin 5 => y (r.cast hsrc.symm)) ∈ (O p eps).OY i j ∧
              (fun r : Fin 5 => D.edgeMap e p eps y (r.cast htgt.symm)) =
                (O p eps).phiY i j (fun r : Fin 5 => y (r.cast hsrc.symm))) ∧
            (∀ w : Fin (D.dim (D.tgt e)) → ℂ, w ∈ D.parent (D.tgt e) →
              (fun r : Fin 5 => w (r.cast htgt.symm)) ∈ (O p eps).OY j i)) ∧
      (∀ i j u, multUnit i j = some u →
        D.unitKind u = .contactMultiplier ∧ (D.parent (D.unitVertex u)).Nonempty ∧
        ∃ hdim : D.dim (D.unitVertex u) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            ∀ y : Fin (D.dim (D.unitVertex u)) → ℂ, y ∈ D.parent (D.unitVertex u) →
              (fun r : Fin 5 => y (r.cast hdim.symm)) ∈ (O p eps).OY i j ∧
              D.unitVal u p eps y = (O p eps).cY i j (fun r : Fin 5 => y (r.cast hdim.symm))) ∧
      D.unitKind frameUnit = .frameCoefficient ∧
      (D.parent (D.unitVertex frameUnit)).Nonempty ∧
      (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
        ∀ z ∈ D.parent (D.unitVertex frameUnit), D.unitVal frameUnit p eps z = (O p eps).coneFrame 0)) ∧
  (∀ i j (U_com : Set F1PhasePt), IsOpen U_com → f1IsConic U_com →
    (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin, U_com ⊆ (O p eps).OOp i j) →
    (∀ c : Fin 3,
      h2FamilyIsAnalytic 0 Ω U_com (fun z => (O z.1 z.2).phiOp i j (f1ZCoordY c))) ∧
    (∀ c : Fin 3,
      h2FamilyIsAnalytic 1 Ω U_com (fun z => (O z.1 z.2).phiOp i j (f1ZCoordP c)))) ∧
  (∀ i j, ∀ K : Set F1PhasePt, IsCompact K →
    (∀ p ∈ a.retained, ∀ eps ∈ Metric.closedBall (0 : ℂ) 1, K ⊆ (O p eps).OOp i j) →
    ∃ M A : ℝ,
      (∀ c : Fin 3,
        f1DropHasUniformGevrey (a.retained ×ˢ Metric.closedBall (0 : ℂ) 1) K
          (fun z => f1ToDrop 0 ((O z.1 z.2).phiOp i j (f1ZCoordY c))) M A) ∧
      (∀ c : Fin 3,
        f1DropHasUniformGevrey (a.retained ×ˢ Metric.closedBall (0 : ℂ) 1) K
          (fun z => f1ToDrop 1 ((O z.1 z.2).phiOp i j (f1ZCoordP c))) M A)) ∧
  ∃ W ∈ 𝓝 (0 : MPt), ∃ rLo rHi fLo fHi mInc : ℝ,
    0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧ 0 < mInc ∧
    (∀ p ∈ a.retained, ∀ eps ∈ Metric.closedBall (0 : ℂ) 1,
      (∀ x ∈ W, fLo ≤ ‖(O p eps).coneFrame x‖ ∧ ‖(O p eps).coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) i →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) j →
        rLo ≤ ‖(O p eps).rootTrans i j x ab1 ab2 w‖ ∧
        ‖(O p eps).rootTrans i j x ab1 ab2 w‖ ≤ rHi) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) i →
        ∀ (v : MPt) (dw : ℂ × ℂ), ‖(v, dw)‖ = 1 →
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            atlasCoord (O p eps).phiY ((O p eps).Q y.1 ab1 ab2 y.2) i) (x, w) (v, dw) = 0 →
          mInc ≤ ‖fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            (O p eps).tau y.1 ab1 ab2 y.2 i) (x, w) (v, dw)‖))

/-- Corrected finite-refinement restriction equivalence between operator presentations `O` and
`O'` via `ref : κ → ι` (`[Fintype κ]`), with analyticity guards on `phiOp`, `modAct`, and
`tauMod`. -/
def IsOpFiniteRefinementV2 {ι κ : Type} [Fintype κ]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple κ) (ref : κ → ι) : Prop :=
  (∀ a, O'.modPatch a = O.modPatch (ref a) ∧
    O'.UY a ⊆ O.UY (ref a) ∧ O'.UOp a ⊆ O.UOp (ref a)) ∧
  (∀ a b, O'.OY a b ⊆ O.OY (ref a) (ref b) ∧ O'.OOp a b ⊆ O.OOp (ref a) (ref b)) ∧
  (∀ a b c, O'.O3Op a b c ⊆ O.O3Op (ref a) (ref b) (ref c)) ∧
  (∀ a b c d, O'.O4Op a b c d ⊆ O.O4Op (ref a) (ref b) (ref c) (ref d)) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧
      AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
    (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
      AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
      O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a))) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
      f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
    (∀ a b : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
      AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
      f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b)) ∧
  (∀ a b, ∀ y ∈ O'.OY a b,
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧
    O'.cY a b y = O.cY (ref a) (ref b) y ∧
    O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y) ∧
  (∀ a, ∀ y ∈ O'.UY a, O'.alphaY a y = O.alphaY (ref a) y) ∧
  (∀ a b, f1ZEqOn (O'.OOp a b) (O'.u1Torsor a b) (O.u1Torsor (ref a) (ref b))) ∧
  (∀ a b V_src V_tgt m P,
    IsOpen V_src → f1IsConic V_src → V_src ⊆ O'.UOp b →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ O'.OOp a b →
    Set.MapsTo (f1ContactSymplect (O'.phiY a b) (O'.cY a b)) V_tgt V_src →
    f1ZIsAnalytic m V_src P →
    f1ZEqOn V_tgt (O'.phiOp a b P) (O.phiOp (ref a) (ref b) P)) ∧
  (∀ a b c, f1ZEqOn (O'.O3Op a b c) (O'.COp a b c) (O.COp (ref a) (ref b) (ref c))) ∧
  (∀ᶠ x in 𝓝 (0 : MPt),
    (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
    (∀ a U W m d P v, OpModDomLiftsInto O' x a U W →
      f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
    (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt →
      opModIsAnalytic d W_src v →
      opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
    (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q)) ∧
  (∀ a b x ab1 ab2 p, O'.rootTrans a b x ab1 ab2 p = O.rootTrans (ref a) (ref b) x ab1 ab2 p) ∧
  (∀ a b x ab1 ab2 p,
    O'.rootSquareId a b x ab1 ab2 p = O.rootSquareId (ref a) (ref b) x ab1 ab2 p) ∧
  (∀ a b x, O'.baseCanonFactor a b x = O.baseCanonFactor (ref a) (ref b) x) ∧
  (∀ a b x ab1 ab2 p,
    O'.totalCanonCocycle a b x ab1 ab2 p = O.totalCanonCocycle (ref a) (ref b) x ab1 ab2 p) ∧
  O'.e0 = O.e0 ∧ O'.beta0 = O.beta0 ∧
  O'.coneLocSys = O.coneLocSys ∧ O'.coneFrame = O.coneFrame

/-! ### 4. Corrected Physical Comparisons, Transitive Germ Equivalence, and Reality (`v2`) -/

/-- Corrected physical operator comparison predicate (`v2`): sheaf-local `kOp`, sheaf-local overlap
descent `(TOp, phiOp)`, associator descent `(TOp, COp)`, sheaf-local invertible analytic
`kOp`-semilinear `FMod` on patch-aligned domains `opCompModDsrcV2`/`opCompModDtgtV2`/`opCompModDovV2`,
and universal cone/sky half-form framing. -/
def IsOpPhysicalComparisonV2 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (comp : OpPhysicalComparison ι κ) : Prop :=
  let x2 : MPt := comp.affHom.base 0
  IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
    rho2 E2 phi2 psi2 comp.affHom comp.spin ∧
  OpIsLocallyStandardModuleAtV2 O2 x2 ∧
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
    AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
    atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ comp.affHom.Vsrc i) ∧
  (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
    AtlasInChart O2.OY (O2.Q x2 ab1' ab2' z') j →
    atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j ∈ comp.affHom.Vtgt j ∧
    ∀ t' : ℂ, t' ≠ 0 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j) t' ∈ O2.UOp j) ∧
  -- (1) Sheaf-local algebra comparison maps kOp i j.
  (∀ i j,
    f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 comp.affHom i j)
      (comp.kOp i j) (opCompPhaseMap O1 comp.affHom i j)) ∧
  -- (2) Normalized unitary TOp and sheaf-local pairwise overlap descent.
  (∀ i1 i2 j1 j2,
    let Dov := opCompDov O1 O2 comp.affHom i1 i2 j1 j2
    f1ZIsAnalytic 0 Dov (comp.TOp i1 i2 j1 j2) ∧
    f1FirstUnitClass Dov (comp.TOp i1 i2 j1 j2) ∧
    f1ZEqOn Dov
      (f1ZProd 0 0 (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2)) (comp.TOp i1 i2 j1 j2)) f1ZOne ∧
    f1ZEqOn Dov
      (f1ZProd 0 0 (comp.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2))) f1ZOne ∧
    ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
      Set.MapsTo (fun q =>
        opCompPhaseMap O1 comp.affHom i2 j2
          (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
      ∀ m P, f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt
          (comp.kOp i1 j1 (O1.phiOp i1 i2 P))
          (f1ZProd m 0
            (f1ZProd 0 m (comp.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (comp.kOp i2 j2 P)))
            (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2)))) ∧
  -- (3) Triple overlap associator descent retaining both COp^s and COp^t.
  (∀ i1 i2 i3 j1 j2 j3,
    let D3 := opCompD3 O1 O2 comp.affHom i1 i2 i3 j1 j2 j3
    f1ZEqOn D3
      (f1ZProd 0 0
        (f1ZProd 0 0 (comp.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (comp.TOp i2 i3 j2 j3)))
        (O2.COp j1 j2 j3))
      (f1ZProd 0 0 (comp.kOp i1 j1 (O1.COp i1 i2 i3)) (comp.TOp i1 i3 j1 j3))) ∧
  -- (4) Sheaf-local invertible analytic kOp-semilinear module isomorphisms FMod i j.
  (∀ i j,
    (∀ W_src W_tgt, OpCompModPair O1 O2 comp.affHom i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 →
        opModEqOn W_tgt (comp.FMod i j m1) (comp.FMod i j m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (comp.FMod i j (opModAdd m1 m2))
          (opModAdd (comp.FMod i j m1) (comp.FMod i j m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (comp.FMod i j (opModSmul c v)) (opModSmul c (comp.FMod i j v))) ∧
      (∀ d v, opModIsAnalytic d W_src v →
        opModIsAnalytic d W_tgt (comp.FMod i j v))) ∧
    (∃ inv : OpModSec → OpModSec,
      ∀ W_src W_tgt, OpCompModBiPair O1 O2 comp.affHom i j W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
          opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (comp.FMod i j v)) v) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (comp.FMod i j (inv v)) v)) ∧
    (∀ U_src U_tgt W_src W_tgt,
      OpCompModPair O1 O2 comp.affHom i j W_src W_tgt →
      OpModDomLiftsInto O1 0 i U_src W_src →
      OpModDomLiftsInto O2 x2 j U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt O1 O2 comp.affHom i j →
      Set.MapsTo (opCompPhaseMap O1 comp.affHom i j) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt
          (comp.FMod i j (O1.modAct 0 i P v))
          (O2.modAct x2 j (comp.kOp i j P) (comp.FMod i j v)))) ∧
  -- (5) Module overlap descent F_i τ^s_{ij} = T_{ij} τ^t_{ij} F_j on analytic sections.
  (∀ i1 i2 j1 j2 W_src W_ov,
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 O1 O2 comp.affHom i2 j2 ∩ opModDomOv O1 0 i2 i1 →
    IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
    W_ov ⊆ opCompModDovV2 O1 O2 comp.affHom i1 i2 j1 j2 →
    (∀ pt' ∈ W_ov,
      ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f
          (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
          (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
        (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
    ∀ d v, opModIsAnalytic d W_src v →
      opModEqOn W_ov
        (comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v))
        (O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v)))) ∧
  -- (6) Universal whole-parameter cone/sky half-form framing.
  (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
    (∀ᶠ x in 𝓝 (0 : MPt),
      O1.coneFrame x ≠ 0 ∧ O2.coneFrame (comp.affHom.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O2.coneLocSys (comp.affHom.base x)) (O1.coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x =
        O2.coneFrame (comp.affHom.base x)) ∧
    (∃ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ),
      let σ := O1.modPatch i
      let τ := O2.modPatch j
      let p := O1.Q 0 σ.1 σ.2 q0
      let p' := O2.Q x2 τ.1 τ.2 q0'
      AtlasInChart O1.OY p i ∧
      atlasCoord O1.phiY p i ∈ comp.affHom.Vsrc i ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f p p' ∧
      (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 comp.affHom i j) ∧
    (∀ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ),
      let σ := O1.modPatch i
      let τ := O2.modPatch j
      let p := O1.Q 0 σ.1 σ.2 q0
      let p' := O2.Q x2 τ.1 τ.2 q0'
      AtlasInChart O1.OY p i →
      atlasCoord O1.phiY p i ∈ comp.affHom.Vsrc i →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f p p' →
      (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 comp.affHom i j →
      opModPrincipal 0
        (comp.FMod i j (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0)) q0' 1 =
        (comp.affHom.unit i j (atlasCoord O1.phiY p i))⁻¹ *
          ((hF 0 ((false, false), false) f1CalibratedConePt * O1.coneFrame 0) *
            O2.skyFrame x2 j q0')))

/-- Corrected normalized comparison isomorphism `P` between two physical operator comparisons
`c1, c2` over the same physical affine germ and full spin label (`v2`): quantified over a conic
open sky-covering germ neighborhood `W_op i j ⊆ opCompDtgt c1 ∩ opCompDtgt c2` with analyticity
guards on `kOp` and `FMod`, yielding a genuine transitive equivalence relation matching
`CalibratedAffinePhysicalArrowGermEq`. -/
def OpNormalizedCompIsoV2 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (c1 c2 : OpPhysicalComparison ι κ) (P : ι → κ → F1ZSym) : Prop :=
  CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
    (c1.affHom, c1.spin) (c2.affHom, c2.spin) ∧
  ∃ W_op : ι → κ → Set F1PhasePt,
    (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧
      W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
      ∀ q ∈ W_op i j, opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q) ∧
    (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
      t' ≠ 0 →
      let p := O1.Q 0 ab1 ab2 z
      let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
      AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
      atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
      atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
      atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
      atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
      f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_op i j) ∧
    (∀ i j,
      let Dtgt := W_op i j
      let W_mod_tgt : Set ((ℂ × ℂ) × ℂ) :=
        {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
          f1ContactToPhase (atlasCoord O2.phiY
            (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j) pt'.2 ∈ Dtgt}
      f1ZIsAnalytic 0 Dtgt (P i j) ∧
      f1FirstUnitClass Dtgt (P i j) ∧
      f1ZEqOn Dtgt (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne ∧
      f1ZEqOn Dtgt (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dtgt →
        Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
        Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (c2.kOp i j A)
            (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j)))) ∧
      (∀ (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
        OpCompModPair O1 O2 c1.affHom i j W_src W_tgt →
        OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
        W_tgt ⊆ W_mod_tgt →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (c2.FMod i j v)
            (O2.modAct (c1.affHom.base 0) j (P i j) (c1.FMod i j v)))) ∧
    (∀ i1 i2 j1 j2,
      let W_ov : Set F1PhasePt :=
        {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 |
          q ∈ W_op i1 j1 ∧
          f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
      f1ZEqOn W_ov
        (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
        (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)))

/-- Corrected equivalence relation on physical operator comparisons in `𝔒_Λ` (`v2`). -/
def OpPhysicalHomEquivV2 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (c1 c2 : OpPhysicalComparison ι κ) : Prop :=
  ∃ P : ι → κ → F1ZSym, OpNormalizedCompIsoV2 O1 O2 c1 c2 P

/-- Open conic involutive square locus `Dsq^V2 i` for a real structure `(J_aff, chartSwap)` on `O`:
the topological interior of the locus where `J_rev` composes with its conjugate back to the
identity on phase space. -/
def opRealDsqV2 {ι : Type} (O : IndependentOperatorTuple ι)
    (J_aff : CalibratedAffineHom ι ι) (chartSwap : ι → ι) (i : ι) : Set F1PhasePt :=
  let Obar := conjOpTuple O
  let J_rev := conjCalibratedAffineHom J_aff
  let Dtgt : ι → Set F1PhasePt := fun k => opCompDtgt Obar O J_rev k (chartSwap k)
  interior
    {q ∈ opCompDtgt Obar O J_rev (chartSwap i) i |
      let q1 := opCompPhaseMap Obar J_rev (chartSwap i) i q
      q1 ∈ f1ConjPhaseSet (Dtgt i) ∧
      opCompPhaseMap Obar J_rev i (chartSwap i) (conjVec q1.1, conjVec q1.2) =
        (conjVec q.1, conjVec q.2)}

/-- Open conic involutive module square locus `DmodSq^V2 i` over `opRealDsqV2`. -/
def opRealDmodSqV2 {ι : Type} (O : IndependentOperatorTuple ι)
    (J_aff : CalibratedAffineHom ι ι) (chartSwap : ι → ι) (i : ι) : Set ((ℂ × ℂ) × ℂ) :=
  let Obar := conjOpTuple O
  let J_rev := conjCalibratedAffineHom J_aff
  let σ := O.modPatch i
  {pt ∈ opCompModDtgtV2 Obar O J_rev (chartSwap i) i |
    let p := O.Q 0 σ.1 σ.2 pt.1
    AtlasInChart O.OY p i ∧
    (conjAngular pt.1, star pt.2) ∈ opCompModDsrcV2 Obar O J_rev i (chartSwap i) ∧
    f1ContactToPhase (atlasCoord O.phiY p i) pt.2 ∈ opRealDsqV2 O J_aff chartSwap i}

/-- Corrected real structure predicate `(J_aff, chartSwap, JOp, TOp, ZOp, jMod)` on an independent
operator object `O` (`v2`): sheaf-local `JOp`, open conic involutive square locus `opRealDsqV2`,
analyticity-guarded sheaf-local invertible `jMod` on patch-aligned domains, overlap descent,
exact square identities `J_{cU} J̄_U = Ad(Z_U)`, `J_U(Z̄_U) = Z_{cU}`, `j_{cU} j̄_U = Z_U ⋅ (-)`,
and universal real framing. -/
def IsOpRealStructureV2 {ι : Type} (O : IndependentOperatorTuple ι)
    (J_aff : CalibratedAffineHom ι ι)
    (chartSwap : ι → ι)
    (JOp : ι → F1ZSym → F1ZSym)
    (TOp : ι → ι → F1ZSym)
    (ZOp : ι → F1ZSym)
    (jMod : ι → OpModSec → OpModSec) : Prop :=
  let Obar := conjOpTuple O
  let J_rev := conjCalibratedAffineHom J_aff
  let Dtgt : ι → Set F1PhasePt := fun i => opCompDtgt Obar O J_rev i (chartSwap i)
  let Dsq : ι → Set F1PhasePt := fun i => opRealDsqV2 O J_aff chartSwap i
  let DmodSq : ι → Set ((ℂ × ℂ) × ℂ) := fun i => opRealDmodSqV2 O J_aff chartSwap i
  IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff ∧
  (∀ i, chartSwap (chartSwap i) = i) ∧
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
    AtlasInChart Obar.OY (Obar.Q 0 ab1 ab2 z) i →
    atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev.Vsrc i) ∧
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : ι),
    AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j →
    atlasCoord O.phiY (O.Q 0 ab1 ab2 z) j ∈ J_rev.Vtgt j) ∧
  -- (1) Sheaf-local JOp and normalized unitary square associator ZOp on opRealDsqV2.
  (∀ i,
    f1IsSheafLocalOpMap (Obar.UOp i) (Dtgt i) (JOp i)
      (opCompPhaseMap Obar J_rev i (chartSwap i)) ∧
    f1ZIsAnalytic 0 (Dsq i) (ZOp i) ∧
    f1FirstUnitClass (Dsq i) (ZOp i) ∧
    f1ZEqOn (Dsq i) (f1ZProd 0 0 (f1ZAdjoint 0 (ZOp i)) (ZOp i)) f1ZOne ∧
    f1ZEqOn (Dsq i) (f1ZProd 0 0 (ZOp i) (f1ZAdjoint 0 (ZOp i))) f1ZOne ∧
    (∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq i →
      V_tgt ⊆ V_src →
      ∀ m P, f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt
          (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P))))
          (f1ZProd m 0 (f1ZProd 0 m (ZOp i) P) (f1ZAdjoint 0 (ZOp i)))) ∧
    f1ZEqOn (Dsq (chartSwap i)) (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i))) ∧
  -- (2) Sheaf-local overlap descent relating (JOp, phiOp, TOp, COp).
  (∀ i j,
    let Dov := opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)
    f1ZIsAnalytic 0 Dov (TOp i j) ∧
    f1FirstUnitClass Dov (TOp i j) ∧
    f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i j)) (TOp i j)) f1ZOne ∧
    f1ZEqOn Dov (f1ZProd 0 0 (TOp i j) (f1ZAdjoint 0 (TOp i j))) f1ZOne ∧
    ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ Obar.UOp j →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
      Set.MapsTo (fun q =>
        opCompPhaseMap Obar J_rev j (chartSwap j)
          (f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j))
            (O.cY (chartSwap i) (chartSwap j)) q)) V_tgt V_src →
      ∀ m P, f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt
          (JOp i (Obar.phiOp i j P))
          (f1ZProd m 0
            (f1ZProd 0 m (TOp i j) (O.phiOp (chartSwap i) (chartSwap j) (JOp j P)))
            (f1ZAdjoint 0 (TOp i j)))) ∧
  (∀ i j k,
    let D3 := opCompD3 Obar O J_rev i j k (chartSwap i) (chartSwap j) (chartSwap k)
    f1ZEqOn D3
      (f1ZProd 0 0
        (f1ZProd 0 0 (TOp i j) (O.phiOp (chartSwap i) (chartSwap j) (TOp j k)))
        (O.COp (chartSwap i) (chartSwap j) (chartSwap k)))
      (f1ZProd 0 0 (JOp i (Obar.COp i j k)) (TOp i k))) ∧
  -- (3) Sheaf-local invertible analytic framed module real structure jMod.
  (∀ i,
    (∀ W_src W_tgt, OpCompModPair Obar O J_rev i (chartSwap i) W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod i m1) (jMod i m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (jMod i (opModAdd m1 m2)) (opModAdd (jMod i m1) (jMod i m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (jMod i (opModSmul c v)) (opModSmul c (jMod i v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod i v))) ∧
    (∃ inv : OpModSec → OpModSec,
      ∀ W_src W_tgt, OpCompModBiPair Obar O J_rev i (chartSwap i) W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
          opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (jMod i v)) v) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (jMod i (inv v)) v)) ∧
    (∀ U_src U_tgt W_src W_tgt,
      OpCompModPair Obar O J_rev i (chartSwap i) W_src W_tgt →
      OpModDomLiftsInto Obar 0 i U_src W_src →
      OpModDomLiftsInto O 0 (chartSwap i) U_tgt W_tgt →
      U_tgt ⊆ Dtgt i →
      Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt
          (jMod i (Obar.modAct 0 i P v))
          (O.modAct 0 (chartSwap i) (JOp i P) (jMod i v))) ∧
    (∀ W_sq,
      IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
      W_sq ⊆ DmodSq i →
      ∀ d v, opModIsAnalytic d W_sq v →
        opModEqOn W_sq
          (jMod (chartSwap i) (opModSecConj (jMod i (opModSecConj v))))
          (O.modAct 0 i (ZOp i) v))) ∧
  -- (4) Module overlap descent j_i τ̄_{ij} = T_{ij} τ_{c(i)c(j)} j_j.
  (∀ i j W_src W_ov,
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 Obar O J_rev j (chartSwap j) ∩ opModDomOv Obar 0 j i →
    IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
    W_ov ⊆ opCompModDovV2 Obar O J_rev i j (chartSwap i) (chartSwap j) →
    (∀ pt' ∈ W_ov,
      ∀ q1 : ℂ × ℂ,
        AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f
          (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q1)
          (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt'.1) →
        (p1p1Coord (Obar.modPatch i) (Obar.modPatch j) q1, pt'.2) ∈ W_src) →
    ∀ d v, opModIsAnalytic d W_src v →
      opModEqOn W_ov
        (jMod i (Obar.tauMod 0 i j v))
        (O.modAct 0 (chartSwap i) (TOp i j) (O.tauMod 0 (chartSwap i) (chartSwap j) (jMod j v)))) ∧
  -- (5) Universal real framing across all charts.
  (∃ (i : ι) (q q' : ℂ × ℂ),
    let σbar := Obar.modPatch i
    let σ' := O.modPatch (chartSwap i)
    let p := Obar.Q 0 σbar.1 σbar.2 q
    let p' := O.Q 0 σ'.1 σ'.2 q'
    AtlasInChart Obar.OY p i ∧
    atlasCoord Obar.phiY p i ∈ J_rev.Vsrc i ∧
    AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f p p' ∧
    (q', (1 : ℂ)) ∈ opCompModDtgtV2 Obar O J_rev i (chartSwap i)) ∧
  (∀ (i : ι) (q q' : ℂ × ℂ),
    let σbar := Obar.modPatch i
    let σ' := O.modPatch (chartSwap i)
    let p := Obar.Q 0 σbar.1 σbar.2 q
    let p' := O.Q 0 σ'.1 σ'.2 q'
    AtlasInChart Obar.OY p i →
    atlasCoord Obar.phiY p i ∈ J_rev.Vsrc i →
    AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f p p' →
    (q', (1 : ℂ)) ∈ opCompModDtgtV2 Obar O J_rev i (chartSwap i) →
    opModPrincipal 0
      (jMod i (opModSmul (Obar.coneFrame 0 * Obar.skyFrame 0 i q) opModGen0)) q' 1 =
      (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY p i))⁻¹ *
        (O.coneFrame 0 * O.skyFrame 0 (chartSwap i) q'))

end ProjectiveTwistorEinsteinGerms.Cards

end
