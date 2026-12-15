module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1

/-!
# Appendix H.4 Pure Definition: Rooted Operator Real Structure (`D_h_4_rooted_real_structure_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) providing the
paper-faithful rooted real-structure predicates matching manuscript Theorem G.5 (L4508–4535),
Definition H.1, Theorem H.4 (L4760), and §9.10 S4c:

1. `IsRootedOpRealStructureV1`: clean rooted counterpart of `IsOpRealStructureV2`, retaining
   clauses (0)–(4) verbatim (calibrated affine reality involution `J_aff`, involutive chart pairing
   `chartSwap`, operator real square `J_{c(i)} ∘ conj ∘ J_i ∘ conj = Ad(Z_i)`, coherence
   `J_i(Z̄_i) = Z_{c(i)}`, overlap descent `TOp`, triple associator descent, all-degree module real
   square `j_{c(i)} ∘ conj ∘ j_i ∘ conj = Z_i · (-)`, and module overlap descent), adding explicit
   sky-covering non-vacuity of `opRealDsqV2`, and replacing Clause (5) (raw `opModGen0`) by the
   whole-parameter cone local-system isomorphism and sky-covering rooted slit-mark comparison
   `h4GluedSliceWindowSlitMarkComparisonV1` on paired chart-swapped windows (`ZERO`
   `h4HasOrder0SymbolLaw`, `ZERO` raw `opModGen0`).
2. `RootedOpRealNormalizedIsoV1` and `RootedOpRealEquivV1`: normalized-unitary gauge equivalence
   `P : ι → F1ZSym` between two rooted real structures on `O` sharing `chartSwap`, carrying
   sky-covering conic open domains `W_op` and `W_sq` with exact operator conjugation
   `J' = Ad(P) ∘ J`, module intertwiner `j' = P · j`, overlap descent `T' * φ(P) = P * T`, and
   real-square cocycle law `Z'_i = P_{c(i)} * J_{c(i)}(P̄_i) * Z_i`.
3. `IsRealCompatibleOpComparisonV1`: real-structure compatibility of a full-spin physical operator
   comparison `c : OpPhysicalComparison ι κ` (`IsRealLorentzSpin c.spin` and germ commutation
   `J₂ ∘ h = h̄ ∘ J₁` of the underlying calibrated affine arrow with the reality involutions).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Rooted real structure `(J_aff, chartSwap, JOp, TOp, ZOp, jMod)` on an independent operator
object `O` (`v1`, Theorem G.5 / H.4 L4760): retains clauses (0)–(4) of `IsOpRealStructureV2`
verbatim together with explicit sky-covering non-vacuity of `opRealDsqV2`, replacing raw `opModGen0`
framing by whole-parameter cone local-system transport and sky-covering rooted slit-mark comparison
`h4GluedSliceWindowSlitMarkComparisonV1` on paired chart-swapped slice windows. -/
def IsRootedOpRealStructureV1 {ι α β : Type} [Fintype α] [Fintype β]
    (O : IndependentOperatorTuple ι)
    (J_aff : CalibratedAffineHom ι ι)
    (chartSwap : ι → ι)
    (JOp : ι → F1ZSym → F1ZSym)
    (TOp : ι → ι → F1ZSym)
    (ZOp : ι → F1ZSym)
    (jMod : ι → OpModSec → OpModSec)
    {rbar r : MPt → ι → H3ModQ → Prop}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O)
      (fun _ => (0 : MPt)) rbar)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O)
      (fun _ => (conjCalibratedAffineHom J_aff).base 0) r) : Prop :=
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
  -- Non-vacuous sky-covering involutive square locus: every sky point on `Q_0` is covered
  -- by a paired chart whose conic phase lift lies in `opRealDsqV2`.
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∃ i : ι,
      AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧
      f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ Dsq i) ∧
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
  -- (5a) Whole-parameter cone local-system isomorphism matching cone frames along J_rev.
  (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
    ∀ᶠ x in 𝓝 (0 : MPt),
      Obar.coneFrame x ≠ 0 ∧ O.coneFrame (J_rev.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O.coneLocSys (J_rev.base x)) (Obar.coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * Obar.coneFrame x =
        O.coneFrame (J_rev.base x)) ∧
  -- (5b) Sky-covering rooted slit-mark comparison on paired chart-swapped slice windows.
  (∃ cover : Finset (H4RootedPhysicalSliceWindowV1
        (h := J_rev) (k := fun i _ => JOp i) Cbar C),
    (∀ R ∈ cover, R.P.j = chartSwap R.P.i) ∧
    (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
      P1P1Same a b z (O.modPatch R.P.j).1 (O.modPatch R.P.j).2 w ∧
      (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
    ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i))

/-- Normalized-unitary gauge isomorphism `P : ι → F1ZSym` between two rooted real structures on
`O` sharing `chartSwap` over the same calibrated-affine reality involution germ. -/
def RootedOpRealNormalizedIsoV1 {ι : Type}
    (O : IndependentOperatorTuple ι)
    (chartSwap : ι → ι)
    (J_aff J_aff' : CalibratedAffineHom ι ι)
    (JOp JOp' : ι → F1ZSym → F1ZSym)
    (TOp TOp' : ι → ι → F1ZSym)
    (ZOp ZOp' : ι → F1ZSym)
    (jMod jMod' : ι → OpModSec → OpModSec)
    (P : ι → F1ZSym) : Prop :=
  let Obar := conjOpTuple O
  let J_rev := conjCalibratedAffineHom J_aff
  let J_rev' := conjCalibratedAffineHom J_aff'
  CalibratedAffineComparisonGermEq (opToCalibratedAffine O)
    (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff J_aff' ∧
  ∃ (W_op W_sq : ι → Set F1PhasePt),
    (∀ i, IsOpen (W_op i) ∧ f1IsConic (W_op i) ∧
      W_op i ⊆ opCompDtgt Obar O J_rev i (chartSwap i) ∩
        opCompDtgt Obar O J_rev' i (chartSwap i) ∧
      ∀ q ∈ W_op i,
        opCompPhaseMap Obar J_rev i (chartSwap i) q =
          opCompPhaseMap Obar J_rev' i (chartSwap i) q) ∧
    (∀ (i : ι) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
      t' ≠ 0 →
      let p := Obar.Q 0 ab1 ab2 z
      let p' := O.Q 0 ab1' ab2' z'
      AtlasInChart Obar.OY p i → AtlasInChart O.OY p' (chartSwap i) →
      atlasCoord Obar.phiY p i ∈ J_rev.Vsrc i →
      atlasCoord Obar.phiY p i ∈ J_rev'.Vsrc i →
      atlasCoord O.phiY p' (chartSwap i) ∈ J_rev.Vtgt (chartSwap i) →
      atlasCoord O.phiY p' (chartSwap i) ∈ J_rev'.Vtgt (chartSwap i) →
      AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f p p' →
      AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev'.Vsrc J_rev'.f p p' →
      f1ContactToPhase (atlasCoord O.phiY p' (chartSwap i)) t' ∈ W_op i) ∧
    (∀ i, IsOpen (W_sq i) ∧ f1IsConic (W_sq i) ∧
      W_sq i ⊆ opRealDsqV2 O J_aff chartSwap i ∩ opRealDsqV2 O J_aff' chartSwap i ∧
      W_sq i ⊆ W_op (chartSwap i)) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∃ i : ι,
        AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ W_sq i) ∧
    (∀ i,
      let Dtgt := W_op i
      let W_mod_tgt : Set ((ℂ × ℂ) × ℂ) :=
        {pt' ∈ opCompModDtgtV2 Obar O J_rev i (chartSwap i) ∩
            opCompModDtgtV2 Obar O J_rev' i (chartSwap i) |
          f1ContactToPhase (atlasCoord O.phiY
            (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 pt'.1)
            (chartSwap i)) pt'.2 ∈ Dtgt}
      f1ZIsAnalytic 0 Dtgt (P i) ∧
      f1FirstUnitClass Dtgt (P i) ∧
      f1ZEqOn Dtgt (f1ZProd 0 0 (f1ZAdjoint 0 (P i)) (P i)) f1ZOne ∧
      f1ZEqOn Dtgt (f1ZProd 0 0 (P i) (f1ZAdjoint 0 (P i))) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Obar.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dtgt →
        Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) V_tgt V_src →
        Set.MapsTo (opCompPhaseMap Obar J_rev' i (chartSwap i)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp' i A)
            (f1ZProd m 0 (f1ZProd 0 m (P i) (JOp i A)) (f1ZAdjoint 0 (P i)))) ∧
      (∀ (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
        OpCompModPair Obar O J_rev i (chartSwap i) W_src W_tgt →
        OpCompModPair Obar O J_rev' i (chartSwap i) W_src W_tgt →
        W_tgt ⊆ W_mod_tgt →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod' i v)
            (O.modAct 0 (chartSwap i) (P i) (jMod i v))) ∧
      f1ZEqOn (W_sq i) (ZOp' i)
        (f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i))) ∧
    (∀ i j,
      let W_ov : Set F1PhasePt :=
        {q ∈ opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j) ∩
            opCompDov Obar O J_rev' i j (chartSwap i) (chartSwap j) |
          q ∈ W_op i ∧
          f1ContactSymplect (O.phiY (chartSwap i) (chartSwap j))
            (O.cY (chartSwap i) (chartSwap j)) q ∈ W_op j}
      f1ZEqOn W_ov
        (f1ZProd 0 0 (TOp' i j) (O.phiOp (chartSwap i) (chartSwap j) (P j)))
        (f1ZProd 0 0 (P i) (TOp i j)))

/-- Equivalence of two rooted real structures on `O` sharing `chartSwap` via a normalized
unitary gauge isomorphism `P`. -/
def RootedOpRealEquivV1 {ι : Type}
    (O : IndependentOperatorTuple ι)
    (chartSwap : ι → ι)
    (J_aff J_aff' : CalibratedAffineHom ι ι)
    (JOp JOp' : ι → F1ZSym → F1ZSym)
    (TOp TOp' : ι → ι → F1ZSym)
    (ZOp ZOp' : ι → F1ZSym)
    (jMod jMod' : ι → OpModSec → OpModSec) : Prop :=
  ∃ P : ι → F1ZSym,
    RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff' JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' P

/-- Real-structure compatibility of a full-spin physical operator comparison `c` between two
independent operator objects `O1, O2` equipped with calibrated-affine reality involutions
`J1, J2`: full Lorentz spin reality (`IsRealLorentzSpin c.spin`, retaining
`FullSpinGroup.central ≠ 1`) and germ commutation `J2 ∘ c.affHom = conj(c.affHom) ∘ J1`. -/
def IsRealCompatibleOpComparisonV1 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (J1 : CalibratedAffineHom ι ι) (J2 : CalibratedAffineHom κ κ)
    (c : OpPhysicalComparison ι κ) : Prop :=
  IsRealLorentzSpin c.spin ∧
  CalibratedAffineComparisonGermEq
    (opToCalibratedAffine O1) (conjCalibratedAffineTuple (opToCalibratedAffine O2))
    (h4CompAffHom (opToCalibratedAffine O2) c.affHom J2)
    (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O1)) J1
      (conjCalibratedAffineHom c.affHom))

end ProjectiveTwistorEinsteinGerms.Cards

end
