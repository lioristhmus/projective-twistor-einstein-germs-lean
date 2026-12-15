module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H2): Moving-Basepoint Operator/Module Composition,
Overlap Descent, and Universal Slit-Mark Comparison
(`T_h_4c2c_moving_comp_mod_slit_helper_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY registered `D_*`
cards from `stmt-v002`; single public proposition) generalizing
`T_h_4c2c_rooted_composition_mod_slit_helper_v1` from fixed marks `x1 = x2 = x3 = 0` to
arbitrary moving `(0, x2, x3)` with `x2 := c1.affHom.base 0`, `x3 := h2.base 0 = g.base 0`,
arbitrary full spin `s3` (e.g. §8.3 double-shift `K_AB`), non-saturated recentered second arrow
`F2 = FMod2_x2` (Clause 2a) OR literal supplied `c2_x2.FMod` (Clause 2b), and two-part target
refinement `O3'` where `g.Vtgt b = ∅` on `n_zero` charts:

1. Sheaf-local `k3 a b = k2 (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)`, normalized unitary `T3`,
   pairwise 2-cocycle conjugation, and triple 3-cocycle (associator) descent on `(O1', O3', g)`.
2. Module analyticity, local bijectivity (with inverse), and action intertwining for
   `F3 a b = F2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)` at moving `(0, x2, x3)`.
3. `(F3, T3)` module overlap descent at moving `x3`.
4. Sky-covering finite window cover and universal `h4GluedSliceWindowSlitMarkComparisonV1 R F3`
   on every `H4RootedPhysicalSliceWindowV1 (h := g) (k := k3) C1' (hg0.symm ▸ C3')` at moving `x3`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H2): moving-basepoint operator sheaf/cocycle composition,
module-map analyticity/bijectivity/action and overlap descent, finite window cover, and universal
glued slice-window slit-mark comparison on finite refinements `(O1', O3', g)` across all `Lam : ℂ`
(including `Lam = 0`, arbitrary moving `(0, x2, x3)`, arbitrary full spin `s3`, and both
canonically recentered `FMod2_x2` and literal `c2_x2.FMod`). -/
def T_h_4c2c_moving_comp_mod_slit_helper_v1 : Prop :=
  let sameOriginalRootAt :=
    fun {ι κ α β : Type} [Fintype α] [Fintype β]
        {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
        {x0 : MPt} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) rs)
        (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => x0) rt)
        (old : β → α) (ref : κ → ι) =>
      (∀ a, C.index (old a) = ref (N.index a)) ∧
      (∀ a, x0 ∈ C.X (old a) ∧ N.V a ⊆ C.V (old a)) ∧
      (∀ a, N.X a = Set.univ) ∧
      (∀ a s, N.standard a s = C.standard (old a) x0) ∧
      (∀ s, N.flat s = C.flat x0) ∧
      (∀ a s q, (N.line a).frame.line (s, q) = (C.line (old a)).frame.line (x0, q)) ∧
      (∀ a s q, (N.line a).frame.relativeSquare (s, q) =
        (C.line (old a)).frame.relativeSquare (x0, q)) ∧
      (∀ a s, (N.line a).frame.baseFrame s = (C.line (old a)).frame.baseFrame x0) ∧
      ∀ a s (hs : s ∈ N.X a) p (hp : p ∈ h1SymbolCone (N.V a)),
        ∃ (hs₀ : x0 ∈ C.X (old a)) (hp₀ : p ∈ h1SymbolCone (C.V (old a)))
          (e : H1RootGermV1 R x0 (N.index a) p ≃ H1RootGermV1 O x0 (C.index (old a)) p),
          (∀ v, h1GermAngularReadV1 (N.line a) s hs p hp v =
            h1GermAngularReadV1 (C.line (old a)) x0 hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 R x0 (N.index a) p,
            ∃ L : OpModDomLiftsInto O x0 (C.index (old a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O x0 (C.index (old a)) p,
            let U := v.U ∩ R.UOp (N.index a)
            let W := v.W ∩ R.modDom x0 (N.index a)
            ∃ (L : OpModDomLiftsInto R x0 (N.index a) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩
  let transportedRootAt :=
    fun {ι α : Type} [Fintype α]
        {O O_pb : IndependentOperatorTuple ι}
        {x0 : MPt} {r r_pb : MPt → ι → H3ModQ → Prop}
        (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x0) r)
        (C_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O_pb)
          (fun _ => (0 : MPt)) r_pb) =>
      (∀ a, C_pb.index a = C_x.index a ∧ C_pb.V a = C_x.V a ∧
        ((0 : MPt) ∈ C_pb.X a ↔ x0 ∈ C_x.X a)) ∧
      (∀ a, C_pb.standard a 0 = C_x.standard a x0) ∧
      C_pb.flat 0 = C_x.flat x0 ∧
      (∀ a q, (C_pb.line a).frame.line (0, q) = (C_x.line a).frame.line (x0, q) ∧
        (C_pb.line a).frame.relativeSquare (0, q) = (C_x.line a).frame.relativeSquare (x0, q)) ∧
      (∀ a, (C_pb.line a).frame.baseFrame 0 = (C_x.line a).frame.baseFrame x0)
  ∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ γ₁ γ₃ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype γ₁] [Fintype γ₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho2 rho3 : ℝ}
    {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {T2 : ι₂ → ι₂ → ι₃ → ι₃ → F1ZSym}
    {F2 : ι₂ → ι₃ → OpModSec → OpModSec}
    {g : CalibratedAffineHom (Fin m) (Fin n)} {s3 : FullSpinGroup.Spin}
    {r1 : MPt → ι₁ → H3ModQ → Prop}
    {r2x : MPt → ι₂ → H3ModQ → Prop}
    {r2pb : MPt → ι₂ → H3ModQ → Prop}
    {r3x : MPt → ι₃ → H3ModQ → Prop}
    {k1' : MPt → Fin m → H3ModQ → Prop}
    {k3' : MPt → Fin n → H3ModQ → Prop}
    (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
    (C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2)
      (fun _ => c1.affHom.base 0) r2x)
    (C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂)
      (fun _ : MPt => h4ReindexPointV1 O2 c1.affHom.base) (fun _ => (0 : MPt)) r2pb)
    (C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3)
      (fun _ => h2.base 0) r3x)
    (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) k1')
    (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3')
      (fun _ => h2.base 0) k3')
    (old1 : γ₁ → α₁) (old3 : γ₃ → α₃)
    (hg0 : g.base 0 = h2.base 0),
    let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
    let x3 : MPt := h2.base 0
    -- Object, refinement, and local moving-sky data hypotheses.
    IsIndependentOperatorObjectV2 Lam O1 →
    IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O2_pb →
    IsIndependentOperatorObjectV2 Lam O3 →
    IsIndependentOperatorObjectV2 Lam O1' →
    IsIndependentOperatorObjectV2 Lam O3' →
    h4HasLocalSkyModuleDataV1 O3 x3 →
    h4HasLocalSkyModuleDataV1 O3' x3 →
    IsOpFiniteRefinementV2 O1 O1' p1 →
    IsOpFiniteRefinementV2 O3 O3' p3 →
    h4IsOpRefinementNear O3 O3' p3 x3 →
    -- Root-atlas standardization, coverage, framing, transport, and refinement persistence.
    h4RootSliceStandardAtV1 C1 →
    h4RootSliceStandardAtV1 C2_pb →
    h4RootSliceStandardAtV1 C3_x3 →
    (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
    (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2_pb.modDom 0 j → r2pb 0 j q) →
    (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 k → r3x x3 k q) →
    (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → k1' 0 a q) →
    (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom x3 b → k3' x3 b q) →
    C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
    C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 →
    C3_x3.flat x3 ((false, false), false) f1CalibratedConePt = O3.coneFrame x3 →
    transportedRootAt C2_x2 C2_pb →
    sameOriginalRootAt C1 C1' old1 p1 →
    sameOriginalRootAt C3_x3 C3' old3 p3 →
    -- First arrow `c1 : O1 → O2` (moving to `x2 = c1.affHom.base 0`).
    IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
    -- Second arrow `(h2, s2, k2, T2, F2) : O2_pb → O3` (moving to `x3 = h2.base 0`):
    -- operator data + EITHER glued `M2` (Clause 2a) OR full rooted comparison (Clause 2b).
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h2 s2 →
    (∀ j k, f1IsSheafLocalOpMap (O2_pb.UOp j) (opCompDtgt O2_pb O3 h2 j k)
      (k2 j k) (opCompPhaseMap O2_pb h2 j k)) →
    (∀ j1 j2 k1 k2',
      let Dov := opCompDov O2_pb O3 h2 j1 j2 k1 k2'
      f1ZIsAnalytic 0 Dov (T2 j1 j2 k1 k2') ∧
      f1FirstUnitClass Dov (T2 j1 j2 k1 k2') ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T2 j1 j2 k1 k2')) (T2 j1 j2 k1 k2')) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T2 j1 j2 k1 k2') (f1ZAdjoint 0 (T2 j1 j2 k1 k2'))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O2_pb.UOp j2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O2_pb h2 j2 k2'
          (f1ContactSymplect (O3.phiY k1 k2') (O3.cY k1 k2') q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k2 j1 k1 (O2_pb.phiOp j1 j2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (k2 j2 k2' P)))
              (f1ZAdjoint 0 (T2 j1 j2 k1 k2')))) →
    (∀ j1 j2 j3 k1 k2' k3'',
      f1ZEqOn (opCompD3 O2_pb O3 h2 j1 j2 j3 k1 k2' k3'')
        (f1ZProd 0 0
          (f1ZProd 0 0 (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (T2 j2 j3 k2' k3'')))
          (O3.COp k1 k2' k3''))
        (f1ZProd 0 0 (k2 j1 k1 (O2_pb.COp j1 j2 j3)) (T2 j1 j3 k1 k3''))) →
    ((∃ M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3,
        F2 = Classical.choose (Classical.choose_spec M2)) ∨
      IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3
        ⟨h2, s2, k2, T2, F2⟩ C2_pb C3_x3) →
    -- Composite restricted arrow `(g, s3) : O1' → O3'` on two-part `U₃_tgt ⊔ U₃_zero` cover.
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s3 →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin m),
      AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a →
      atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a) →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (b : Fin n),
      AtlasInChart O3'.OY (O3'.Q x3 ab1 ab2 z) b →
      atlasCoord O3'.phiY (O3'.Q x3 ab1 ab2 z) b ∈ g.Vtgt b) →
    (∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
      atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a) →
    -- Phase-space domain factorization (holds vacuously whenever `g.Vtgt b = ∅`).
    (∀ a b,
      opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b))
        (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        atlasCoord O1.phiY
          (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)))
          (p1 a) ∈ c1.affHom.Vsrc (p1 a))) →
    (∀ a1 a2 b1 b2,
      opCompDov O1' O3' g a1 a2 b1 b2 ⊆
        opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
        (opCompDov O1' O3' g a1 a2 b1 b2)
        (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
        atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2_pb.phiY
          (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
          h2.Vsrc (mid b2))) →
    (∀ a1 a2 a3 b1 b2 b3,
      opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆
        opCompD3 O2_pb O3 h2 (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
        (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
        (opCompD3 O1 O2 c1.affHom (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) →
    -- Moving module-domain factorization at `(0, x2, x3)` (vacuous when `g.Vtgt b = ∅`).
    (∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b →
      ∃ q2 : ℂ × ℂ,
        (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩
          opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
        AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
          (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
        ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
            (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
            (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
          AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY c1.affHom.Vsrc c1.affHom.f
            (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)) →
    -- Contact unit multiplication on active `(q1, q2, q3)` triples (guarded by chart domains).
    (∀ a b (q1 q2 q3 : ℂ × ℂ),
      AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a →
      atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a ∈ g.Vsrc a →
      AtlasInChart O2_pb.OY
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) →
      atlasCoord O2_pb.phiY
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) ∈
        h2.Vsrc (mid b) →
      AtlasInChart O3'.OY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
      atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b ∈ g.Vtgt b →
      AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) →
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
        (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
      g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) =
        h2.unit (mid b) (p3 b)
          (atlasCoord O2_pb.phiY
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b)) *
        c1.affHom.unit (p1 a) (mid b)
          (atlasCoord O1.phiY
            (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) →
    -- Conclusions: (1) k3, T3 2- & 3-cocycle; (2) F3 module map; (3) (F3, T3) overlap; (4) cover & slit-mark.
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => k2 (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      f1ZProd 0 0
        (k2 (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
        (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b =>
      F2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    -- (1a) Sheaf-local k3.
    (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b)
      (k3 a b) (opCompPhaseMap O1' g a b)) ∧
    -- (1b) Normalized unitary T3 and 2-cocycle conjugation.
    (∀ a1 a2 b1 b2,
      let Dov := opCompDov O1' O3' g a1 a2 b1 b2
      f1ZIsAnalytic 0 Dov (T3 a1 a2 b1 b2) ∧
      f1FirstUnitClass Dov (T3 a1 a2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T3 a1 a2 b1 b2)) (T3 a1 a2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T3 a1 a2 b1 b2) (f1ZAdjoint 0 (T3 a1 a2 b1 b2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1'.UOp a2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1' g a2 b2
          (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k3 a1 b1 (O1'.phiOp a1 a2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (k3 a2 b2 P)))
              (f1ZAdjoint 0 (T3 a1 a2 b1 b2)))) ∧
    -- (1c) Triple overlap 3-cocycle (associator) descent.
    (∀ a1 a2 a3 b1 b2 b3,
      f1ZEqOn (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
        (f1ZProd 0 0
          (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3)))
          (O3'.COp b1 b2 b3))
        (f1ZProd 0 0 (k3 a1 b1 (O1'.COp a1 a2 a3)) (T3 a1 a3 b1 b3))) ∧
    -- (2) Module analyticity, bijectivity (with inverse), and action intertwining for F3.
    (∀ a b,
      (∀ W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (F3 a b m1) (F3 a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (F3 a b (opModAdd m1 m2)) (opModAdd (F3 a b m1) (F3 a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (F3 a b (opModSmul c v)) (opModSmul c (F3 a b v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F3 a b v))) ∧
      (∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpCompModBiPair O1' O3' g a b W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (F3 a b v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (F3 a b (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt,
        OpCompModPair O1' O3' g a b W_src W_tgt →
        OpModDomLiftsInto O1' 0 a U_src W_src →
        OpModDomLiftsInto O3' (g.base 0) b U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt O1' O3' g a b →
        Set.MapsTo (opCompPhaseMap O1' g a b) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (F3 a b (O1'.modAct 0 a P v))
            (O3'.modAct (g.base 0) b (k3 a b P) (F3 a b v)))) ∧
    -- (3) Module overlap descent for (F3, T3) at moving x3.
    (∀ a1 a2 b1 b2 W_src W_ov,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 O1' O3' g a2 b2 ∩ opModDomOv O1' 0 a2 a1 →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 O1' O3' g a1 a2 b1 b2 →
      (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
          (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1)
          (O3'.Q (g.base 0) (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt'.1) →
        (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (F3 a1 b1 (O1'.tauMod 0 a1 a2 v))
          (O3'.modAct (g.base 0) b1 (T3 a1 a2 b1 b2)
            (O3'.tauMod (g.base 0) b1 b2 (F3 a2 b2 v)))) ∧
    -- (4) Sky-covering finite window cover and universal moving slit-mark comparison for F3.
    (∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := g) (k := k3) C1' (hg0.symm ▸ C3')),
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (O3'.modPatch R.P.j).1 (O3'.modPatch R.P.j).2 w ∧
        (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      ∀ R : H4RootedPhysicalSliceWindowV1 (h := g) (k := k3) C1' (hg0.symm ▸ C3'),
        h4GluedSliceWindowSlitMarkComparisonV1 R F3)

end ProjectiveTwistorEinsteinGerms.Cards

end
