module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m1: Local `End(ℳ_0) = ℂ` Scalar Rigidity for Semilinear Module Morphisms and
Intrinsic Root-Germ / Slit-Read Cancellation Primitives
(`T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
factoring the two core reusable module-comparison lemmas for S3.4:
1. **Local `End(ℳ_0) = ℂ` scalar rigidity**: any two analytic `ℂ`-linear module morphisms
   `L, R : OpModSec → OpModSec` between locally standard modules of `O1, O2` intertwining the
   same sheaf-local operator morphism `psi_op` over an angle diffeomorphism `(angle, angleInv)`,
   with `L` locally invertible (`LInv`), differ locally around any target angle `q_t0` by a
   constant scalar `c : ℂ` (`R u = opModSmul c (L u)`).
2. **Root-germ & slit-read cancellation primitives**:
   - (2a) any normalized order-0 operator `P` (`f1FirstUnitClass`) acts trivially on `H1RootGermV1`,
   - (2b) `h1GermAngularReadV1` is `ℂ`-homogeneous in `opModSmul c` under `h4RootSliceStandardAtV1`,
   - (2c) pure angular-read extraction from `h4GluedSliceWindowSlitMarkComparisonV1` cancelling
     `νs * νt` via the universal slit `((false, false), false)`,
   - (2d) direct `h4SingleRootSliceLineV1` angular-read formula without `Eq.rec` casts.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m1: (1) local `End(ℳ_0) = ℂ` scalar rigidity for `psi_op`-semilinear module morphisms
between locally standard operator modules; (2) root-germ invariance under `f1FirstUnitClass`,
`ℂ`-homogeneity of `h1GermAngularReadV1`, `νs * νt`-cancelled angular-read extraction from
`h4GluedSliceWindowSlitMarkComparisonV1`, and `h4SingleRootSliceLineV1` evaluation formula. -/
def T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1 : Prop :=
  -- (1) Local `End(ℳ_0) = ℂ` scalar rigidity for semilinear module morphisms.
  (∀ {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (i : ι) (j : κ)
      (V_s V_t : Set H3ModQ) (q_t0 : H3ModQ)
      (angle angleInv : H3ModQ → H3ModQ)
      (U1_dom U2_dom : Set F1PhasePt)
      (Φ : F1PhasePt → F1PhasePt) (psi_op : F1ZSym → F1ZSym)
      (L R LInv : OpModSec → OpModSec),
      (∀ a, O1.UOp a ⊆ f1ConicSector) →
      (∀ b, O2.UOp b ⊆ f1ConicSector) →
      OpIsLocallyStandardModuleAtV2 O1 0 →
      OpIsLocallyStandardModuleAtV2 O2 0 →
      IsOpen V_s → IsOpen V_t → q_t0 ∈ V_t →
      ContinuousOn angle V_t → ContinuousOn angleInv V_s →
      (∀ q ∈ V_t, angle q ∈ V_s ∧ angleInv (angle q) = q) →
      (∀ q ∈ V_s, angleInv q ∈ V_t ∧ angle (angleInv q) = q) →
      h1SymbolCone V_s ⊆ O1.modDom 0 i →
      h1SymbolCone V_t ⊆ O2.modDom 0 j →
      OpModDomLiftsInto O1 0 i U1_dom (h1SymbolCone V_s) →
      OpModDomLiftsInto O2 0 j U2_dom (h1SymbolCone V_t) →
      ContinuousOn Φ U2_dom →
      (∀ z ∈ U2_dom, ∀ c : ℂ, c ≠ 0 → Φ (z.1, c • z.2) = ((Φ z).1, c • (Φ z).2)) →
      Set.MapsTo Φ U2_dom U1_dom →
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, t' ≠ 0 ∧
        Φ (h1SymbolSkyLift O2 0 j ((q 0, q 1), t)) =
          h1SymbolSkyLift O1 0 i ((angle q 0, angle q 1), t')) →
      f1IsSheafLocalOpMap U1_dom U2_dom psi_op Φ →
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
        Set.MapsTo angle V2 V1 → Set.MapsTo angleInv V1 V2 →
        let W1 := h1SymbolCone V1
        let W2 := h1SymbolCone V2
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
          opModEqOn W1 m1 m2 →
          opModEqOn W2 (L m1) (L m2) ∧ opModEqOn W2 (R m1) (R m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
          opModEqOn W2 (L (opModAdd m1 m2)) (opModAdd (L m1) (L m2)) ∧
          opModEqOn W2 (R (opModAdd m1 m2)) (opModAdd (R m1) (R m2))) ∧
        (∀ d (c : ℂ) u, opModIsAnalytic d W1 u →
          opModEqOn W2 (L (opModSmul c u)) (opModSmul c (L u)) ∧
          opModEqOn W2 (R (opModSmul c u)) (opModSmul c (R u))) ∧
        (∀ d u, opModIsAnalytic d W1 u →
          opModIsAnalytic d W2 (L u) ∧ opModIsAnalytic d W2 (R u)) ∧
        (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
          opModEqOn W2 m1 m2 → opModEqOn W1 (LInv m1) (LInv m2)) ∧
        (∀ d (c : ℂ) w, opModIsAnalytic d W2 w →
          opModEqOn W1 (LInv (opModSmul c w)) (opModSmul c (LInv w))) ∧
        (∀ d w, opModIsAnalytic d W2 w →
          opModIsAnalytic d W1 (LInv w) ∧ opModEqOn W2 (L (LInv w)) w) ∧
        (∀ d u, opModIsAnalytic d W1 u → opModEqOn W1 (LInv (L u)) u)) →
      (∀ (U1' U2' : Set F1PhasePt) (V1' V2' : Set H3ModQ),
        U1' ⊆ U1_dom → U2' ⊆ U2_dom →
        IsOpen V1' → V1' ⊆ V_s → IsOpen V2' → V2' ⊆ V_t →
        Set.MapsTo angle V2' V1' → Set.MapsTo angleInv V1' V2' →
        OpModDomLiftsInto O1 0 i U1' (h1SymbolCone V1') →
        OpModDomLiftsInto O2 0 j U2' (h1SymbolCone V2') →
        Set.MapsTo Φ U2' U1' →
        ∀ m d A u, f1ZIsAnalytic m U1' A → opModIsAnalytic d (h1SymbolCone V1') u →
          opModEqOn (h1SymbolCone V2') (L (O1.modAct 0 i A u)) (O2.modAct 0 j (psi_op A) (L u)) ∧
          opModEqOn (h1SymbolCone V2') (R (O1.modAct 0 i A u)) (O2.modAct 0 j (psi_op A) (R u))) →
      ∃ (V_t' : Set H3ModQ) (c : ℂ),
        IsOpen V_t' ∧ q_t0 ∈ V_t' ∧ V_t' ⊆ V_t ∧
        IsOpen (angle '' V_t') ∧ angle '' V_t' ⊆ V_s ∧
        ∀ d u, opModIsAnalytic d (h1SymbolCone (angle '' V_t')) u →
          opModEqOn (h1SymbolCone V_t') (R u) (opModSmul c (L u))) ∧
  -- (2a) Normalized order-0 operator action (`f1FirstUnitClass`) is trivial on `H1RootGermV1`.
  (∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
      (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ)
      (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
      (P : F1ZSym) (v : H1SymbolSection W) (hv' : opModIsAnalytic 0 W (O.modAct x i P v.val)),
      f1ZIsAnalytic 0 U P → f1FirstUnitClass U P →
      (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
          ⟨U, W, L, hp, ⟨O.modAct x i P v.val, hv'⟩⟩ : H1RootGermV1 O x i p) =
        Quot.mk _ ⟨U, W, L, hp, v⟩) ∧
  -- (2b) `ℂ`-homogeneity of `h1GermAngularReadV1` in `opModSmul c` under `h4RootSliceStandardAtV1`.
  (∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
      {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained),
      h4RootSliceStandardAtV1 C →
      ∀ (a : α) (hx : x ∈ C.X a) (V' : Set H3ModQ) (hV'o : IsOpen V') (hV'sub : V' ⊆ C.V a)
        (U : Set F1PhasePt) (L : OpModDomLiftsInto O x (C.index a) U (h1SymbolCone V'))
        (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V')
        (c : ℂ) (v : H1SymbolSection (h1SymbolCone V'))
        (hcv : opModIsAnalytic 0 (h1SymbolCone V') (opModSmul c v.val)),
        h1GermAngularReadV1 (C.line a) x hx p ⟨hV'sub hp.1, hp.2⟩
            (Quot.mk _ ⟨U, h1SymbolCone V', L, hp, ⟨opModSmul c v.val, hcv⟩⟩) =
          c * h1GermAngularReadV1 (C.line a) x hx p ⟨hV'sub hp.1, hp.2⟩
            (Quot.mk _ ⟨U, h1SymbolCone V', L, hp, v⟩)) ∧
  -- (2c) Pure angular-read extraction from `h4GluedSliceWindowSlitMarkComparisonV1`.
  (∀ {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
      (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
      (FMod : ι → κ → OpModSec → OpModSec),
      h4GluedSliceWindowSlitMarkComparisonV1 R FMod →
      ∀ (q : H3ModQ) (_hqW : q ∈ R.window) (Vs Vt : Set H3ModQ)
        (_hVso : IsOpen Vs) (hVs : Vs ⊆ R.P.source ∩ Cs.V R.s)
        (_hVto : IsOpen Vt) (hVt : Vt ⊆ R.window)
        (hMap : Set.MapsTo R.P.angle Vt Vs) (_hMapInv : Set.MapsTo R.P.angleInv Vs Vt)
        (hqVt : q ∈ Vt) (Us Ut : Set F1PhasePt)
        (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
        (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt))
        (v : H1SymbolSection (h1SymbolCone Vs)),
        let ps : (ℂ × ℂ) × ℂ := ((R.P.angle q 0, R.P.angle q 1), 1)
        let pt : (ℂ × ℂ) × ℂ := ((q 0, q 1), 1)
        let hs : ps ∈ h1SymbolCone Vs :=
          ⟨by convert hMap hqVt using 1; ext l; fin_cases l <;> rfl, one_ne_zero⟩
        let ht : pt ∈ h1SymbolCone Vt :=
          ⟨by convert hqVt using 1; ext l; fin_cases l <;> rfl, one_ne_zero⟩
        let hs' : ps ∈ h1SymbolCone (Cs.V R.s) := ⟨(hVs hs.1).2, hs.2⟩
        let ht' : pt ∈ h1SymbolCone (Ct.V R.t) := ⟨R.in_target (hVt ht.1), ht.2⟩
        ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) (FMod R.P.i R.P.j v.val),
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
              (h.base 0) (Set.mem_singleton _) pt ht'
              (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨FMod R.P.i R.P.j v.val, hf⟩⟩) =
            ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) *
              h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
                0 (Set.mem_singleton _) ps hs'
                (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩)) ∧
  -- (2d) Direct `h4SingleRootSliceLineV1` angular-read formula (no `Eq.rec` casts).
  (∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
      {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
      (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
      {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
      (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (A.V a))
      (v : H1RootGermRepV1 O x i p), v.W ⊆ h1SymbolCone (A.V a) →
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (Set.mem_singleton _) p hp
          (Quot.mk _ v) =
        (A.line a).frame.line (x, h1ProjectiveAngleV1 p) 1 *
          opModPrincipal 0 (A.standard a x v.rep.val) p.1 p.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
