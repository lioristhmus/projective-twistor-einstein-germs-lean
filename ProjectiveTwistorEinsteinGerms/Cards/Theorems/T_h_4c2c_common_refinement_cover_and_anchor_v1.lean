module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-b1: Common-Refinement Sky Cover, Phase Shrinkage,
Mixed-Transition Unitary Descent, and Anchored-Root Angular Ratio
(`T_h_4c2c_common_refinement_cover_and_anchor_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
unconditional building blocks for cross-refinement common-refinement existence and anchored
root-slice transfer (for all `Lam : ℂ` including `Lam = 0`, zero `h4HasOrder0SymbolLaw`, zero
raw `opModGen0`):

1. Mixed-chart normalized unitary `d12 = COp t1 s1 s2 * (COp t1 t2 s2)^*` overlap & associator
   descent on `O.O3Op` / `O.O4Op`, plus module `tauMod` descent with `d12`.
2. Phase-domain shrinkage (`h4hb_shrink_phase`) preserving `opToCalibratedAffine`,
   `IsIndependentOperatorObjectV2`, `IsOpFiniteRefinementV2`, `h4HasLocalSkyModuleDataV1`, and
   `h4IsOpRefinementNear`.
3. Finite common sky-covering chart family (`h4hb_common_sky_cover`) simultaneously refining two
   finite refinements `(O_A, rA)` and `(O_B, rB)` of `O` at a basepoint `x0`.
4. Calibrated-affine comparison transfer across identical underlying chart/contact/torsor data,
   and vanishing of the source refinement shift `h_from.shift - O.u1Shift` near `O'.Q 0`.
5. Anchored endpoint root-slice standardization, transitivity of `h4SameOriginalRootSliceV1`,
   and angular-read transition ratio `O.rootTrans` between two anchored refinements.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-b1: mixed-transition unitary/module descent, phase
shrinkage, common sky-covering chart extraction, calibrated-affine transfer & shift vanishing,
and anchored-root angular ratio. -/
def T_h_4c2c_common_refinement_cover_and_anchor_v1 : Prop :=
  -- (1) Mixed-chart normalized unitary d12 overlap & triple associator descent.
  (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι},
      IsIndependentOperatorObjectV2 Lam O →
      ∀ (t1 t2 t3 s1 s2 s3 : ι),
        let d12 := f1ZProd 0 0 (O.COp t1 s1 s2) (f1ZAdjoint 0 (O.COp t1 t2 s2))
        let d23 := f1ZProd 0 0 (O.COp t2 s2 s3) (f1ZAdjoint 0 (O.COp t2 t3 s3))
        let d13 := f1ZProd 0 0 (O.COp t1 s1 s3) (f1ZAdjoint 0 (O.COp t1 t3 s3))
        let W12 := O.O3Op t1 s1 s2 ∩ O.O3Op t1 t2 s2
        let W123 := O.O4Op t1 s1 s2 s3 ∩ O.O4Op t1 t2 s2 s3 ∩ O.O4Op t1 t2 t3 s3
        g5IsNormalizedUnitary W12 d12 ∧
        (∀ V_s V_m, IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp s2 →
          IsOpen V_m → f1IsConic V_m → V_m ⊆ W12 →
          Set.MapsTo (fun q => f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2)
            (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q)) V_m V_s →
          ∀ m P, f1ZIsAnalytic m V_s P →
            f1ZEqOn V_m (O.phiOp t1 s1 (O.phiOp s1 s2 P))
              (g5Ad d12 m (O.phiOp t1 t2 (O.phiOp t2 s2 P)))) ∧
        g5SatisfiesBothAssocDescent W123 (O.phiOp t1 s1) (O.phiOp t1 t2) d12 d23 d13
          (O.COp t1 t2 t3) (O.COp s1 s2 s3)) ∧
  -- (2) Module tauMod descent with d12 = COp t1 s1 s2 * (COp t1 t2 s2)^*.
  (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt},
      IsIndependentOperatorObjectV2 Lam O → h4HasLocalSkyModuleDataV1 O x →
      ∀ (t1 t2 s1 s2 : ι) {W_s2 W_t1 : Set ((ℂ × ℂ) × ℂ)} {U_t1 : Set F1PhasePt},
        IsOpen W_s2 → (∀ pt ∈ W_s2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s2) →
        IsOpen W_t1 → (∀ pt ∈ W_t1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_t1) →
        OpModDomLiftsInto O x t1 U_t1 W_t1 →
        U_t1 ⊆ O.O3Op t1 s1 s2 ∩ O.O3Op t1 t2 s2 →
        W_t1 ⊆ opModDom3 O x t1 s1 s2 → W_t1 ⊆ opModDom3 O x t1 t2 s2 →
        W_s2 ⊆ opModDomOv O x s2 s1 ∩ opModDomOv O x s2 t2 ∩ opModDomOv O x s2 t1 →
        (∀ pt ∈ W_t1, (p1p1Coord (O.modPatch t1) (O.modPatch s2) pt.1, pt.2) ∈ W_s2) →
        ∀ {d : ℤ} {v : OpModSec}, opModIsAnalytic d W_s2 v →
          let d12 := f1ZProd 0 0 (O.COp t1 s1 s2) (f1ZAdjoint 0 (O.COp t1 t2 s2))
          opModEqOn W_t1 (O.tauMod x t1 s1 (O.tauMod x s1 s2 v))
            (O.modAct x t1 d12 (O.tauMod x t1 t2 (O.tauMod x t2 s2 v)))) ∧
  -- (3) Phase-domain shrinkage preserving operator object, refinements, and local sky data.
  (∀ {Lam : ℂ} {α : Type} [Fintype α] {O : IndependentOperatorTuple α},
      IsIndependentOperatorObjectV2 Lam O →
      ∀ (P2 : α → α → Set F1PhasePt) (P3 : α → α → α → Set F1PhasePt),
        (∀ a b, IsOpen (P2 a b) ∧ f1IsConic (P2 a b) ∧ P2 a b ⊆ O.OOp a b) →
        (∀ a b c, IsOpen (P3 a b c) ∧ f1IsConic (P3 a b c) ∧ P3 a b c ⊆ O.O3Op a b c) →
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
          (∀ a b, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
            f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P2 a b) ∧
          (∀ a b c, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
            AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
            f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P3 a b c)) →
        let OOp' : α → α → Set F1PhasePt := fun a b =>
          P2 a b ∩ (f1ContactSymplect (O.phiY a b) (O.cY a b) ⁻¹' P2 b a)
        let O3Op' : α → α → α → Set F1PhasePt := fun a b c =>
          P3 a b c ∩ OOp' a b ∩ OOp' a c ∩ (f1ContactSymplect (O.phiY a b) (O.cY a b) ⁻¹' OOp' b c)
        let O4Op' : α → α → α → α → Set F1PhasePt := fun a b c d =>
          O.O4Op a b c d ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d ∩
            (f1ContactSymplect (O.phiY a b) (O.cY a b) ⁻¹' O3Op' b c d)
        let O' : IndependentOperatorTuple α := { O with OOp := OOp', O3Op := O3Op', O4Op := O4Op' }
        opToCalibratedAffine O' = opToCalibratedAffine O ∧
        IsIndependentOperatorObjectV2 Lam O' ∧
        (∀ a b, O'.OOp a b ⊆ P2 a b) ∧
        (∀ a b c, O'.O3Op a b c ⊆ P3 a b c) ∧
        (∀ {ι : Type} {O0 : IndependentOperatorTuple ι} {ref : α → ι},
          IsOpFiniteRefinementV2 O0 O ref → IsOpFiniteRefinementV2 O0 O' ref) ∧
        (∀ {x0 : MPt},
          (∀ᶠ x in 𝓝 x0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
            (∀ a b, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
              f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P2 a b) ∧
            (∀ a b c, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
              AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
              f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P3 a b c)) →
          (h4HasLocalSkyModuleDataV1 O x0 → h4HasLocalSkyModuleDataV1 O' x0) ∧
          (∀ {ι : Type} {O0 : IndependentOperatorTuple ι} {ref : α → ι},
            h4IsOpRefinementNear O0 O ref x0 → h4IsOpRefinementNear O0 O' ref x0))) ∧
  -- (4) Finite common sky-covering chart family for two refinements (O_A, rA) and (O_B, rB).
  (∀ {Lam : ℂ} {ι α γ : Type} [Fintype α] [Fintype γ]
      {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
      {O_B : IndependentOperatorTuple γ} {rA : α → ι} {rB : γ → ι} {x0 : MPt},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O_A →
      IsIndependentOperatorObjectV2 Lam O_B →
      IsOpFiniteRefinementV2 O O_A rA → IsOpFiniteRefinementV2 O O_B rB →
      h4HasLocalSkyModuleDataV1 O x0 → h4HasLocalSkyModuleDataV1 O_A x0 →
      h4HasLocalSkyModuleDataV1 O_B x0 →
      h4IsOpRefinementNear O O_A rA x0 → h4IsOpRefinementNear O O_B rB x0 →
      ∀ {VB : ι → Set P9Pt} {gB : ι × P9Pt → γ × P9Pt},
        (∀ i, IsOpen (VB i) ∧ VB i ⊆ O.UY i) →
        IsAtlasMapOn O.OY O.phiY O_B.OY O_B.phiY VB gB →
        (∀ p q, AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB p q ↔
          AtlasMapsTo O_B.OY O_B.phiY O.OY O.phiY O_B.UY (fun u => (rB u.1, u.2)) q p) →
        (∀ a b z, AtlasIn O.OY O.phiY VB (O.Q x0 a b z)) →
        ∀ (EA : α → Set P9Pt) (EB : γ → Set P9Pt),
          (∀ a, IsOpen (EA a)) → (∀ b, IsOpen (EB b)) →
          (∀ a b z i, AtlasInChart O_A.OY (O_A.Q x0 a b z) i →
            atlasCoord O_A.phiY (O_A.Q x0 a b z) i ∈ EA i) →
          (∀ a b z j, AtlasInChart O_B.OY (O_B.Q x0 a b z) j →
            atlasCoord O_B.phiY (O_B.Q x0 a b z) j ∈ EB j) →
          ∃ (n : ℕ) (pA : Fin n → α) (pB : Fin n → γ) (kB : Fin n → ι) (U : Fin n → Set P9Pt),
            h4c2c_chartsCoverSky O_A x0 pA U ∧
            (∀ u, IsOpen (U u) ∧ U u ⊆ O_A.UY (pA u) ∧ U u ⊆ EA (pA u) ∧
              U u ⊆ O.OY (rA (pA u)) (rB (pB u)) ∧
              Set.MapsTo (O.phiY (rA (pA u)) (rB (pB u))) (U u) (O_B.UY (pB u) ∩ EB (pB u)) ∧
              U u ⊆ O.OY (rA (pA u)) (kB u) ∧
              (∀ y ∈ U u, O.phiY (rA (pA u)) (kB u) y ∈ VB (kB u) ∧
                AtlasInChart O_B.OY (gB (kB u, O.phiY (rA (pA u)) (kB u) y)) (pB u)) ∧
              {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} ⊆ O.OOp (rA (pA u)) (rB (pB u)) ∧
              Set.MapsTo (f1ContactSymplect (O.phiY (rA (pA u)) (rB (pB u))) (O.cY (rA (pA u)) (rB (pB u))))
                {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} (O_B.UOp (pB u)))) ∧
  -- (5) Calibrated-affine comparison transfer on source and target, plus source refinement shift vanishing.
  ((∀ {Lam : ℂ} {ι κ : Type}
      {O1 O1' : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {h : CalibratedAffineHom ι κ},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O1' →
      IsIndependentOperatorObjectV2 Lam O2 →
      O1'.UY = O1.UY → O1'.OY = O1.OY →
      (∀ a b, ∀ y ∈ O1.OY a b, O1'.phiY a b y = O1.phiY a b y) →
      (∀ a b, ∀ y ∈ O1.OY a b, O1'.cY a b y = O1.cY a b y) →
      (∀ a b, ∀ y ∈ O1.OY a b, O1'.u1Shift a b y = O1.u1Shift a b y) →
      (∀ a, ∀ y ∈ O1.UY a, O1'.alphaY a y = O1.alphaY a y) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
        AtlasSame O1.OY O1.phiY (O1'.Q x ab1 ab2 z) (O1.Q x ab1 ab2 z) ∧
        ∀ a, AtlasInChart O1.OY (O1.Q x ab1 ab2 z) a → O1'.tau x ab1 ab2 z a = O1.tau x ab1 ab2 z a) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O2) h) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 O2' : IndependentOperatorTuple κ}
      {h : CalibratedAffineHom ι κ},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O2' →
      O2'.UY = O2.UY → O2'.OY = O2.OY →
      (∀ a b, ∀ y ∈ O2.OY a b, O2'.phiY a b y = O2.phiY a b y) →
      (∀ a b, ∀ y ∈ O2.OY a b, O2'.cY a b y = O2.cY a b y) →
      (∀ a b, ∀ y ∈ O2.OY a b, O2'.u1Shift a b y = O2.u1Shift a b y) →
      (∀ a, ∀ y ∈ O2.UY a, O2'.alphaY a y = O2.alphaY a y) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
        AtlasSame O2.OY O2.phiY (O2'.Q x ab1 ab2 z) (O2.Q x ab1 ab2 z) ∧
        ∀ b, AtlasInChart O2.OY (O2.Q x ab1 ab2 z) b → O2'.tau x ab1 ab2 z b = O2.tau x ab1 ab2 z b) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2') h) ∧
   (∀ {Lam : ℂ} {ι α : Type} [Fintype α]
      {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
      {ref : α → ι} {h_from : CalibratedAffineHom α ι},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' ref →
      h_from.Vsrc = O'.UY → h_from.f = (fun p => (ref p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from →
      ∃ W : α → Set P9Pt,
        IsAtlasNbhd O'.UY O'.OY O'.phiY W {p | ∃ a b z, p = O'.Q 0 a b z} ∧
        (∀ ab1 ab2 z a, AtlasInChart O'.OY (O'.Q 0 ab1 ab2 z) a →
          atlasCoord O'.phiY (O'.Q 0 ab1 ab2 z) a ∈ W a) ∧
        ∀ a y i, y ∈ W a → AtlasInChart O.OY (ref a, y) i →
          h_from.unit a i y = O.cY (ref a) i y ∧ h_from.shift a i y = O.u1Shift (ref a) i y)) ∧
  -- (6) Anchored root-slice standardization, transitivity, and angular-read ratio across refinements.
  ((∀ {Lam : ℂ} {ι α α₀ ν : Type} [Fintype α] [Fintype α₀] [Fintype ν]
      {O : IndependentOperatorTuple ι} {x : MPt} {ref : ν → ι},
      IsIndependentOperatorObjectV2 Lam O → h4HasLocalSkyModuleDataV1 O x →
      ∀ (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := ν × α₀) (fun _ => O) (fun _ => x)
          (fun _ i q => (∃ n, ref n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)),
        h4AnchoredEndpointRootV1 (C := old) ref C →
        ∀ {O' : IndependentOperatorTuple α} {keep' : MPt → α → H3ModQ → Prop} {β : Type} [Fintype β]
          (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O') (fun _ => x) keep')
          (oldN : β → ν × α₀),
          h4SameOriginalRootSliceV1 C N oldN → h4RootSliceStandardAtV1 N) ∧
   (∀ {ι κ μ α β γ : Type} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
      {O : IndependentOperatorTuple ι} {R1 : IndependentOperatorTuple κ} {R2 : IndependentOperatorTuple μ}
      {x : MPt} {r0 : MPt → ι → H3ModQ → Prop} {r1 : MPt → κ → H3ModQ → Prop} {r2 : MPt → μ → H3ModQ → Prop}
      {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r0}
      {N1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R1) (fun _ => x) r1}
      {N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x) r2}
      {old1 : β → α} {old2 : γ → β} {ref2 : μ → κ},
      IsOpFiniteRefinementV2 R1 R2 ref2 → h4IsOpRefinementNear R1 R2 ref2 x →
      (∀ c, N1.index (old2 c) = ref2 (N2.index c)) →
      h4SameOriginalRootSliceV1 C N1 old1 → h4SameOriginalRootSliceV1 N1 N2 old2 →
      h4SameOriginalRootSliceV1 C N2 (old1 ∘ old2)) ∧
   (∀ {Lam : ℂ} {ι α₀ ν₁ κ₁ κ₂ γ₁ γ₂ : Type}
      [Fintype α₀] [Fintype ν₁] [Fintype κ₁] [Fintype κ₂] [Fintype γ₁] [Fintype γ₂]
      {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple κ₁} {O2 : IndependentOperatorTuple κ₂}
      {x : MPt} {r1' : ν₁ → ι} {r1 : κ₁ → ι} {r2 : κ₂ → ι}
      {keep1 : MPt → κ₁ → H3ModQ → Prop} {keep2 : MPt → κ₂ → H3ModQ → Prop},
      IsIndependentOperatorObjectV2 Lam O → h4HasLocalSkyModuleDataV1 O x →
      ∀ (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
        {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := ν₁ × α₀) (fun _ => O) (fun _ => x)
          (fun _ i q => (∃ n, r1' n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)}
        {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := κ₂ × α₀) (fun _ => O) (fun _ => x)
          (fun _ i q => (∃ b, r2 b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)}
        {N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1) (fun _ => x) keep1}
        {N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O2) (fun _ => x) keep2},
        h4AnchoredEndpointRootV1 (C := old) r1' C1 →
        ∀ {old1 : γ₁ → ν₁ × α₀},
          h4SameOriginalRootSliceV1 C1 N1 old1 → (∀ a, C1.index (old1 a) = r1 (N1.index a)) →
          h4AnchoredEndpointRootV1 (C := old) r2 C2 →
          ∀ {old2 : γ₂ → κ₂ × α₀},
            h4SameOriginalRootSliceV1 C2 N2 old2 → (∀ b, C2.index (old2 b) = r2 (N2.index b)) →
            ∀ {a1 : γ₁} {a2 : γ₂} (ha1 : x ∈ N1.X a1) (ha2 : x ∈ N2.X a2)
              {p1 p2 : (ℂ × ℂ) × ℂ} (hp1 : p1 ∈ h1SymbolCone (N1.V a1)) (hp2 : p2 ∈ h1SymbolCone (N2.V a2)),
              (p1p1Coord (O.modPatch (r2 (N2.index a2))) (O.modPatch (r1 (N1.index a1))) p2.1 = p1.1 ∧
                p2.2 = p1.2) →
              ∀ (w1 : H1RootGermRepV1 O1 x (N1.index a1) p1) (w2 : H1RootGermRepV1 O2 x (N2.index a2) p2),
                (∃ W_ov, IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) ∧
                  p2 ∈ W_ov ∧ W_ov ⊆ w2.W ∧ W_ov ⊆ opModDomOv O x (r2 (N2.index a2)) (r1 (N1.index a1)) ∧
                  (∀ pt ∈ W_ov, (p1p1Coord (O.modPatch (r2 (N2.index a2))) (O.modPatch (r1 (N1.index a1))) pt.1, pt.2) ∈ w1.W) ∧
                  opModEqOn W_ov w2.rep.val (O.tauMod x (r2 (N2.index a2)) (r1 (N1.index a1)) w1.rep.val)) →
                h1GermAngularReadV1 (N2.line a2) x ha2 p2 hp2 (Quot.mk _ w2) =
                  O.rootTrans (r2 (N2.index a2)) (r1 (N1.index a1)) x
                    (O.modPatch (r2 (N2.index a2))).1 (O.modPatch (r2 (N2.index a2))).2 p2.1 *
                  h1GermAngularReadV1 (N1.line a1) x ha1 p1 hp1 (Quot.mk _ w1)))

end ProjectiveTwistorEinsteinGerms.Cards

end
