module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2c2a: Refinement Straightening Transfer, Sky-Incidence `opCompMod`
Domain Lemma, Biholomorphic Open Image, Tube Shrinking, and Module/Symplectization Helpers
(`T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):
1. Refinement sky-chart induction (B8) and transfer/shrinking of `H1ChosenStraighteningV1` from
   `(O, ref j)` to `(R, j)`;
2. Sky-incidence `AtlasMapsTo`, `Φ y_q = conjVec u_q`, and `opCompModDtgtV2`/`opCompModDsrcV2`
   membership from `Φ_std` on `Λ_0`;
3. Openness of biholomorphic image `χ '' U`, compact-ball conic tube mapping, `h4JointModuleFamilyV1`
   and `opStdModAct` congruence under `opModEqOn`, and joint analyticity of `f1ContactSymplect (Φ p) (c p)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2c2a: refinement straightening transfer, sky-incidence `opCompMod` lemma,
biholomorphic open image, compact-ball conic tube mapping, and module/symplectization helpers. -/
def T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1 : Prop :=
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  -- (1) Refinement sky-chart induction (B8)
  (∀ {ι : Type} {n : ℕ} {Lam : ℂ} {O : IndependentOperatorTuple ι}
      {R : IndependentOperatorTuple (Fin n)} {ref : Fin n → ι},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam R →
      IsOpFiniteRefinementV2 O R ref →
      (∀ a b : Fin n, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ R.UY a ∧ O.phiY (ref a) (ref b) y ∈ R.UY b} ∧
        R.phiY a b = O.phiY (ref a) (ref b)) →
      ∀ {ab1 ab2 : Bool} {q : ℂ × ℂ} {j : Fin n},
        AtlasInChart O.OY (O.Q 0 ab1 ab2 q) (ref j) →
        atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j) ∈ R.UY j →
        AtlasInChart R.OY (R.Q 0 ab1 ab2 q) j ∧
        atlasCoord R.phiY (R.Q 0 ab1 ab2 q) j = atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j)) ∧
  -- (2) Transfer `H1ChosenStraighteningV1` from `(O, ref j)` to `(R, j)` and shrink `(V, rZ, rTh)`
  ((∀ {ι : Type} {n : ℕ} {Lam : ℂ} {O : IndependentOperatorTuple ι}
      {R : IndependentOperatorTuple (Fin n)} {ref : Fin n → ι} {j : Fin n},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam R →
      IsOpFiniteRefinementV2 O R ref →
      (∀ a b : Fin n, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ R.UY a ∧ O.phiY (ref a) (ref b) y ∈ R.UY b} ∧
        R.phiY a b = O.phiY (ref a) (ref b)) →
      ∀ {q0 : ℂ × ℂ} {V : Set H3ModQ} {rZ rTh : ℝ}
        {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec},
        H1ChosenStraighteningV1 O 0 (ref j) q0 V rZ rTh phi_st straight iso isoInv →
        Set.MapsTo phi_st (h3Tube V rZ rTh) (R.UOp j) →
        (∀ q ∈ V, let σ := O.modPatch (ref j)
          AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∧
          atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∈ R.UY j) →
        H1ChosenStraighteningV1 R 0 j q0 V rZ rTh phi_st straight iso isoInv) ∧
   (∀ {ι : Type} {O : IndependentOperatorTuple ι} {j : ι}
      {q0 q0' : ℂ × ℂ} {V V' : Set H3ModQ} {rZ rTh rZ' rTh' : ℝ}
      {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec},
      H1ChosenStraighteningV1 O 0 j q0 V rZ rTh phi_st straight iso isoInv →
      IsOpen V' → IsPreconnected V' → (![q0'.1, q0'.2] : H3ModQ) ∈ V' → V' ⊆ V →
      0 < rZ' → rZ' ≤ rZ → 0 < rTh' → rTh' ≤ rTh →
      H1ChosenStraighteningV1 O 0 j q0' V' rZ' rTh' phi_st straight iso isoInv)) ∧
  -- (3) Sky-incidence `AtlasMapsTo`, `Φ y_q = conjVec u_q`, and `opCompModDtgtV2`/`opCompModDsrcV2`
  (∀ {n : ℕ} {Lam LamB : ℂ} {R R_bar : IndependentOperatorTuple (Fin n)}
      {J_rev : CalibratedAffineHom (Fin n) (Fin n)} {i j : Fin n},
      IsIndependentOperatorObjectV2 Lam R →
      IsIndependentOperatorObjectV2 Lam (conjOpTuple R_bar) →
      IsIndependentOperatorObjectV2 LamB R_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple R_bar)) (opToCalibratedAffine R) J_rev →
      J_rev.base 0 = 0 →
      J_rev.Vsrc i = (conjOpTuple R_bar).UY i →
      opCompDtgt (conjOpTuple R_bar) R J_rev i j = R.UOp j →
      ∀ {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ},
        (∀ pt ∈ R.UOp j, opCompPhaseMap (conjOpTuple R_bar) J_rev i j pt = f1ContactSymplect Φ c pt) →
        (∀ y ∈ R.UY j, c y ≠ 0) →
        ∀ {q0 q0b : ℂ × ℂ} {V_t V_sb : Set H3ModQ} {rZt rTht rZsb rThsb : ℝ} {U_sb : Set F1PhasePt}
          {phi_st phi_st_bar phiInv_st_bar : F1PhasePt → F1PhasePt}
          {straight straight_bar : F1ZSym → F1ZSym} {iso isoInv iso_bar isoInv_bar : OpModSec → OpModSec},
          H1ChosenStraighteningV1 R 0 j q0 V_t rZt rTht phi_st straight iso isoInv →
          H1ChosenStraighteningV1 R_bar 0 i q0b V_sb rZsb rThsb phi_st_bar straight_bar iso_bar isoInv_bar →
          (∀ z ∈ U_sb, phi_st_bar (phiInv_st_bar z) = z) →
          Set.MapsTo (fun pt => f1ContactSymplect Φ c (phi_st pt)) (h3Tube V_t rZt rTht) (f1ConjPhaseSet U_sb) →
          ∀ {q q_s : H3ModQ} {lam : ℂ}, q ∈ V_t → conjAng q_s ∈ V_sb → lam ≠ 0 →
            swapConjPhase (phiInv_st_bar (g5ConjPhasePt (f1ContactSymplect Φ c (phi_st (![0, q 0, q 1], ![1, 0, 0]))))) =
              (![0, q_s 0, q_s 1], ![lam, 0, 0]) →
            let Rbar := conjOpTuple R_bar
            let σ := Rbar.modPatch i; let τ := R.modPatch j
            let y_q := atlasCoord R.phiY (R.Q 0 τ.1 τ.2 (q 0, q 1)) j
            let u_q := atlasCoord R_bar.phiY (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2 ((conjAng q_s) 0, (conjAng q_s) 1)) i
            Φ y_q = conjVec u_q ∧
            AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f
              (Rbar.Q 0 σ.1 σ.2 (q_s 0, q_s 1)) (R.Q 0 τ.1 τ.2 (q 0, q 1)) ∧
            (∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ opCompModDtgtV2 Rbar R J_rev i j ∧
              ((q_s 0, q_s 1), t) ∈ opCompModDsrcV2 Rbar R J_rev i j)) ∧
  -- (4) Biholomorphic open image & compact-ball conic tube mapping
  ((∀ {V_t V_s U : Set H3ModQ}, IsOpen V_t → IsOpen V_s → IsOpen U → U ⊆ V_t →
      ∀ {χ χInv : H3ModQ → H3ModQ}, AnalyticOnNhd ℂ χ V_t → AnalyticOnNhd ℂ χInv V_s →
        (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q) → IsOpen (χ '' U)) ∧
   (∀ {V_t V_s : Set H3ModQ} {rZ_t rTh_t rZ_s rTh_s : ℝ},
      IsOpen V_s → 0 < rZ_t → 0 < rTh_t → 0 < rZ_s → 0 < rTh_s →
      ∀ {Φ : F1PhasePt → F1PhasePt}, ContinuousOn Φ (h3Tube V_t rZ_t rTh_t) →
        (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2)) →
        ∀ {q_c : H3ModQ} {r : ℝ}, 0 < r → Metric.closedBall q_c r ⊆ V_t →
          (∀ q ∈ Metric.closedBall q_c r, Φ (![0, q 0, q 1], ![1, 0, 0]) ∈ h3Tube V_s rZ_s rTh_s) →
          ∃ rZ2 rTh2 : ℝ, 0 < rZ2 ∧ rZ2 ≤ rZ_t ∧ 0 < rTh2 ∧ rTh2 ≤ rTh_t ∧
            Set.MapsTo Φ (h3Tube (Metric.ball q_c r) rZ2 rTh2) (h3Tube V_s rZ_s rTh_s))) ∧
  -- (5) Module congruence (`h4JointModuleFamilyV1` & `opStdModAct`) and joint analyticity of `f1ContactSymplect`
  ((∀ {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {V : Set H3ModQ} {d : ℤ} {v₁ v₂ : H1PassiveParameterV1 k → OpModSec},
      IsOpen Ω → IsOpen V → h4JointModuleFamilyV1 Ω V d v₁ →
      (∀ p ∈ Ω, opModEqOn (h1SymbolCone V) (v₁ p) (v₂ p)) → h4JointModuleFamilyV1 Ω V d v₂) ∧
   (∀ {V : Set H3ModQ}, IsOpen V → ∀ (m d : ℤ) (P : F1ZSym) {v₁ v₂ : OpModSec},
      opModEqOn (h1SymbolCone V) v₁ v₂ → opModEqOn (h1SymbolCone V) (opStdModAct m d P v₁) (opStdModAct m d P v₂)) ∧
   (∀ {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {y_c : P9Pt} {r_0 r_tgt : ℝ} {U : Set F1PhasePt}
      {Φ : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ},
      IsOpen Ω → r_tgt < r_0 → U ⊆ h2ConicTube (p9ToH2Pt y_c) r_tgt →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2) (Ω ×ˢ Metric.ball y_c r_0) →
      (∀ p ∈ Ω, ∀ y ∈ Metric.ball y_c r_0, c p y ≠ 0 ∧ ∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => f1ContactSymplect (Φ x.1) (c x.1) x.2) (Ω ×ˢ U)))

end ProjectiveTwistorEinsteinGerms.Cards

end
