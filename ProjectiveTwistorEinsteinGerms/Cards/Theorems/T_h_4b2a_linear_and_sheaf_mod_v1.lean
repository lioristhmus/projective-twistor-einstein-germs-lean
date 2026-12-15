module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2a: Linear/Translation Module Pullbacks, Order-Shift Invariance,
Framed Rigidity, Master Sheaf-Local Module Intertwiner, and Sheaf-Local/Conjugation Toolkit
(`T_h_4b2a_linear_and_sheaf_mod_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
linear/translation pullbacks, order-shift invariance, framed uniqueness (`T_h_4b2` Parts 1 & 2b),
`h4GermStdModAct` local algebra laws, master sheaf-local module intertwiner, and general
`f1IsSheafLocalOpMap` / `f1ZConj` analyticity toolkit for `S_h_4b2_intertwiner_and_witnesses_v1_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2a: `T_h_4b2` Parts (1) and (2b) verbatim, plus the general
`h4GermStdModAct` local module algebra & order-0 principal symbol law, master sheaf-local
module intertwiner, principal-1 endomorphism rigidity, and `f1IsSheafLocalOpMap` / `f1ZConj`
toolkit. -/
def T_h_4b2a_linear_and_sheaf_mod_v1 : Prop :=
  -- (1) Exact `T_h_4b2` Part (1): linear/translation pullbacks & `h4GermStdModAct` order-shift invariance.
  ((∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (lam0 J0 : ℂ),
      A.det ≠ 0 → lam0 ≠ 0 → J0 ≠ 0 →
      let M : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp M) (h4LinearBasePhase M) ∧
      ∀ (V_src V_tgt : Set H3ModQ) (rZ rTheta rZ' rTheta' : ℝ),
        IsOpen V_src → IsOpen V_tgt → 0 < rZ → 0 < rTheta → 0 < rZ' → 0 < rTheta' →
        Set.MapsTo (fun q : H3ModQ => A.mulVec q) V_tgt V_src →
        Set.MapsTo (h4LinearBasePhase M) (h3Tube V_tgt rZ rTheta) (h3Tube V_src rZ' rTheta') →
        (∀ d f, h3ModIsAnalytic d (h3ConeDom V_src) f →
          h3ModIsAnalytic d (h3ConeDom V_tgt) (h4LinearModPull A lam0 J0 f)) ∧
        (∀ m d P f, f1ZIsAnalytic m (h3Tube V_src rZ' rTheta') P →
          h3ModIsAnalytic d (h3ConeDom V_src) f →
          h3ModEqOn (h3ConeDom V_tgt)
            (h4LinearModPull A lam0 J0 (h3Act m P f))
            (h3Act m (h4LinearBaseOp M P) (h4LinearModPull A lam0 J0 f)))) ∧
   (∀ (q0 : H3ModQ) (V_src V_tgt : Set H3ModQ) (rZ rTheta : ℝ),
      IsOpen V_src → IsOpen V_tgt → 0 < rZ → 0 < rTheta →
      Set.MapsTo (fun q : H3ModQ => q + q0) V_tgt V_src →
      let a0 : H2ContactPt := (0, q0, fun _ => 0)
      (∀ d f, h3ModIsAnalytic d (h3ConeDom V_src) f →
        h3ModIsAnalytic d (h3ConeDom V_tgt) (h4TransModPull q0 f)) ∧
      (∀ m d P f, f1ZIsAnalytic m (h3Tube V_src rZ rTheta) P →
        h3ModIsAnalytic d (h3ConeDom V_src) f →
        h3ModEqOn (h3ConeDom V_tgt)
          (h4TransModPull q0 (h3Act m P f))
          (h3Act m (h2ContactTransOpLift a0 P) (h4TransModPull q0 f)))) ∧
   (∀ (V : Set H3ModQ) (rZ rTheta : ℝ) (W : Set ((ℂ × ℂ) × ℂ)) (m d : ℤ)
      (P : F1ZSym) (v : OpModSec),
      IsOpen V → 0 < rZ → 0 < rTheta →
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
      f1ZIsAnalytic m (h3Tube V rZ rTheta) P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P v) (opStdModAct m d P v))) ∧
  -- (2) Exact `T_h_4b2` Part (2b): uniqueness of semilinear module intertwiners on connected domains.
  (∀ (V_s V_t : Set H3ModQ) (rZ rTheta : ℝ) (ψ : F1ZSym → F1ZSym)
      (F1 F2 F1Inv : OpModSec → OpModSec),
      IsOpen V_s → IsPreconnected V_s → V_s.Nonempty →
      IsOpen V_t → 0 < rZ → 0 < rTheta →
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4IsOpModSemiOn (h3Tube V_s rZ rTheta) W_s W_t h4GermStdModAct h4GermStdModAct ψ F1 →
      h4IsOpModSemiOn (h3Tube V_s rZ rTheta) W_s W_t h4GermStdModAct h4GermStdModAct ψ F2 →
      (∀ d v, opModIsAnalytic d W_s v → opModEqOn W_s (F1Inv (F1 v)) v) →
      (∀ d w, opModIsAnalytic d W_t w →
        opModIsAnalytic d W_s (F1Inv w) ∧ opModEqOn W_t (F1 (F1Inv w)) w) →
      (∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 →
        opModEqOn W_t m1 m2 → opModEqOn W_s (F1Inv m1) (F1Inv m2)) →
      (∀ d (c : ℂ) w, opModIsAnalytic d W_t w →
        opModEqOn W_s (F1Inv (opModSmul c w)) (opModSmul c (F1Inv w))) →
      (∃ pt0 ∈ W_t, opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2 ≠ 0 ∧
        opModPrincipal 0 (F2 opModGen0) pt0.1 pt0.2 = opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2) →
      ∀ d v, opModIsAnalytic d W_s v → opModEqOn W_t (F2 v) (F1 v)) ∧
  -- (3) Complete local module algebra & order-0 principal symbol action law for `h4GermStdModAct`.
  (∀ (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
      IsOpen U → f1IsConic U →
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
      (∀ pt ∈ W, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U) →
      (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
        opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
        f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
        opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
      (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
      (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
      (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
          (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
      (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
          (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
      (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
      (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
        opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
          (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
      (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v))) ∧
      (∀ P v, f1ZIsAnalytic 0 U P → opModIsAnalytic 0 W v →
        ∀ pt ∈ W, opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
          f1Principal 0 P (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) * opModPrincipal 0 v pt.1 pt.2)) ∧
  -- (4) Master sheaf-local module intertwiner and principal-1 endomorphism rigidity.
  ((∀ (U_src U_tgt : Set F1PhasePt) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ))
      (Φ : F1PhasePt → F1PhasePt) (ψ : F1ZSym → F1ZSym) (u : OpModSec),
      IsOpen U_src → f1IsConic U_src → U_src ⊆ f1ConicSector →
      IsOpen U_tgt → f1IsConic U_tgt →
      IsOpen W_src → (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      IsOpen W_tgt → (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
      ContinuousOn Φ U_tgt →
      (∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) →
      Set.MapsTo Φ U_tgt U_src →
      f1IsSheafLocalOpMap U_src U_tgt ψ Φ →
      (∀ pt ∈ W_src, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_src) →
      (∀ pt ∈ W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_tgt) →
      (∀ pt ∈ W_tgt, ∃ q' : ℂ × ℂ, ∃ t' : ℂ,
        (q', t') ∈ W_src ∧ Φ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = (![0, q'.1, q'.2], ![t', 0, 0])) →
      opModIsAnalytic 0 W_tgt u →
      opModEqOn W_tgt (h4GermStdModAct (ψ g1OpP0) u) (fun _ _ _ => 0) →
      (∀ i : Fin 2, opModEqOn W_tgt (h4GermStdModAct (ψ (g1OpDq i)) u) (fun _ _ _ => 0)) →
      h4IsOpModSemiOn U_src W_src W_tgt h4GermStdModAct h4GermStdModAct ψ
        (fun v => h4GermStdModAct (ψ (fun d y p => v d (y 1, y 2) (p 0))) u) ∧
      opModEqOn W_tgt (h4GermStdModAct (ψ (fun d y p => opModGen0 d (y 1, y 2) (p 0))) u) u) ∧
   (∀ (W : Set ((ℂ × ℂ) × ℂ)) (T : OpModSec → OpModSec),
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
      (∀ (V : Set H3ModQ) (rZ rTh : ℝ),
        IsOpen V → 0 < rZ → 0 < rTh →
        let W0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
        W0 ⊆ W →
        h4IsOpModSemiOn (h3Tube V rZ rTh) W0 W0 h4GermStdModAct h4GermStdModAct id T) →
      (∀ pt ∈ W, opModPrincipal 0 (T opModGen0) pt.1 pt.2 = 1) →
      ∀ d v, opModIsAnalytic d W v → opModEqOn W (T v) v)) ∧
  -- (5) General sheaf-local operator composition, `T_f_8` coordinate-fixing rigidity, `f1ZConj`
  --     analyticity/algebra/sheaf-locality, and symbol/module analyticity helpers.
  ((∀ (D1 D2 D3 : Set F1PhasePt) (φ1 φ2 : F1ZSym → F1ZSym) (Φ1 Φ2 : F1PhasePt → F1PhasePt),
      IsOpen D2 → f1IsConic D2 →
      ContinuousOn Φ1 D2 →
      (∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2)) →
      Set.MapsTo Φ2 D3 D2 →
      f1IsSheafLocalOpMap D1 D2 φ1 Φ1 →
      f1IsSheafLocalOpMap D2 D3 φ2 Φ2 →
      f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q))) ∧
   (∀ (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      f1IsSheafLocalOpMap U U ψ id →
      (∀ i : Fin 3, f1ZEqOn U (ψ (f1ZCoordY i)) (f1ZCoordY i)) →
      ∀ (m : ℤ) (A : F1ZSym), f1ZIsAnalytic m U A → f1ZEqOn U (ψ A) A) ∧
   (∀ (D_src D_tgt : Set F1PhasePt) (φ : F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt),
      f1IsSheafLocalOpMap D_src D_tgt φ Φ →
      f1IsSheafLocalOpMap (f1ConjPhaseSet D_src) (f1ConjPhaseSet D_tgt)
        (fun P => f1ZConj (φ (f1ZConj P)))
        (fun q => (conjVec (Φ (conjVec q.1, conjVec q.2)).1,
          conjVec (Φ (conjVec q.1, conjVec q.2)).2))) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P)) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q))
        (f1ZProd m n (f1ZConj P) (f1ZConj Q))) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P)) (f1ZAdjoint m (f1ZConj P))) ∧
   (∀ (m : ℤ) (U V : Set F1PhasePt) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ U → f1ZIsAnalytic m U P → f1ZIsAnalytic m V P) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZEqOn U P Q → f1ZIsAnalytic m U Q) ∧
   (∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U →
      f1ZIsAnalytic 0 U f1ZOne ∧
      (∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i)) ∧
      (∀ i : Fin 3, f1ZIsAnalytic 1 U (f1ZCoordP i))) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q → f1ZIsAnalytic (m + n) U (f1ZProd m n P Q)) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m U (f1ZAdjoint m P)) ∧
   (∀ (U : Set F1PhasePt) (m n : ℤ) (P1 P2 Q1 Q2 : F1ZSym),
      IsOpen U → f1ZEqOn U P1 P2 → f1ZEqOn U Q1 Q2 →
      f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2)) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      f1InFiltration m U P →
      f1ZEqOn U (f1ZProd 0 m f1ZOne P) P ∧ f1ZEqOn U (f1ZProd m 0 P f1ZOne) P) ∧
   (f1ZAdjoint 0 f1ZOne = f1ZOne) ∧
   (∀ (W : Set ((ℂ × ℂ) × ℂ)) (f : ℂ × ℂ → ℂ),
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
      (∀ pt ∈ W, AnalyticAt ℂ f pt.1) →
      opModIsAnalytic 0 W (fun d q _ => if d = 0 then f q else 0)) ∧
   (∀ (W : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
      opModIsAnalytic 0 W opModGen0))

end ProjectiveTwistorEinsteinGerms.Cards

end
