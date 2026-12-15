module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2: Universal Sheaf-Local `Λ_0`-Intertwiner, Order-Shift Invariance,
Framed Module Rigidity, and Concrete Anti-Vacuity Witnesses (`T_h_4b2_intertwiner_and_witnesses_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing:

1. **Exact linear/translation module pullbacks and `h4GermStdModAct` order-shift invariance**:
   `h4LinearBaseOp`, `h4LinearModPull`, `h4TransModPull`, and order-independent evaluation of
   `h4GermStdModAct` against `opStdModAct m d`.
2. **Universal sheaf-local `Λ_0`-preserving module intertwiner and framed uniqueness**:
   for any holomorphic family of `h3Lambda0Set`-preserving homogeneous symplectomorphisms `Φ μ`
   with base map `χ μ`, fiber scaling `lam μ`, half-form root `J μ`, and sheaf-local quantization
   `ψ μ`, produces a sheaf-local `ψ μ`-semilinear invertible filtered analytic module intertwiner
   `(τ μ, τInv μ)` on `OpModSec` with exact principal symbol `J μ`, joint holomorphy, uniform
   Gevrey-1 bounds, and uniqueness up to constant / global `H⁰(ℙ¹ × ℙ¹, 𝒪) = ℂ` framed rigidity.
3. **Concrete nontrivial anti-vacuity witnesses for Theorem H.4**:
   - **(3a)** Flat `Λ = 0` independent operator object `O_flat : IndependentOperatorTuple P1P1Chart`
     satisfying `IsIndependentOperatorObjectV2 0 O_flat`, `h4HasOrder0SymbolLaw O_flat`,
     `h4IsDarbouxCalibratedAffine`, exact `OOp`/`O3Op`/`O4Op` phase-tube characterizations, and
     `IsCalibratedAffinePhysicalArrow` for `idCalibratedAffineHom (opToCalibratedAffine O_flat)`
     with both `1` and `FullSpinGroup.central`.
   - **(3b)** Nontrivial twisted independent operator object `O_twist` (`opToCalibratedAffine O_twist
     = opToCalibratedAffine O_flat`, `IsIndependentOperatorObjectV2 0 O_twist`,
     `h4HasOrder0SymbolLaw O_twist`, and `COp ≠ f1ZOne` witnessed at drop `-1`).
   - **(3c)** Full-spin central distinction `(-1, -1) ≠ (1, 1)` on `O_flat`: both
     `h4IdOpComparison O_flat 1` and `h4IdOpComparison O_flat FullSpinGroup.central` satisfy
     `IsOpPhysicalComparisonV2`, and `¬ OpPhysicalHomEquivV2` between them.
   - **(3d)** Point-displacing moving physical comparison `c_mov` on `O_flat` satisfying
     `IsOpPhysicalComparisonV2` with `c_mov.affHom.base 0 ≠ 0`.
   - **(3e)** Concrete coupled Lorentz reality involution `IsOpRealStructureV2` on `O_flat` with
     `chartSwap (a, b) = (b, a)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2: linear/translation module pullbacks, `h4GermStdModAct` order-shift
invariance, universal sheaf-local `Λ_0`-intertwiner + framed rigidity, and concrete flat/twisted/
spin/moving/real witnesses for `IsIndependentOperatorObjectV2`, `h4HasOrder0SymbolLaw`,
`IsOpPhysicalComparisonV2`, and `IsOpRealStructureV2`. -/
def T_h_4b2_intertwiner_and_witnesses_v1 : Prop :=
  -- (1) Linear/translation module pullbacks and order-shift invariance of h4GermStdModAct.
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
  -- (2) Universal sheaf-local Λ_0-preserving module intertwiner and uniqueness on connected domains.
  ((∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (Ω_μ : Set E_μ) (μ0 : E_μ) (V_src V_tgt : Set H3ModQ) (q0 : H3ModQ)
      (rZ_s rTh_s rZ_t rTh_t : ℝ)
      (Φ ΦInv : E_μ → F1PhasePt → F1PhasePt)
      (χ χInv : E_μ → H3ModQ → H3ModQ) (lam J : E_μ → H3ModQ → ℂ)
      (ψ ψInv : E_μ → F1ZSym → F1ZSym),
      IsOpen Ω_μ → μ0 ∈ Ω_μ →
      IsOpen V_src → IsPreconnected V_src →
      IsOpen V_tgt → IsPreconnected V_tgt → q0 ∈ V_tgt →
      0 < rZ_s → 0 < rTh_s → 0 < rZ_t → 0 < rTh_t →
      AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ p.1 p.2)
        (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t) →
      AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => ΦInv p.1 p.2)
        (Ω_μ ×ˢ h3Tube V_src rZ_s rTh_s) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χInv p.1 p.2) (Ω_μ ×ˢ V_src) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam p.1 p.2) (Ω_μ ×ˢ V_tgt) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J p.1 p.2) (Ω_μ ×ˢ V_tgt) →
      (∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt,
        χ μ q ∈ V_src ∧ χInv μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
        (J μ q) ^ 2 =
          (fderiv ℂ (fun w => χ μ w 0) q ![1, 0] * fderiv ℂ (fun w => χ μ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ μ w 0) q ![0, 1] * fderiv ℂ (fun w => χ μ w 1) q ![1, 0])) →
      (∀ μ ∈ Ω_μ,
        Set.MapsTo (Φ μ) (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ∧
        (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ΦInv μ (Φ μ pt) = pt) ∧
        (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
          Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
        (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
          Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) →
      (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) (ψ μ) (Φ μ)) →
      (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) (ψInv μ) (ΦInv μ)) →
      (∀ μ ∈ Ω_μ, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
        Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) →
      (∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E_μ → F1ZSym),
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
        (∀ μ ∈ Ω_μ, Set.MapsTo (Φ μ) V2 V1) →
        h2FamilyIsAnalytic m Ω_μ V1 P → h2FamilyIsAnalytic m Ω_μ V2 (fun μ => ψ μ (P μ))) →
      (∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E_μ → F1ZSym),
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
        (∀ μ ∈ Ω_μ, Set.MapsTo (ΦInv μ) V1 V2) →
        h2FamilyIsAnalytic m Ω_μ V2 Q → h2FamilyIsAnalytic m Ω_μ V1 (fun μ => ψInv μ (Q μ))) →
      ∃ (Ω' : Set E_μ) (V_t' V_s' : Set H3ModQ) (rZ' rTh' : ℝ)
        (τ τInv : E_μ → OpModSec → OpModSec),
        IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
        IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧ V_t' ⊆ V_tgt ∧
        IsOpen V_s' ∧ IsPreconnected V_s' ∧ χ μ0 q0 ∈ V_s' ∧ V_s' ⊆ V_src ∧
        0 < rZ' ∧ rZ' ≤ rZ_t ∧ 0 < rTh' ∧ rTh' ≤ rTh_t ∧
        (∀ μ ∈ Ω', Set.MapsTo (χ μ) V_t' V_s') ∧
        (∀ μ ∈ Ω', Set.MapsTo (Φ μ) (h3Tube V_t' rZ' rTh') (h3Tube V_src rZ_s rTh_s)) ∧
        let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0}
        let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0}
        (∀ μ ∈ Ω',
          (∀ pt ∈ W_t, opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = J μ ![pt.1.1, pt.1.2]) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
            IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
            0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
            0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
            Set.MapsTo (χ μ) V2 V1 →
            Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
            let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
            let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
            h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
              h4GermStdModAct h4GermStdModAct (ψ μ) (τ μ)) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
            IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
            0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
            0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
            Set.MapsTo (χInv μ) V1 V2 →
            Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
            let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
            let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
            h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
              h4GermStdModAct h4GermStdModAct (ψInv μ) (τInv μ)) ∧
          (∀ (V1 V2 : Set H3ModQ),
            IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
            Set.MapsTo (χ μ) V2 V1 → Set.MapsTo (χInv μ) V1 V2 →
            let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
            let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
            (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
            (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w))) ∧
        (∀ d v, opModIsAnalytic d W_s v →
          ∀ r : ℕ, AnalyticOnNhd ℂ
            (fun p : E_μ × ((ℂ × ℂ) × ℂ) => τ p.1 v (d - (r : ℤ)) p.2.1 p.2.2) (Ω' ×ˢ W_t))) ∧
   -- Uniqueness of semilinear module intertwiners with identical principal symbol on a connected open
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
      ∀ d v, opModIsAnalytic d W_s v → opModEqOn W_t (F2 v) (F1 v))) ∧
  -- (3) Concrete nontrivial anti-vacuity witnesses for Theorem H.4 (#570, #572, #593).
  (∃ (O_flat O_twist : IndependentOperatorTuple P1P1Chart)
      (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
      (c_mov : OpPhysicalComparison P1P1Chart P1P1Chart)
      (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart)
      (JOp : P1P1Chart → F1ZSym → F1ZSym)
      (TOp : P1P1Chart → P1P1Chart → F1ZSym)
      (ZOp : P1P1Chart → F1ZSym)
      (jMod : P1P1Chart → OpModSec → OpModSec),
      -- (3a) Flat Λ = 0 independent operator object (Darboux, order-0 symbol law, exact overlap domains)
      IsIndependentOperatorObjectV2 0 O_flat ∧
      h4HasOrder0SymbolLaw O_flat ∧
      h4IsDarbouxCalibratedAffine (opToCalibratedAffine O_flat) ∧
      (∀ i j, O_flat.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O_flat.OY i j}) ∧
      (∀ i j k, O_flat.O3Op i j k =
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ O_flat.OY i j ∧
          O_flat.phiY i j (f1PhaseToContact q) ∈ O_flat.OY j k ∧
          f1PhaseToContact q ∈ O_flat.OY i k}) ∧
      (∀ i j k l, O_flat.O4Op i j k l =
        {q ∈ O_flat.O3Op i j k | q ∈ O_flat.O3Op i k l ∧ q ∈ O_flat.O3Op i j l ∧
          f1ContactSymplect (O_flat.phiY i j) (O_flat.cY i j) q ∈ O_flat.O3Op j k l}) ∧
      -- (3b) Twisted COp ≠ 1 independent operator object over the same calibrated affine object
      opToCalibratedAffine O_twist = opToCalibratedAffine O_flat ∧
      IsIndependentOperatorObjectV2 0 O_twist ∧
      h4HasOrder0SymbolLaw O_twist ∧
      (∃ i j k, ∃ q ∈ O_twist.O3Op i j k, O_twist.COp i j k (-1) q.1 q.2 ≠ 0) ∧
      -- (3c) Distinct full-spin identity comparisons (-1, -1) ≠ (1, 1)
      IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2 (h4IdOpComparison O_flat 1) ∧
      IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2
        (h4IdOpComparison O_flat FullSpinGroup.central) ∧
      ¬ OpPhysicalHomEquivV2 O_flat O_flat
        (h4IdOpComparison O_flat 1) (h4IdOpComparison O_flat FullSpinGroup.central) ∧
      -- (3d) Moving point-displacing physical comparison (base 0 ≠ 0)
      IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2 c_mov ∧
      c_mov.affHom.base 0 ≠ 0 ∧
      -- (3e) Coupled Lorentz reality involution with chartSwap (a, b) = (b, a)
      IsOpRealStructureV2 O_flat J_aff (fun p => (p.2, p.1)) JOp TOp ZOp jMod)

end ProjectiveTwistorEinsteinGerms.Cards

end
