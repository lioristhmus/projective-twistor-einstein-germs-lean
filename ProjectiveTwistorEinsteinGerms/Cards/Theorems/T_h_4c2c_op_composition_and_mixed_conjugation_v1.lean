module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

/-!
# Appendix H.4 Block C2c: Unconditional Operator/Module Composition, `R = Q * k^b(P)`
Equivalence Descent, and Mixed-Chart Unitary Conjugation `P = Y^* * P' * φ^t(X)`
(`T_h_4c2c_op_composition_and_mixed_conjugation_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
unconditional local operator and module composition laws for Theorem H.4 (with ZERO
`h4HasOrder0SymbolLaw` hypothesis):

1. **Operator composition**: `k^c = k^b ∘ k^a` is sheaf-local (`f1IsSheafLocalOpMap`),
   `U^c = k^b(U^a) * U^b` is normalized unitary and obeys both pairwise overlap descent and
   triple associator descent (`g5SatisfiesBothAssocDescent`) retaining all three associators.
2. **Equivalence descent (`R = Q * k^b(P)`)**: changing both representatives by normalized
   unitaries `P, Q` changes the composite by `R = Q * k^b(P)` obeying conjugation and the
   exact overlap compatibility `U^{c'} * φ^t(R_2) = R_1 * U^c`.
3. **Module composition**: `F^c = F^b ∘ F^a` preserves `h4IsOpModSemiOn`, module overlap
   descent with `U^c = k^b(U^a) * U^b`, and module equivalence descent with `R = Q * k^b(P)`.
4. **Mixed-chart unitary conjugation (`P = Y^* * P' * φ^t(X)`)**: passing from strict pullback
   representatives `(k_{A'}, F_{A'})`, `(k_{B'}, F_{B'})` linked by `P'` back to arbitrary
   representatives `(k_A, F_A)`, `(k_B, F_B)` linked by `X, Y` via the single normalized
   unitary `P = Y^* * P' * φ^t(X)` on both operators and modules.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: unconditional operator composition, `R = Q * k^b(P)` equivalence
descent, module composition, and mixed-chart unitary conjugation `P = Y^* * P' * φ^t(X)`. -/
def T_h_4c2c_op_composition_and_mixed_conjugation_v1 : Prop :=
  -- (1) Operator composition k^c = k^b ∘ k^a, U^c = k^b(U^a) * U^b, overlap & associator descent.
  (∀ (U_s1 U_s2 U_m1 U_m2 U_t1 U_t2 : Set F1PhasePt)
      (D_ov_s D_ov_m D_ov_t D3_s D3_m D3_t : Set F1PhasePt)
      (Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_m_12 φ_t_12 : F1PhasePt → F1PhasePt)
      (ka1 ka2 kb1 kb2 phiS phiM phiT : F1ZSym → F1ZSym)
      (Ua12 Ua23 Ua13 Ub12 Ub23 Ub13 Cs123 Cm123 Ct123 : F1ZSym),
      IsOpen U_s1 → f1IsConic U_s1 → IsOpen U_s2 → f1IsConic U_s2 →
      IsOpen U_m1 → f1IsConic U_m1 → IsOpen U_m2 → f1IsConic U_m2 →
      IsOpen U_t1 → f1IsConic U_t1 → IsOpen U_t2 → f1IsConic U_t2 →
      IsOpen D_ov_s → f1IsConic D_ov_s → D_ov_s ⊆ U_s1 →
      IsOpen D_ov_m → f1IsConic D_ov_m → D_ov_m ⊆ U_m1 →
      IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t1 →
      IsOpen D3_s → f1IsConic D3_s → D3_s ⊆ D_ov_s →
      IsOpen D3_m → f1IsConic D3_m → D3_m ⊆ D_ov_m →
      IsOpen D3_t → f1IsConic D3_t → D3_t ⊆ D_ov_t →
      Set.MapsTo Φ_a1 U_m1 U_s1 → Set.MapsTo Φ_a2 U_m2 U_s2 →
      Set.MapsTo Φ_b1 U_t1 U_m1 → Set.MapsTo Φ_b2 U_t2 U_m2 →
      Set.MapsTo φ_s_12 D_ov_s U_s2 → Set.MapsTo φ_m_12 D_ov_m U_m2 →
      Set.MapsTo φ_t_12 D_ov_t U_t2 →
      Set.MapsTo Φ_a1 D_ov_m D_ov_s → Set.MapsTo Φ_b1 D_ov_t D_ov_m →
      Set.MapsTo Φ_a1 D3_m D3_s → Set.MapsTo Φ_b1 D3_t D3_m →
      Set.MapsTo φ_t_12 D3_t U_t2 → Set.MapsTo (fun q => Φ_b2 (φ_t_12 q)) D3_t U_m2 →
      ContinuousOn Φ_a1 U_m1 →
      (∀ q ∈ U_m1, ∀ c : ℂ, c ≠ 0 → Φ_a1 (q.1, c • q.2) = ((Φ_a1 q).1, c • (Φ_a1 q).2)) →
      ContinuousOn Φ_a2 U_m2 →
      (∀ q ∈ U_m2, ∀ c : ℂ, c ≠ 0 → Φ_a2 (q.1, c • q.2) = ((Φ_a2 q).1, c • (Φ_a2 q).2)) →
      ContinuousOn Φ_b2 U_t2 →
      (∀ q ∈ U_t2, ∀ c : ℂ, c ≠ 0 → Φ_b2 (q.1, c • q.2) = ((Φ_b2 q).1, c • (Φ_b2 q).2)) →
      ContinuousOn φ_m_12 D_ov_m →
      (∀ q ∈ D_ov_m, ∀ c : ℂ, c ≠ 0 → φ_m_12 (q.1, c • q.2) = ((φ_m_12 q).1, c • (φ_m_12 q).2)) →
      f1IsSheafLocalOpMap U_s1 U_m1 ka1 Φ_a1 →
      f1IsSheafLocalOpMap U_s2 U_m2 ka2 Φ_a2 →
      f1IsSheafLocalOpMap U_m1 U_t1 kb1 Φ_b1 →
      f1IsSheafLocalOpMap U_m2 U_t2 kb2 Φ_b2 →
      f1IsSheafLocalOpMap U_s2 D_ov_s phiS φ_s_12 →
      f1IsSheafLocalOpMap U_m2 D_ov_m phiM φ_m_12 →
      f1IsSheafLocalOpMap U_t2 D_ov_t phiT φ_t_12 →
      g5IsNormalizedUnitary D_ov_m Ua12 →
      g5IsNormalizedUnitary U_m2 Ua23 →
      g5IsNormalizedUnitary D3_m Ua13 →
      g5IsNormalizedUnitary D_ov_t Ub12 →
      g5IsNormalizedUnitary U_t2 Ub23 →
      g5IsNormalizedUnitary D3_t Ub13 →
      f1ZIsAnalytic 0 D3_s Cs123 → f1ZIsAnalytic 0 D3_m Cm123 → f1ZIsAnalytic 0 D3_t Ct123 →
      (∀ V_s V_m, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
        IsOpen V_m → f1IsConic V_m → V_m ⊆ D_ov_m →
        Set.MapsTo (fun q => Φ_a2 (φ_m_12 q)) V_m V_s →
        ∀ m P, f1ZIsAnalytic m V_s P →
          f1ZEqOn V_m (ka1 (phiS P)) (g5Ad Ua12 m (phiM (ka2 P)))) →
      (∀ V_m V_t, IsOpen V_m → f1IsConic V_m → V_m ⊆ U_m2 →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t →
        Set.MapsTo (fun q => Φ_b2 (φ_t_12 q)) V_t V_m →
        ∀ m P, f1ZIsAnalytic m V_m P →
          f1ZEqOn V_t (kb1 (phiM P)) (g5Ad Ub12 m (phiT (kb2 P)))) →
      g5SatisfiesBothAssocDescent D3_m ka1 phiM Ua12 Ua23 Ua13 Cm123 Cs123 →
      g5SatisfiesBothAssocDescent D3_t kb1 phiT Ub12 Ub23 Ub13 Ct123 Cm123 →
      let kc1 := kb1 ∘ ka1
      let kc2 := kb2 ∘ ka2
      let Uc12 := f1ZProd 0 0 (kb1 Ua12) Ub12
      let Uc23 := f1ZProd 0 0 (kb2 Ua23) Ub23
      let Uc13 := f1ZProd 0 0 (kb1 Ua13) Ub13
      f1IsSheafLocalOpMap U_s1 U_t1 kc1 (Φ_a1 ∘ Φ_b1) ∧
      g5IsNormalizedUnitary D_ov_t Uc12 ∧
      (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t →
        Set.MapsTo (fun q => Φ_a2 (Φ_b2 (φ_t_12 q))) V_t V_s →
        Set.MapsTo (fun q => Φ_b2 (φ_t_12 q)) V_t U_m2 →
        (∀ q ∈ V_t, Φ_b2 (φ_t_12 q) = φ_m_12 (Φ_b1 q)) →
        ∀ m P, f1ZIsAnalytic m V_s P →
          f1ZEqOn V_t (kc1 (phiS P)) (g5Ad Uc12 m (phiT (kc2 P)))) ∧
      g5SatisfiesBothAssocDescent D3_t kc1 phiT Uc12 Uc23 Uc13 Ct123 Cs123) ∧
  -- (2) Equivalence descent R = Q * k^b(P) on operators and overlap units.
  (∀ (U_s U_m U_t U_m2 U_t2 D_ov_m D_ov_t : Set F1PhasePt)
      (Φ_a Φ_b Φ_b2 φ_m φ_t : F1PhasePt → F1PhasePt)
      (ka1 ka1' kb1 kb1' kb2 phiM phiT : F1ZSym → F1ZSym)
      (Ua12 Ua12' Ub12 Ub12' P1 P2 Q1 Q2 : F1ZSym),
      IsOpen U_s → f1IsConic U_s → IsOpen U_m → f1IsConic U_m → IsOpen U_t → f1IsConic U_t →
      IsOpen U_m2 → f1IsConic U_m2 → IsOpen U_t2 → f1IsConic U_t2 →
      IsOpen D_ov_m → f1IsConic D_ov_m → D_ov_m ⊆ U_m →
      IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t →
      Set.MapsTo Φ_a U_m U_s → Set.MapsTo Φ_b U_t U_m →
      Set.MapsTo Φ_b2 U_t2 U_m2 →
      Set.MapsTo φ_m D_ov_m U_m2 → Set.MapsTo φ_t D_ov_t U_t2 →
      Set.MapsTo Φ_b D_ov_t D_ov_m →
      f1IsSheafLocalOpMap U_s U_m ka1 Φ_a → f1IsSheafLocalOpMap U_s U_m ka1' Φ_a →
      f1IsSheafLocalOpMap U_m U_t kb1 Φ_b → f1IsSheafLocalOpMap U_m U_t kb1' Φ_b →
      f1IsSheafLocalOpMap U_m2 U_t2 kb2 Φ_b2 →
      f1IsSheafLocalOpMap U_m2 D_ov_m phiM φ_m → f1IsSheafLocalOpMap U_t2 D_ov_t phiT φ_t →
      g5IsNormalizedUnitary U_m P1 → g5IsNormalizedUnitary U_m2 P2 →
      g5IsNormalizedUnitary U_t Q1 → g5IsNormalizedUnitary U_t2 Q2 →
      g5IsNormalizedUnitary D_ov_m Ua12 → g5IsNormalizedUnitary D_ov_m Ua12' →
      g5IsNormalizedUnitary D_ov_t Ub12 → g5IsNormalizedUnitary D_ov_t Ub12' →
      (∀ V_s V_m, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s →
        IsOpen V_m → f1IsConic V_m → V_m ⊆ U_m →
        Set.MapsTo Φ_a V_m V_s →
        ∀ m A, f1ZIsAnalytic m V_s A → f1ZEqOn V_m (ka1' A) (g5Ad P1 m (ka1 A))) →
      (∀ V_m V_t, IsOpen V_m → f1IsConic V_m → V_m ⊆ U_m →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t →
        Set.MapsTo Φ_b V_t V_m →
        ∀ m B, f1ZIsAnalytic m V_m B → f1ZEqOn V_t (kb1' B) (g5Ad Q1 m (kb1 B))) →
      (∀ m B, f1ZIsAnalytic m U_m2 B → f1ZEqOn D_ov_t (kb1 (phiM B)) (g5Ad Ub12 m (phiT (kb2 B)))) →
      f1ZEqOn D_ov_m (f1ZProd 0 0 Ua12' (phiM P2)) (f1ZProd 0 0 P1 Ua12) →
      f1ZEqOn D_ov_t (f1ZProd 0 0 Ub12' (phiT Q2)) (f1ZProd 0 0 Q1 Ub12) →
      let R1 := f1ZProd 0 0 Q1 (kb1 P1)
      let R2 := f1ZProd 0 0 Q2 (kb2 P2)
      let Uc12 := f1ZProd 0 0 (kb1 Ua12) Ub12
      let Uc12' := f1ZProd 0 0 (kb1' Ua12') Ub12'
      g5IsNormalizedUnitary U_t R1 ∧
      (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_t (kb1' (ka1' A)) (g5Ad R1 m (kb1 (ka1 A)))) ∧
      f1ZEqOn D_ov_t (f1ZProd 0 0 Uc12' (phiT R2)) (f1ZProd 0 0 R1 Uc12)) ∧
  -- (3) Module composition F^c = F^b ∘ F^a, overlap descent with U^c, and equivalence with R.
  (∀ {ι₁ ι₂ ι₃ : Type} (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
      (O3 : IndependentOperatorTuple ι₃) (x1 x2 x3 : MPt)
      (i1 i2 : ι₁) (j1 j2 : ι₂) (l1 l2 : ι₃)
      (U_s U_m U_t : Set F1PhasePt) (W_s1 W_s2 W_m1 W_m2 W_t1 : Set ((ℂ × ℂ) × ℂ))
      (ka1 kb1 : F1ZSym → F1ZSym)
      (Fa1 Fa2 Fa1' Fb1 Fb2 Fb1' : OpModSec → OpModSec)
      (Ua12 Ub12 P1 Q1 : F1ZSym),
      OpIsLocallyStandardModuleAtV2 O2 x2 →
      OpIsLocallyStandardModuleAtV2 O3 x3 →
      OpModDomLiftsInto O2 x2 j1 U_m W_m1 →
      OpModDomLiftsInto O3 x3 l1 U_t W_t1 →
      f1ZIsAnalytic 0 U_m Ua12 → f1ZIsAnalytic 0 U_t Ub12 →
      f1ZIsAnalytic 0 U_m P1 → f1ZIsAnalytic 0 U_t Q1 →
      (∀ m A, f1ZIsAnalytic m U_s A → f1ZIsAnalytic m U_m (ka1 A)) →
      (∀ m A, f1ZIsAnalytic m U_m A → f1ZIsAnalytic m U_t (kb1 A)) →
      h4IsOpModSemiOn U_s W_s1 W_m1 (O1.modAct x1 i1) (O2.modAct x2 j1) ka1 Fa1 →
      h4IsOpModSemiOn U_m W_m1 W_t1 (O2.modAct x2 j1) (O3.modAct x3 l1) kb1 Fb1 →
      (∀ d m1 m2, opModIsAnalytic d W_m1 m1 → opModIsAnalytic d W_m1 m2 →
        opModEqOn W_m1 m1 m2 → opModEqOn W_t1 (Fb1' m1) (Fb1' m2)) →
      (∀ d v, opModIsAnalytic d W_s2 v →
        opModIsAnalytic d W_s1 (O1.tauMod x1 i1 i2 v) ∧
        opModIsAnalytic d W_m2 (Fa2 v) ∧
        opModIsAnalytic d W_m1 (O2.tauMod x2 j1 j2 (Fa2 v)) ∧
        opModEqOn W_m1 (Fa1 (O1.tauMod x1 i1 i2 v))
          (O2.modAct x2 j1 Ua12 (O2.tauMod x2 j1 j2 (Fa2 v)))) →
      (∀ d w, opModIsAnalytic d W_m2 w →
        opModIsAnalytic d W_t1 (O3.tauMod x3 l1 l2 (Fb2 w)) ∧
        opModEqOn W_t1 (Fb1 (O2.tauMod x2 j1 j2 w))
          (O3.modAct x3 l1 Ub12 (O3.tauMod x3 l1 l2 (Fb2 w)))) →
      (∀ d v, opModIsAnalytic d W_s1 v →
        opModIsAnalytic d W_m1 (Fa1' v) ∧
        opModEqOn W_m1 (Fa1' v) (O2.modAct x2 j1 P1 (Fa1 v))) →
      (∀ d w, opModIsAnalytic d W_m1 w →
        opModEqOn W_t1 (Fb1' w) (O3.modAct x3 l1 Q1 (Fb1 w))) →
      let Uc12 := f1ZProd 0 0 (kb1 Ua12) Ub12
      let R1 := f1ZProd 0 0 Q1 (kb1 P1)
      h4IsOpModSemiOn U_s W_s1 W_t1 (O1.modAct x1 i1) (O3.modAct x3 l1) (kb1 ∘ ka1) (Fb1 ∘ Fa1) ∧
      (∀ d v, opModIsAnalytic d W_s2 v →
        opModEqOn W_t1 (Fb1 (Fa1 (O1.tauMod x1 i1 i2 v)))
          (O3.modAct x3 l1 Uc12 (O3.tauMod x3 l1 l2 (Fb2 (Fa2 v))))) ∧
      (∀ d v, opModIsAnalytic d W_s1 v →
        opModEqOn W_t1 (Fb1' (Fa1' v)) (O3.modAct x3 l1 R1 (Fb1 (Fa1 v))))) ∧
  -- (4) Mixed-chart unitary conjugation P = Y^* * P' * φ^t(X) on operators and modules.
  (∀ {ι₂ : Type} (O2 : IndependentOperatorTuple ι₂) (x2 : MPt) (jA jB : ι₂)
      (U_s U_A U_B : Set F1PhasePt) (W_s W_A W_B : Set ((ℂ × ℂ) × ℂ))
      (Φ_t : F1PhasePt → F1PhasePt)
      (kA kA' kB kB' phiT : F1ZSym → F1ZSym)
      (FA FA' FB FB' : OpModSec → OpModSec)
      (X Y P' : F1ZSym),
      IsOpen U_s → f1IsConic U_s → IsOpen U_A → f1IsConic U_A → IsOpen U_B → f1IsConic U_B →
      Set.MapsTo Φ_t U_B U_A →
      f1IsSheafLocalOpMap U_A U_B phiT Φ_t →
      g5IsNormalizedUnitary U_A X → g5IsNormalizedUnitary U_B Y → g5IsNormalizedUnitary U_B P' →
      (∀ m A, f1ZIsAnalytic m U_s A → f1ZIsAnalytic m U_A (kA A) ∧ f1ZIsAnalytic m U_B (kB A) ∧
        f1ZEqOn U_A (kA' A) (g5Ad X m (kA A)) ∧
        f1ZEqOn U_B (kB' A) (g5Ad Y m (kB A)) ∧
        f1ZEqOn U_B (kB' A) (g5Ad P' m (phiT (kA' A)))) →
      OpIsLocallyStandardModuleAtV2 O2 x2 →
      OpModDomLiftsInto O2 x2 jA U_A W_A →
      OpModDomLiftsInto O2 x2 jB U_B W_B →
      OpModOvPair O2 x2 jB jA W_A W_B →
      U_B ⊆ O2.OOp jB jA →
      Set.MapsTo (f1ContactSymplect (O2.phiY jB jA) (O2.cY jB jA)) U_B U_A →
      (∀ m Q, f1ZIsAnalytic m U_A Q → f1ZEqOn U_B (phiT Q) (O2.phiOp jB jA Q)) →
      (∀ d v, opModIsAnalytic d W_s v →
        opModIsAnalytic d W_A (FA v) ∧ opModIsAnalytic d W_A (FA' v) ∧ opModIsAnalytic d W_B (FB v) ∧
        opModEqOn W_A (FA' v) (O2.modAct x2 jA X (FA v)) ∧
        opModEqOn W_B (FB' v) (O2.modAct x2 jB Y (FB v)) ∧
        opModEqOn W_B (FB' v) (O2.modAct x2 jB P' (O2.tauMod x2 jB jA (FA' v)))) →
      let P := f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Y) P') (phiT X)
      g5IsNormalizedUnitary U_B P ∧
      (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_B (kB A) (g5Ad P m (phiT (kA A)))) ∧
      (∀ d v, opModIsAnalytic d W_s v →
        opModEqOn W_B (FB v) (O2.modAct x2 jB P (O2.tauMod x2 jB jA (FA v)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
