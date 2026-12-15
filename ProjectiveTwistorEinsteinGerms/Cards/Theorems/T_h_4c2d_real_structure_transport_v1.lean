module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1

/-!
# Appendix H.4 Block C2d: Unconditional Lorentz Real-Structure Transport & Uniqueness on
Arbitrary Independent Operator Objects (`T_h_4c2d_real_structure_transport_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) establishing
unconditional transport and H.4 uniqueness of coupled Lorentz real structures `(J, T, Z, j)`
across arbitrary independent operator objects `O1, O2` (with ZERO flat-object restriction and
ZERO `h4HasOrder0SymbolLaw` hypothesis, manuscript H.4 L4760 & G.5 L4508–4530):

1. **Antilinear conjugation functoriality**: `f1ZConj` preserves `g5IsNormalizedUnitary` and
   commutes with `g5Ad`; `opModSecConj` preserves `opModIsAnalytic` and conjugates `O.modAct 0`
   to `(conjOpTuple O).modAct 0`.
2. **Unconditional operator real-structure transport**: transporting `(J1, J1_c, Z1, Z1_c)` along
   comparison maps `(k, kInv)` and `(k_c, k_cInv)` (with arbitrary normalized unitary roundtrip
   defects `U_c, V`, specializing to literal inverses `U_c = V = 1`) via
   `J2 := k_c ∘ J1 ∘ conj ∘ kInv ∘ conj` and `J2_c := k ∘ J1_c ∘ conj ∘ k_cInv ∘ conj` yields the
   exact operator square `J2_c ∘ conj ∘ J2 ∘ conj = Ad(Z2)` with normalized unitary
   `Z2 = k(J1_c(conj U_c)) * k(Z1) * V` (reducing to `g5SatisfiesRealSquare` with `k(Z1), k_c(Z1_c)`
   for literal inverses), plus pairwise overlap descent `T2`.
3. **Unconditional framed module real-structure transport**: on arbitrary independent operator
   objects `O1, O2`, transporting `(j1, j1_c)` via
   `j2 := F_c ∘ j1 ∘ conj ∘ FInv ∘ conj` and `j2_c := F ∘ j1_c ∘ conj ∘ F_cInv ∘ conj` on actual
   conic open common windows where `F_c` cancels produces analytic `ℂ`-linear `J2`/`J2_c`-semilinear
   maps obeying the all-degree real module square
   `j2_c (conj (j2 (conj w))) = O2.modAct 0 j Z2 w` (literally `(F j_c F_c⁻¹)(F_c j F⁻¹) = k(Z1)`
   when `U_c = V = 1`).
4. **H.4 uniqueness & prescribed real-structure identification**: if ANY prescribed real structure
   `(J2', J2'_c, Z2', j2', j2'_c)` on `O2` relates to `(J2, J2_c, Z2, j2, j2_c)` via normalized
   unitaries `(P, P_c)` (`J2' = Ad(P_c) ∘ J2`, `J2'_c = Ad(P) ∘ J2_c`, `j2' = P_c · j2`,
   `j2'_c = P · j2_c`), then on every conic open `U2` H.4 normalized unitary
   uniqueness forces `Z2' = P * J2_c(conj P_c) * Z2`, the all-degree module square of `j2'` matches
   `Z2'`, `j2'` and `j2` agree on degree-0 root germs in `H1RootGermV1` and degree-0 principal
   symbols (preserving the prescribed frame), and real Lorentz spin labels satisfy
   `IsRealLorentzSpin A ↔ spinConj A = A`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2d: unconditional Lorentz real-structure transport along operator/module
comparisons and H.4 uniqueness identification on arbitrary independent operator objects. -/
def T_h_4c2d_real_structure_transport_v1 : Prop :=
  -- (1) Antilinear conjugation functoriality for `f1ZConj` and `opModSecConj`.
  ((∀ (U : Set F1PhasePt) (P : F1ZSym),
      g5IsNormalizedUnitary U P → g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj P)) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (T P : F1ZSym),
      f1ZIsAnalytic 0 U T → f1ZIsAnalytic m U P →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (g5Ad T m P)) (g5Ad (f1ZConj T) m (f1ZConj P))) ∧
   (∀ (d : ℤ) (W : Set ((ℂ × ℂ) × ℂ)) (v : OpModSec),
      opModIsAnalytic d W v → opModIsAnalytic d (opConjModDom W) (opModSecConj v)) ∧
   (∀ {ι : Type} (O : IndependentOperatorTuple ι) (i : ι) (P : F1ZSym) (v : OpModSec),
      (conjOpTuple O).modAct 0 i P v =
        opModSecConj (O.modAct 0 i (f1ZConj P) (opModSecConj v)))) ∧
  -- (2) Unconditional operator real-structure transport (unitary-roundtrip & literal-inverse square,
  --     plus pairwise overlap descent).
  ((∀ (U1 U1c U2 : Set F1PhasePt)
      (ΦJ1 ΦJ1c Φk ΦkInv : F1PhasePt → F1PhasePt)
      (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 U_c V : F1ZSym),
      Set.MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c) →
      Set.MapsTo Φk U2 U1 →
      f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)) →
      f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)) →
      f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)) →
      g5IsNormalizedUnitary U1 Z1 →
      g5IsNormalizedUnitary U1c U_c →
      g5IsNormalizedUnitary U2 V →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P →
        f1ZEqOn U1 (J1_c (f1ZConj (J1 (f1ZConj P)))) (g5Ad Z1 m P)) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1c Q →
        f1ZEqOn U1c (k_cInv (k_c Q)) (g5Ad U_c m Q)) →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P →
        f1ZEqOn U2 (k (kInv P)) (g5Ad V m P)) →
      let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
      let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
      let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V
      g5IsNormalizedUnitary U2 Z2 ∧
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P →
        f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj P)))) (g5Ad Z2 m P)) ∧
   (∀ (U1 U1c U2 U2c : Set F1PhasePt)
      (ΦJ1 ΦJ1c Φk ΦkInv Φkc : F1PhasePt → F1PhasePt)
      (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 Z1_c : F1ZSym),
      Set.MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c) →
      Set.MapsTo Φk U2 U1 →
      Set.MapsTo Φkc U2c U1c →
      f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)) →
      f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)) →
      f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)) →
      f1IsLocalOpMap U1c U2c k_c (fun f q => f (Φkc q)) →
      g5SatisfiesRealSquare U1 U1 U1c J1 J1_c Z1 Z1_c →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1c Q → f1ZEqOn U1c (k_cInv (k_c Q)) Q) →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P → f1ZEqOn U2 (k (kInv P)) P) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1 Q → f1ZEqOn U1 (kInv (k Q)) Q) →
      let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
      let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
      g5SatisfiesRealSquare U2 U2 U2c J2 J2_c (k Z1) (k_c Z1_c)) ∧
   (∀ (U2_j U1_j U1_i U1_cj U1_ci U2_cj U2_ci : Set F1PhasePt)
      (Φ_o1 Φ_o1c Φ_o2c Φ_kj Φ_J1i Φ_J1j Φ_kci Φ_kcj : F1PhasePt → F1PhasePt)
      (phi2_ij phi1_ij phi1_cicj phi2_cicj kInv_i kInv_j J1_i J1_j k_ci k_cj : F1ZSym → F1ZSym)
      (uTi uT1 uTk : F1ZSym),
      Set.MapsTo Φ_J1i U1_ci (f1ConjPhaseSet U1_i) →
      Set.MapsTo Φ_kci U2_ci U1_ci →
      f1IsLocalOpMap U1_j U1_i phi1_ij (fun f q => f (Φ_o1 q)) →
      f1IsLocalOpMap U1_cj U1_ci phi1_cicj (fun f q => f (Φ_o1c q)) →
      f1IsLocalOpMap U2_cj U2_ci phi2_cicj (fun f q => f (Φ_o2c q)) →
      f1IsLocalOpMap U2_j U1_j kInv_j (fun f q => f (Φ_kj q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1_i) U1_ci J1_i (fun f q => f (Φ_J1i q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1_j) U1_cj J1_j (fun f q => f (Φ_J1j q)) →
      f1IsLocalOpMap U1_ci U2_ci k_ci (fun f q => f (Φ_kci q)) →
      f1IsLocalOpMap U1_cj U2_cj k_cj (fun f q => f (Φ_kcj q)) →
      g5IsNormalizedUnitary U1_i uTi →
      g5IsNormalizedUnitary U1_ci uT1 →
      g5IsNormalizedUnitary U2_ci uTk →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2_j P →
        f1ZEqOn U1_i (kInv_i (phi2_ij P)) (g5Ad uTi m (phi1_ij (kInv_j P)))) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U1_j) Q →
        f1ZEqOn U1_ci (J1_i (f1ZConj (phi1_ij (f1ZConj Q)))) (g5Ad uT1 m (phi1_cicj (J1_j Q)))) →
      (∀ (m : ℤ) (R : F1ZSym), f1ZIsAnalytic m U1_cj R →
        f1ZEqOn U2_ci (k_ci (phi1_cicj R)) (g5Ad uTk m (phi2_cicj (k_cj R)))) →
      let J2_i : F1ZSym → F1ZSym := fun P => k_ci (J1_i (f1ZConj (kInv_i (f1ZConj P))))
      let J2_j : F1ZSym → F1ZSym := fun P => k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P))))
      let T2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k_ci (J1_i (f1ZConj uTi))) (k_ci uT1)) uTk
      g5IsNormalizedUnitary U2_ci T2 ∧
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U2_j) P →
        f1ZEqOn U2_ci (J2_i (f1ZConj (phi2_ij (f1ZConj P)))) (g5Ad T2 m (phi2_cicj (J2_j P))))) ∧
  -- (3) Unconditional framed module real-structure transport on arbitrary independent operator
  --     objects `O1, O2` via `(F j_c F_c⁻¹)(F_c j F⁻¹) = F(j_c j) F⁻¹ = k(Z)` (with general
  --     normalized unitary roundtrip defects `U_c, V` and literal-inverse corollary).
  (∀ {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (i ci : ι) (j cj : κ)
      (U1 U1c U2 U2c : Set F1PhasePt)
      (W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ))
      (ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv : F1PhasePt → F1PhasePt)
      (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 U_c V : F1ZSym)
      (j1 j1_c F FInv F_c F_cInv : OpModSec → OpModSec),
      OpIsLocallyStandardModuleAtV2 O1 0 →
      OpIsLocallyStandardModuleAtV2 O2 0 →
      OpModDomLiftsInto O1 0 i U1 W1 →
      OpModDomLiftsInto O1 0 ci U1c W1c →
      OpModDomLiftsInto O2 0 j U2 W2 →
      OpModDomLiftsInto O2 0 cj U2c W2c →
      f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)) →
      f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)) →
      f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)) →
      f1IsLocalOpMap U2c U1c k_cInv (fun f q => f (ΦkcInv q)) →
      g5IsNormalizedUnitary U1 Z1 →
      g5IsNormalizedUnitary U1c U_c →
      g5IsNormalizedUnitary U2 V →
      -- Semilinearity of `j1, j1_c, F, FInv, F_c, F_cInv` on the common conic windows.
      h4IsOpModSemiOn (f1ConjPhaseSet U1) (opConjModDom W1) W1c
        ((conjOpTuple O1).modAct 0 i) (O1.modAct 0 ci) J1 j1 →
      h4IsOpModSemiOn (f1ConjPhaseSet U1c) (opConjModDom W1c) W1
        ((conjOpTuple O1).modAct 0 ci) (O1.modAct 0 i) J1_c j1_c →
      h4IsOpModSemiOn U1 W1 W2 (O1.modAct 0 i) (O2.modAct 0 j) k F →
      h4IsOpModSemiOn U2 W2 W1 (O2.modAct 0 j) (O1.modAct 0 i) kInv FInv →
      h4IsOpModSemiOn U1c W1c W2c (O1.modAct 0 ci) (O2.modAct 0 cj) k_c F_c →
      h4IsOpModSemiOn U2c W2c W1c (O2.modAct 0 cj) (O1.modAct 0 ci) k_cInv F_cInv →
      -- Source module square and unitary-roundtrip cancellations on `(W1, W1c, W2)`.
      (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W1 v →
        opModEqOn W1 (j1_c (opModSecConj (j1 (opModSecConj v)))) (O1.modAct 0 i Z1 v)) →
      (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W1c v →
        opModEqOn W1c (F_cInv (F_c v)) (O1.modAct 0 ci U_c v)) →
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
        opModEqOn W2 (F (FInv w)) (O2.modAct 0 j V w)) →
      let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
      let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
      let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V
      let j2 : OpModSec → OpModSec := fun w => F_c (j1 (opModSecConj (FInv (opModSecConj w))))
      let j2_c : OpModSec → OpModSec := fun w => F (j1_c (opModSecConj (F_cInv (opModSecConj w))))
      h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c
        ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2 ∧
      h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2
        ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c ∧
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
        opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w))) ∧
  -- (4) H.4 uniqueness & identification of transported real structure with any prescribed real
  --     structure `(J2', J2'_c, Z2', j2', j2'_c)` on `O2`, preserving degree-0 root germs / frame
  --     and real Lorentz spin / exchange labels.
  ((∀ {κ : Type} (O2 : IndependentOperatorTuple κ) (j cj : κ)
      (U2 U2c : Set F1PhasePt) (W2 W2c : Set ((ℂ × ℂ) × ℂ))
      (ΦJ2 ΦJ2c : F1PhasePt → F1PhasePt)
      (J2 J2_c J2' J2'_c : F1ZSym → F1ZSym) (Z2 Z2' P P_c : F1ZSym)
      (j2 j2_c j2' j2'_c : OpModSec → OpModSec),
      OpIsLocallyStandardModuleAtV2 O2 0 →
      (hL2 : OpModDomLiftsInto O2 0 j U2 W2) →
      (hL2c : OpModDomLiftsInto O2 0 cj U2c W2c) →
      Set.MapsTo ΦJ2c U2 (f1ConjPhaseSet U2c) →
      f1IsLocalOpMap (f1ConjPhaseSet U2) U2c J2 (fun f q => f (ΦJ2 q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U2c) U2 J2_c (fun f q => f (ΦJ2c q)) →
      g5IsNormalizedUnitary U2 Z2 →
      g5IsNormalizedUnitary U2 Z2' →
      g5IsNormalizedUnitary U2 P →
      g5IsNormalizedUnitary U2c P_c →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U2 Q →
        f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj Q)))) (g5Ad Z2 m Q)) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U2 Q →
        f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q)))) (g5Ad Z2' m Q)) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U2) Q →
        f1ZEqOn U2c (J2' Q) (g5Ad P_c m (J2 Q))) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U2c) Q →
        f1ZEqOn U2 (J2'_c Q) (g5Ad P m (J2_c Q))) →
      h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c
        ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2 →
      h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2
        ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c →
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
        opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w)) →
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d (opConjModDom W2) w →
        opModEqOn W2c (j2' w) (O2.modAct 0 cj P_c (j2 w))) →
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d (opConjModDom W2c) w →
        opModEqOn W2 (j2'_c w) (O2.modAct 0 j P (j2_c w))) →
      let Z_coc : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2
      g5IsNormalizedUnitary U2 Z_coc ∧
      f1ZEqOn U2 Z2' Z_coc ∧
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
        opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w)))) (O2.modAct 0 j Z2' w)) ∧
      (∀ (w : H1SymbolSection (opConjModDom W2)) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W2c)
        (hj2 : opModIsAnalytic 0 W2c (j2 w.val)) (hj2' : opModIsAnalytic 0 W2c (j2' w.val)),
        (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := cj) (p := p))
          ⟨U2c, W2c, hL2c, hp, ⟨j2' w.val, hj2'⟩⟩ :
          H1RootGermV1 O2 0 cj p) =
          Quot.mk _ ⟨U2c, W2c, hL2c, hp, ⟨j2 w.val, hj2⟩⟩ ∧
        opModPrincipal 0 (j2' w.val) p.1 p.2 = opModPrincipal 0 (j2 w.val) p.1 p.2)) ∧
   (∀ A : FullSpinGroup.Spin,
      (IsRealLorentzSpin A ↔ spinConj A = A) ∧
      spinConj (spinConj A) = A ∧
      IsRealLorentzSpin 1 ∧
      IsRealLorentzSpin FullSpinGroup.central))

end ProjectiveTwistorEinsteinGerms.Cards

end
