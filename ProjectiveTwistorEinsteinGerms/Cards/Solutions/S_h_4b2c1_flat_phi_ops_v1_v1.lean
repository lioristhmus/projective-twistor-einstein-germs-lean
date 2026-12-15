module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c1_flat_phi_ops_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2c1 (`S_h_4b2c1_flat_phi_ops_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private abbrev f1Proj (k : Fin 3) : F1Coord →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k

/-! ### Section 0: Convenience Accessors for `T_h_4b2a` -/

private lemma h4b2c_part1a (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (lam0 J0 : ℂ)
    (hA0 : A.det ≠ 0) (hlam : lam0 ≠ 0) (hJ : J0 ≠ 0) :
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp M) (h4LinearBasePhase M) :=
  (hA.1.1 A lam0 J0 hA0 hlam hJ).1

private lemma h4b2c_sheafLocal_comp (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D1 D2 D3 : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2o : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (hφ1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (hφ2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) :=
  hA.2.2.2.2.1 D1 D2 D3 φ1 φ2 Φ1 Φ2 hD2o hD2c hΦ1_cont hΦ1_hom hΦ2_maps hφ1 hφ2

private lemma h4b2c_sheafLocal_id_of_fix_Y (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hUsub : U ⊆ f1ConicSector)
    (hψ : f1IsSheafLocalOpMap U U ψ id)
    (hFixY : ∀ i : Fin 3, f1ZEqOn U (ψ (f1ZCoordY i)) (f1ZCoordY i))
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (ψ P) P :=
  hA.2.2.2.2.2.1 U ψ hUo hUc hUsub hψ hFixY m P hP

private lemma h4b2c_sheafLocal_conj (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hφ : f1IsSheafLocalOpMap D_src D_tgt φ Φ) :
    f1IsSheafLocalOpMap (f1ConjPhaseSet D_src) (f1ConjPhaseSet D_tgt)
      (fun P => f1ZConj (φ (f1ZConj P)))
      (fun q => (conjVec (Φ (conjVec q.1, conjVec q.2)).1,
        conjVec (Φ (conjVec q.1, conjVec q.2)).2)) :=
  hA.2.2.2.2.2.2.1 D_src D_tgt φ Φ hφ

private lemma h4b2c_f1ZConj_isAnalytic (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P) :=
  hA.2.2.2.2.2.2.2.1 m U P hP

private lemma h4b2c_f1ZIsAnalytic_mono_set (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  hA.2.2.2.2.2.2.2.2.2.2.1 m U V P hVo hVc hVU hP

private lemma h4b2c_f1ZIsAnalytic_congr (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) :
    f1ZIsAnalytic m U Q :=
  hA.2.2.2.2.2.2.2.2.2.2.2.1 m U P Q hP hEq

private lemma h4b2c_f1ZIsAnalytic_one (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) : f1ZIsAnalytic 0 U f1ZOne :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc).1

private lemma h4b2c_f1ZIsAnalytic_coordY (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (i : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY i) :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc).2.1 i

private lemma h4b2c_f1ZIsAnalytic_coordP (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (i : Fin 3) :
    f1ZIsAnalytic 1 U (f1ZCoordP i) :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc).2.2 i

private lemma h4b2c_f1ZIsAnalytic_prod (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U P Q hP hQ

private lemma h4b2c_f1ZIsAnalytic_adjoint (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m U P hP

private lemma h4b2c_f1ZProd_congr (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ) {P1 P2 Q1 Q2 : F1ZSym}
    (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P1 P2 Q1 Q2 hUo hP hQ

private lemma h4b2c_f1ZProd_one_left (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym} (hP : f1InFiltration m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m P hP).1

private lemma h4b2c_f1ZProd_one_right (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym} (hP : f1InFiltration m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m P hP).2

/-! ### Section 1: Minimal Symbol Helpers, Transport, and Gluing -/

private lemma h4b2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [f1ToDrop, f1OfDrop, hle, hnat, ↓reduceIte]

private lemma h4b2_f1DY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DY, hev.fderiv_eq]

private lemma h4b2_f1DP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DP, hev.fderiv_eq]


private lemma h4b2_iter_congr {X : Type*} {U : Set X} {D : (X → ℂ) → (X → ℂ)}
    (hD : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U) :
    ∀ (n : ℕ) (u v : X → ℂ), Set.EqOn u v U → Set.EqOn (D^[n] u) (D^[n] v) U
  | 0, _, _, huv => huv
  | n + 1, u, v, huv => h4b2_iter_congr hD n (D u) (D v) (hD u v huv)


private lemma h4b2_f1IterY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U :=
  h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (α 2) _ _
    (h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (α 1) _ _
      (h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 0 h) (α 0) u v huv))

private lemma h4b2_f1IterP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U :=
  h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 2 h) (α 2) _ _
    (h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 1 h) (α 1) _ _
      (h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 0 h) (α 0) u v huv))


private lemma h4b2_f1ZIsAnalytic_mono_order {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set k : ℕ := (m' - m).toNat
  have hk : m' - (k : ℤ) = m := by omega
  refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      have hzero : Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => (0 : ℂ)) U :=
        fun q hq => hP.1 (m' - r) hgt q hq
      exact ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hP.2.1 (fun q hq => (hzero hq).symm),
        fun q hq c hc => by
          rw [hzero (hP.2.2.1 q hq c hc), hzero hq, mul_zero]⟩
    · have hge : k ≤ r := Nat.le_of_not_lt hr
      have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      have heq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - k) := by
        funext q; simp only [f1Piece, f1ToDrop, hsub]
      rw [heq, hsub]
      exact hP.2.2.2.1 (r - k)
  · obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M * max 1 A⁻¹ ^ k, max 1 A, by positivity, by positivity, fun r q hq => ?_⟩
    by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hP.1 (m' - r) hgt q (hKU hq), norm_zero]
      positivity
    · have hge : k ≤ r := Nat.le_of_not_lt hr
      have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hsub]
      have h1 := hbd (r - k) q hq
      have hfact : ((r - k).factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le r k)
      have hA1 : A ≤ max 1 A := le_max_right 1 A
      have hA_pow : A ^ (r - k) ≤ (max 1 A) ^ (r - k) :=
        pow_le_pow_left₀ (le_of_lt hA) hA1 _
      have h1le : (1 : ℝ) ≤ max 1 A := le_max_left 1 A
      have hA_pow2 : (max 1 A) ^ (r - k) ≤ (max 1 A) ^ r :=
        pow_le_pow_right₀ h1le (Nat.sub_le r k)
      have h1le_inv : (1 : ℝ) ≤ max 1 A⁻¹ ^ k := one_le_pow₀ (le_max_left 1 A⁻¹)
      calc ‖P (m - ((r - k : ℕ) : ℤ)) q.1 q.2‖
          ≤ M * A ^ (r - k) * ((r - k).factorial : ℝ) := h1
        _ ≤ M * (max 1 A) ^ r * (r.factorial : ℝ) := by
            gcongr; exact hA_pow.trans hA_pow2
        _ = M * 1 * (max 1 A) ^ r * (r.factorial : ℝ) := by ring
        _ ≤ M * max 1 A⁻¹ ^ k * (max 1 A) ^ r * (r.factorial : ℝ) := by gcongr

private lemma h4b2_f1ZIsAnalytic_zero (m : ℤ) {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hCon : f1IsConic U) : f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOpen, hCon,
    fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩


private lemma h4b2_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      simp only [f1Piece, f1ToDrop] at h1 h2
      change P (m - r) q.1 (c • q.2) + Q (m - r) q.1 (c • q.2) =
        c ^ (m - (r : ℤ)) * (P (m - r) q.1 q.2 + Q (m - r) q.1 q.2)
      rw [h1, h2]; ring⟩
  · obtain ⟨M1, A1, hM1, hA1, hb1⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨M2, A2, hM2, hA2, hb2⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
    have h1 := hb1 r q hq
    have h2 := hb2 r q hq
    have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
    have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
    calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
      _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
      _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private lemma h4b2_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq s hs => by
      have h1 := (hP.2.2.2.1 r).2 q hq s hs
      simp only [f1Piece, f1ToDrop] at h1
      change c * P (m - r) q.1 (s • q.2) = s ^ (m - (r : ℤ)) * (c * P (m - r) q.1 q.2)
      rw [h1]; ring⟩
  · obtain ⟨M, A, hM, hA, hb⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * M, A, by positivity, hA, fun r q hq => ?_⟩
    calc ‖f1ToDrop m (f1ZSmul c P) r q.1 q.2‖
        = ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ := norm_mul _ _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hb r q hq) (norm_nonneg c)
      _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring


private lemma h4b2_f1ZAdjoint_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (hCon : f1IsConic U)
    (m : ℤ) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hle
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P1) r))
        (f1NegMom (f1Piece (f1ToDrop m P2) r)) U := fun w hw => by
      have hw' : (w.1, (-1 : ℂ) • w.2) ∈ U := hCon w hw (-1) (by norm_num)
      simpa [f1NegMom, f1Piece, f1ToDrop] using hP (m - r) (w.1, -w.2) (by simpa using hw')
    rw [h4b2_f1IterP_congr hOpen _ (h4b2_f1IterY_congr hOpen _ hneg) hq]
  · rfl


private lemma h4b2_f1DropWeylConv_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ)
    {P1 P2 : F1DropSym} (hEq : ∀ r, Set.EqOn (f1Piece P1 r) (f1Piece P2 r) U) :
    ∀ k, Set.EqOn (f1Piece (f1DropWeylConv c P1) k) (f1Piece (f1DropWeylConv c P2) k) U := by
  intro k q hq
  simp only [f1Piece, f1DropWeylConv, f1MultiSum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
    Finset.sum_congr rfl fun a1 _ => ?_
  rw [h4b2_f1IterP_congr hOpen _ (h4b2_f1IterY_congr hOpen _ (hEq r)) hq]

/-- Pointwise germ-locality of `f4NormalTransportZ B Φ Ψ m P t0` at `q`, requiring agreement of
`P1, P2` only on an open neighborhood `W` of `Φ t0 q` inside `D_src`. -/
private lemma h4b2_f4NormalTransportZ_congr_at
    {D_t : Set ℂ} {W D_src U_big : Set F1PhasePt}
    {B : ℂ → F1ZSym} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt} {t0 : ℂ} {q : F1PhasePt}
    (hStar : f4IsStarTimeDom D_t) (ht0 : t0 ∈ D_t)
    (hWopen : IsOpen W) (hWsub : W ⊆ D_src)
    (hΦcont : ContinuousOn (Φ t0) U_big) (hUopen : IsOpen U_big) (hq : q ∈ U_big)
    (hΦq : Φ t0 q ∈ W)
    (hΨopen : ∀ τ ∈ D_t, ContinuousOn (Φ τ) U_big ∧
      ∀ z ∈ D_src, Ψ τ z ∈ U_big ∧ Φ τ (Ψ τ z) = z)
    {m : ℤ} {P1 P2 : F1ZSym} (hEq : f1ZEqOn W P1 P2) :
    ∀ d : ℤ, f4NormalTransportZ B Φ Ψ m P1 t0 d q.1 q.2 =
      f4NormalTransportZ B Φ Ψ m P2 t0 d q.1 q.2 := by
  set BW : ℂ → F1DropSym := fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))
  set P1W : F1DropSym := f1NormalToWeyl (f1ToDrop m P1)
  set P2W : F1DropSym := f1NormalToWeyl (f1ToDrop m P2)
  have hPW : ∀ r, Set.EqOn (f1Piece P1W r) (f1Piece P2W r) W :=
    h4b2_f1DropWeylConv_congr hWopen (-(1 / 2 : ℂ)) (fun r w hw => hEq (m - r) w hw)
  have hConjCongr : ∀ τ ∈ D_t, ∀ (Δ : ℕ) (f1 f2 : F1PhasePt → ℂ),
      Set.EqOn f1 f2 W → Set.EqOn (f4ConjDropOp (BW τ) (Φ τ) (Ψ τ) Δ f1)
        (f4ConjDropOp (BW τ) (Φ τ) (Ψ τ) Δ f2) W := by
    intro τ hτ Δ f1 f2 hf z hz
    obtain ⟨hΦτcont, hΨτ⟩ := hΨopen τ hτ
    have hVopen : IsOpen (U_big ∩ Φ τ ⁻¹' W) := hΦτcont.isOpen_inter_preimage hUopen hWopen
    have hΨz_mem : Ψ τ z ∈ U_big ∩ Φ τ ⁻¹' W := ⟨(hΨτ z (hWsub hz)).1, by
      change Φ τ (Ψ τ z) ∈ W; rw [(hΨτ z (hWsub hz)).2]; exact hz⟩
    have hfcomp : Set.EqOn (fun w => f1 (Φ τ w)) (fun w => f2 (Φ τ w)) (U_big ∩ Φ τ ⁻¹' W) :=
      fun w hw => hf hw.2
    simp only [f4ConjDropOp, f4WeylDropOp, f4WeylDiffOp, f4MultiSum6, f1MultiSum, f4IterYP]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rw [h4b2_f1IterP_congr hVopen _ (h4b2_f1IterY_congr hVopen _ hfcomp) hΨz_mem]
  have hPre : ∀ (r : ℕ), ∀ τ ∈ D_t, ∀ k,
      Set.EqOn (f1Piece (f4WeylInteractPrefix BW Φ Ψ P1W r τ) k)
        (f1Piece (f4WeylInteractPrefix BW Φ Ψ P2W r τ) k) W := by
    intro r
    induction r with
    | zero =>
        intro τ _ k z hz
        simp only [f1Piece, f4WeylInteractPrefix]
        split_ifs with hk
        · exact hPW 0 hz
        · rfl
    | succ r ih =>
        intro τ hτ k z hz
        simp only [f1Piece, f4WeylInteractPrefix]
        split_ifs with hk1 hk2
        · exact ih τ hτ k hz
        · have hlead : P1W (r + 1) z.1 z.2 = P2W (r + 1) z.1 z.2 := hPW (r + 1) hz
          rw [hlead]
          apply congrArg (P2W (r + 1) z.1 z.2 + ·)
          refine intervalIntegral.integral_congr fun s hs => ?_
          have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hs
          have hst : (s : ℂ) * τ ∈ D_t := hStar.2.2 τ hτ s hs01
          apply congrArg (τ * ·)
          refine Finset.sum_congr rfl fun Δ _ => ?_
          exact hConjCongr _ hst Δ _ _ (ih _ hst (r + 1 - Δ)) hz
        · rfl
  set V : Set F1PhasePt := U_big ∩ Φ t0 ⁻¹' W
  have hVo : IsOpen V := hΦcont.isOpen_inter_preimage hUopen hWopen
  have hqV : q ∈ V := ⟨hq, hΦq⟩
  have hTrans : ∀ r, Set.EqOn (f1Piece (f4WeylTransport BW Φ Ψ P1W t0) r)
      (f1Piece (f4WeylTransport BW Φ Ψ P2W t0) r) V := fun r w hw =>
    hPre r t0 ht0 r hw.2
  have hNorm := h4b2_f1DropWeylConv_congr hVo (1 / 2 : ℂ) hTrans
  intro d
  simp only [f4NormalTransportZ, f4NormalTransportDrop, f1OfDrop, f1WeylToNormal]
  split_ifs with hle
  · exact hNorm (m - d).toNat hqV
  · rfl


/-- Constructive stalkwise linear extension for `h4TransportSheaf` via `T_f_6` Clause (4) and
`Submodule.exists_isCompl` on the stalk quotient `F1ZSym ⧸ N_z`. -/
private lemma h4b2_h4TransportSheaf_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF6 : T_f_6_tube_transport_v1)
    {D_t : Set ℂ} {D_src D_tgt U_big : Set F1PhasePt} {t0 : ℂ}
    {H : ℂ → F1PhasePt → ℂ} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt} {B : ℂ → F1ZSym}
    (ht0 : t0 ∈ D_t)
    (hFlow : f4IsClassicalTubeFlow D_t (Set.univ : Set ℂ) D_src ∅ U_big
      (fun t _ => H t) (fun t _ => Φ t) (fun t _ => Ψ t))
    (hLeftInv : ∀ t ∈ D_t, ∀ q ∈ U_big, Φ t q ∈ D_src → Ψ t (Φ t q) = q)
    (hD_tgt : IsOpen D_tgt ∧ f1IsConic D_tgt ∧ D_tgt ⊆ U_big ∧ Set.MapsTo (Φ t0) D_tgt D_src)
    (hB_ana : f4FamilyIsAnalytic 1 (D_t ×ˢ (Set.univ : Set ℂ)) U_big (fun x => B x.1))
    (hB_prin : ∀ t ∈ D_t, ∀ q ∈ U_big, f1Principal 1 (B t) q = H t q)
    (hB_skew : ∀ t ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B t)) (f1ZSmul (-1) (B t))) :
    f1IsSheafLocalOpMap D_src D_tgt (h4TransportSheaf D_src D_tgt B Φ Ψ t0) (Φ t0) ∧
    ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
      Set.MapsTo (Φ t0) V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (h4TransportSheaf D_src D_tgt B Φ Ψ t0 P)
        (f4NormalTransportZ B Φ Ψ m P t0) := by
  -- Helper: restrict hFlow to any conic open V_src ⊆ D_src
  have hFlowSub : ∀ V_src : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
      f4IsClassicalTubeFlow D_t (Set.univ : Set ℂ) V_src ∅ U_big
        (fun t _ => H t) (fun t _ => Φ t) (fun t _ => Ψ t) := by
    intro V_src hVo hVc hVs
    refine ⟨hFlow.1, hFlow.2.1, hVo, hVc, isOpen_empty, fun _ h => h.elim,
      hFlow.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.1, Set.empty_subset _,
      hFlow.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.1,
      hFlow.2.2.2.2.2.2.2.2.2.2.2.1,
      hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono_right (Set.prod_mono_right hVs)),
      fun _ _ _ _ _ h => h.elim,
      fun t ht μ hμ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ z (hVs hz),
      hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun μ hμ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ z (hVs hz),
      hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun t ht μ hμ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ z (hVs hz),
      hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hΦcont : ∀ τ ∈ D_t, ContinuousOn (Φ τ) U_big := fun τ hτ => by
    have h1 := hFlow.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn
    exact h1.comp (continuousOn_const.prodMk ((continuousOn_const (c := (0 : ℂ))).prodMk continuousOn_id))
      (fun w hw => ⟨hτ, trivial, hw⟩)
  have hΨopen : ∀ τ ∈ D_t, ContinuousOn (Φ τ) U_big ∧
      ∀ z ∈ D_src, Ψ τ z ∈ U_big ∧ Φ τ (Ψ τ z) = z := fun τ hτ =>
    ⟨hΦcont τ hτ, fun z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ 0 trivial z hz⟩
  -- For each q ∈ D_tgt, build a linear map L̄_q : F1ZSym →ₗ[ℂ] (ℤ → ℂ) vanishing on N_{Φ t0 q}
  -- and matching f4NormalTransportZ on locally analytic symbols at Φ t0 q.
  have hex : ∃ φ : F1ZSym → F1ZSym,
      f1IsSheafLocalOpMap D_src D_tgt φ (Φ t0) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
        Set.MapsTo (Φ t0) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ P) (f4NormalTransportZ B Φ Ψ m P t0) := by
    have hPointLin : ∀ q ∈ D_tgt, ∃ L : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
        (∀ (W : Set F1PhasePt) (P Q : F1ZSym), IsOpen W → Φ t0 q ∈ W → f1ZEqOn W P Q →
          L P = L Q) ∧
        (∀ (V_src : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src → Φ t0 q ∈ V_src →
          f1ZIsAnalytic m V_src P →
          L P = fun d => f4NormalTransportZ B Φ Ψ m P t0 d q.1 q.2) := by
      intro q hq
      set z : F1PhasePt := Φ t0 q
      have hz : z ∈ D_src := hD_tgt.2.2.2 hq
      have hqBig : q ∈ U_big := hD_tgt.2.2.1 hq
      -- Submodule N_z of germs vanishing on an open neighborhood of z
      let Nz : Submodule ℂ F1ZSym :=
        { carrier := {P | ∃ W, IsOpen W ∧ z ∈ W ∧ f1ZEqOn W P f1ZZero}
          add_mem' := by
            rintro P1 P2 ⟨W1, hW1o, hz1, h1⟩ ⟨W2, hW2o, hz2, h2⟩
            exact ⟨W1 ∩ W2, hW1o.inter hW2o, ⟨hz1, hz2⟩, fun d w hw => by
              change P1 d w.1 w.2 + P2 d w.1 w.2 = 0
              rw [h1 d w hw.1, h2 d w hw.2]; simp [f1ZZero]⟩
          zero_mem' := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
          smul_mem' := by
            rintro c P ⟨W, hWo, hzW, hP⟩
            exact ⟨W, hWo, hzW, fun d w hw => by
              change c * P d w.1 w.2 = 0
              rw [hP d w hw]; simp [f1ZZero]⟩ }
      -- Submodule Az of symbols locally analytic on some conic open W ⊆ D_src containing z
      let Az : Submodule ℂ F1ZSym :=
        { carrier := {P | ∃ m : ℤ, ∃ W : Set F1PhasePt,
            IsOpen W ∧ f1IsConic W ∧ W ⊆ D_src ∧ z ∈ W ∧ f1ZIsAnalytic m W P}
          add_mem' := by
            rintro P1 P2 ⟨m1, W1, h1o, h1c, h1s, hz1, hP1⟩ ⟨m2, W2, h2o, h2c, h2s, hz2, hP2⟩
            refine ⟨max m1 m2, W1 ∩ W2, h1o.inter h2o,
              fun w hw c hc => ⟨h1c w hw.1 c hc, h2c w hw.2 c hc⟩,
              Set.inter_subset_left.trans h1s, ⟨hz1, hz2⟩, ?_⟩
            have h1' := h4b2_f1ZIsAnalytic_mono_order (le_max_left m1 m2)
              (h4b2c_f1ZIsAnalytic_mono_set hA (h1o.inter h2o)
                (fun w hw c hc => ⟨h1c w hw.1 c hc, h2c w hw.2 c hc⟩) Set.inter_subset_left hP1)
            have h2' := h4b2_f1ZIsAnalytic_mono_order (le_max_right m1 m2)
              (h4b2c_f1ZIsAnalytic_mono_set hA (h1o.inter h2o)
                (fun w hw c hc => ⟨h1c w hw.1 c hc, h2c w hw.2 c hc⟩) Set.inter_subset_right hP2)
            exact h4b2_f1ZIsAnalytic_add h1' h2'
          zero_mem' := ⟨0, D_src, hFlow.2.2.1, hFlow.2.2.2.1, subset_rfl, hz,
            h4b2_f1ZIsAnalytic_zero 0 hFlow.2.2.1 hFlow.2.2.2.1⟩
          smul_mem' := by
            rintro c P ⟨m, W, hWo, hWc, hWs, hzW, hP⟩
            exact ⟨m, W, hWo, hWc, hWs, hzW, h4b2_f1ZIsAnalytic_smul c hP⟩ }
      -- Evaluation function on Az is independent of (m, W) and respects Nz
      have hEval_indep : ∀ (m1 m2 : ℤ) (W1 W2 : Set F1PhasePt) (P1 P2 : F1ZSym),
          IsOpen W1 → f1IsConic W1 → W1 ⊆ D_src → z ∈ W1 → f1ZIsAnalytic m1 W1 P1 →
          IsOpen W2 → f1IsConic W2 → W2 ⊆ D_src → z ∈ W2 → f1ZIsAnalytic m2 W2 P2 →
          P1 - P2 ∈ Nz →
          (fun d => f4NormalTransportZ B Φ Ψ m1 P1 t0 d q.1 q.2) =
          (fun d => f4NormalTransportZ B Φ Ψ m2 P2 t0 d q.1 q.2) := by
        intro m1 m2 W1 W2 P1 P2 h1o h1c h1s hz1 hP1 h2o h2c h2s hz2 hP2 ⟨W0, hW0o, hz0, hdiff⟩
        set m := max m1 m2
        have hT1 := (hF6.2.2.2.1 ℂ D_t Set.univ W1 U_big (fun t _ => H t) (fun t _ => Φ t)
          (fun t _ => Ψ t) (fun t _ => B t) (hFlowSub W1 h1o h1c h1s)
          (fun t ht _ _ w hw hΦw => hLeftInv t ht w hw (h1s hΦw)) hB_ana
          (fun t ht _ _ w hw => hB_prin t ht w hw)).2.2 t0 0 q ht0 trivial hqBig hz1
        have hT2 := (hF6.2.2.2.1 ℂ D_t Set.univ W2 U_big (fun t _ => H t) (fun t _ => Φ t)
          (fun t _ => Ψ t) (fun t _ => B t) (hFlowSub W2 h2o h2c h2s)
          (fun t ht _ _ w hw hΦw => hLeftInv t ht w hw (h2s hΦw)) hB_ana
          (fun t ht _ _ w hw => hB_prin t ht w hw)).2.2 t0 0 q ht0 trivial hqBig hz2
        funext d
        have hm1 : f4NormalTransportZ B Φ Ψ m P1 t0 d q.1 q.2 =
            f4NormalTransportZ B Φ Ψ m1 P1 t0 d q.1 q.2 :=
          hT1.1 m1 m P1 (le_max_left m1 m2) hP1 d
        have hm2 : f4NormalTransportZ B Φ Ψ m P2 t0 d q.1 q.2 =
            f4NormalTransportZ B Φ Ψ m2 P2 t0 d q.1 q.2 :=
          hT2.1 m2 m P2 (le_max_right m1 m2) hP2 d
        rw [← hm1, ← hm2]
        have hEqW : f1ZEqOn (W0 ∩ D_src) P1 P2 := fun d' w hw =>
          sub_eq_zero.mp (hdiff d' w hw.1)
        exact h4b2_f4NormalTransportZ_congr_at hFlow.1 ht0 (hW0o.inter hFlow.2.2.1)
          Set.inter_subset_right (hΦcont t0 ht0) hFlow.2.2.2.2.2.2.1 hqBig ⟨hz0, hz⟩ hΨopen hEqW d
      -- Build linear map on the quotient image AzQ ⊆ F1ZSym ⧸ Nz
      let mkQ : F1ZSym →ₗ[ℂ] (F1ZSym ⧸ Nz) := Nz.mkQ
      let AzQ : Submodule ℂ (F1ZSym ⧸ Nz) := Az.map mkQ
      have hVal : ∀ x : AzQ, ∃ (P : F1ZSym) (m : ℤ) (W : Set F1PhasePt),
          mkQ P = x.1 ∧ IsOpen W ∧ f1IsConic W ∧ W ⊆ D_src ∧ z ∈ W ∧ f1ZIsAnalytic m W P := by
        rintro ⟨_, ⟨P, ⟨m, W, hWo, hWc, hWs, hzW, hP⟩, rfl⟩⟩
        exact ⟨P, m, W, rfl, hWo, hWc, hWs, hzW, hP⟩
      let rawL : AzQ → (ℤ → ℂ) := fun x =>
        let P := (hVal x).choose
        let m := (hVal x).choose_spec.choose
        fun d => f4NormalTransportZ B Φ Ψ m P t0 d q.1 q.2
      have hrawL_eq : ∀ (x : AzQ) (P : F1ZSym) (m : ℤ) (W : Set F1PhasePt),
          mkQ P = x.1 → IsOpen W → f1IsConic W → W ⊆ D_src → z ∈ W → f1ZIsAnalytic m W P →
          rawL x = fun d => f4NormalTransportZ B Φ Ψ m P t0 d q.1 q.2 := by
        intro x P m W hmk hWo hWc hWs hzW hP
        set P0 := (hVal x).choose
        set m0 := (hVal x).choose_spec.choose
        set W0 := (hVal x).choose_spec.choose_spec.choose
        obtain ⟨hmk0, hW0o, hW0c, hW0s, hz0, hP0⟩ := (hVal x).choose_spec.choose_spec.choose_spec
        have hsub : P0 - P ∈ Nz := by
          rw [← Submodule.Quotient.eq]; exact hmk0.trans hmk.symm
        exact hEval_indep m0 m W0 W P0 P hW0o hW0c hW0s hz0 hP0 hWo hWc hWs hzW hP hsub
      let Lsub : AzQ →ₗ[ℂ] (ℤ → ℂ) :=
        { toFun := rawL
          map_add' := fun x y => by
            obtain ⟨P1, m1, W1, hmk1, h1o, h1c, h1s, hz1, hP1⟩ := hVal x
            obtain ⟨P2, m2, W2, hmk2, h2o, h2c, h2s, hz2, hP2⟩ := hVal y
            set W := W1 ∩ W2
            set m := max m1 m2
            have hWo : IsOpen W := h1o.inter h2o
            have hWc : f1IsConic W := fun w hw c hc => ⟨h1c w hw.1 c hc, h2c w hw.2 c hc⟩
            have hWs : W ⊆ D_src := Set.inter_subset_left.trans h1s
            have hzW : z ∈ W := ⟨hz1, hz2⟩
            have hP1' := h4b2_f1ZIsAnalytic_mono_order (le_max_left m1 m2)
              (h4b2c_f1ZIsAnalytic_mono_set hA hWo hWc Set.inter_subset_left hP1)
            have hP2' := h4b2_f1ZIsAnalytic_mono_order (le_max_right m1 m2)
              (h4b2c_f1ZIsAnalytic_mono_set hA hWo hWc Set.inter_subset_right hP2)
            have hmk12 : mkQ (P1 + P2) = (x + y).1 := by simp [map_add, hmk1, hmk2]
            rw [hrawL_eq (x + y) (P1 + P2) m W hmk12 hWo hWc hWs hzW
                (h4b2_f1ZIsAnalytic_add hP1' hP2'),
              hrawL_eq x P1 m W hmk1 hWo hWc hWs hzW hP1',
              hrawL_eq y P2 m W hmk2 hWo hWc hWs hzW hP2']
            have hT := (hF6.2.2.2.1 ℂ D_t Set.univ W U_big (fun t _ => H t) (fun t _ => Φ t)
              (fun t _ => Ψ t) (fun t _ => B t) (hFlowSub W hWo hWc hWs)
              (fun t ht _ _ w hw hΦw => hLeftInv t ht w hw (hWs hΦw)) hB_ana
              (fun t ht _ _ w hw => hB_prin t ht w hw)).2.2 t0 0 q ht0 trivial hqBig hzW
            funext d
            exact (hT.2.2.1 m 0 P1 P2 hP1' hP2').1 d
          map_smul' := fun c x => by
            obtain ⟨P, m, W, hmk, hWo, hWc, hWs, hzW, hP⟩ := hVal x
            have hmkc : mkQ (c • P) = (c • x).1 := by simp [map_smul, hmk]
            rw [hrawL_eq (c • x) (c • P) m W hmkc hWo hWc hWs hzW (h4b2_f1ZIsAnalytic_smul c hP),
              hrawL_eq x P m W hmk hWo hWc hWs hzW hP]
            have hT := (hF6.2.2.2.1 ℂ D_t Set.univ W U_big (fun t _ => H t) (fun t _ => Φ t)
              (fun t _ => Ψ t) (fun t _ => B t) (hFlowSub W hWo hWc hWs)
              (fun t ht _ _ w hw hΦw => hLeftInv t ht w hw (hWs hΦw)) hB_ana
              (fun t ht _ _ w hw => hB_prin t ht w hw)).2.2 t0 0 q ht0 trivial hqBig hzW
            funext d
            exact (hT.2.2.1 m c P P hP hP).2 d }
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl AzQ
      let Lext : (F1ZSym ⧸ Nz) →ₗ[ℂ] (ℤ → ℂ) :=
        Lsub.comp (Submodule.projectionOnto AzQ C hC)
      refine ⟨Lext.comp mkQ, ?_, ?_⟩
      · intro W P Q hWo hzW hEq
        have hsub : P - Q ∈ Nz := ⟨W, hWo, hzW, fun d w hw => sub_eq_zero.mpr (hEq d w hw)⟩
        have hmk : mkQ P = mkQ Q := by
          simp only [mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact hsub
        simp [LinearMap.comp_apply, hmk]
      · intro V_src m P hVo hVc hVs hzV hP
        have hmem : mkQ P ∈ AzQ := ⟨P, ⟨m, V_src, hVo, hVc, hVs, hzV, hP⟩, rfl⟩
        have hproj : Submodule.projectionOnto AzQ C hC (mkQ P) = ⟨mkQ P, hmem⟩ :=
          Submodule.projectionOnto_apply_left hC ⟨mkQ P, hmem⟩
        simp only [LinearMap.comp_apply, Lext, hproj]
        exact hrawL_eq ⟨mkQ P, hmem⟩ P m V_src rfl hVo hVc hVs hzV hP
    let φ : F1ZSym → F1ZSym := fun P d y p =>
      if h : (y, p) ∈ D_tgt then (hPointLin (y, p) h).choose P d else 0
    have hAgree : ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
        Set.MapsTo (Φ t0) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ P) (f4NormalTransportZ B Φ Ψ m P t0) := by
      intro V_src V_tgt m P hVo hVc hVs _ _ hVts hMaps hP d q hq
      have hqD : q ∈ D_tgt := hVts hq
      simp only [φ, hqD, ↓reduceDIte]
      exact congrFun ((hPointLin q hqD).choose_spec.2 V_src m P hVo hVc hVs (hMaps hq) hP) d
    refine ⟨φ, ?_, hAgree⟩
    intro V_src V_tgt hVo hVc hVs hVto hVtc hVts hMaps
    have hT6 := hF6.2.2.2.1 ℂ D_t Set.univ V_src U_big (fun t _ => H t) (fun t _ => Φ t)
      (fun t _ => Ψ t) (fun t _ => B t) (hFlowSub V_src hVo hVc hVs)
      (fun t ht _ _ w hw hΦw => hLeftInv t ht w hw (hVs hΦw)) hB_ana
      (fun t ht _ _ w hw => hB_prin t ht w hw)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro P Q hPQ d q hq
      have hqD : q ∈ D_tgt := hVts hq
      simp only [φ, hqD, ↓reduceDIte]
      exact congrFun ((hPointLin q hqD).choose_spec.1 V_src P Q hVo (hMaps hq) hPQ) d
    · intro d q hq
      rw [hAgree V_src V_tgt 0 f1ZOne hVo hVc hVs hVto hVtc hVts hMaps
        (h4b2c_f1ZIsAnalytic_one hA hVo hVc) d q hq]
      exact (hT6.2.2 t0 0 q ht0 trivial (hD_tgt.2.2.1 (hVts hq)) (hMaps hq)).2.1 d
    · intro P Q d q hq
      have hqD : q ∈ D_tgt := hVts hq
      simp only [φ, f1ZAdd, hqD, ↓reduceDIte]
      exact congrFun (map_add (hPointLin q hqD).choose P Q) d
    · intro c P d q hq
      have hqD : q ∈ D_tgt := hVts hq
      simp only [φ, f1ZSmul, hqD, ↓reduceDIte]
      exact congrFun (map_smul (hPointLin q hqD).choose c P) d
    · intro m P hP
      have hEq := hAgree V_src V_tgt m P hVo hVc hVs hVto hVtc hVts hMaps hP
      have hAnaQ := hT6.2.1 m t0 0 V_tgt P ht0 trivial hVto hVtc
        (hVts.trans hD_tgt.2.2.1) hMaps hP
      refine ⟨h4b2c_f1ZIsAnalytic_congr hA hAnaQ (fun d q hq => (hEq d q hq).symm), fun q hq => ?_⟩
      change φ P m q.1 q.2 = f1Principal m P (Φ t0 q)
      rw [hEq m q hq]
      exact (hT6.2.2 t0 0 q ht0 trivial (hD_tgt.2.2.1 (hVts hq)) (hMaps hq)).2.2.2.2.2.1 m P hP
    · intro m n P Q hP hQ d q hq
      have hPQ_ana : f1ZIsAnalytic (m + n) V_src (f1ZProd m n P Q) :=
        h4b2c_f1ZIsAnalytic_prod hA hP hQ
      rw [hAgree V_src V_tgt (m + n) (f1ZProd m n P Q) hVo hVc hVs hVto hVtc hVts hMaps hPQ_ana d q hq]
      have hProd := (hT6.2.2 t0 0 q ht0 trivial (hD_tgt.2.2.1 (hVts hq)) (hMaps hq)).2.2.2.1 m n P Q hP hQ d
      dsimp only at hProd
      rw [hProd]
      exact (h4b2c_f1ZProd_congr hA hVto m n
        (hAgree V_src V_tgt m P hVo hVc hVs hVto hVtc hVts hMaps hP)
        (hAgree V_src V_tgt n Q hVo hVc hVs hVto hVtc hVts hMaps hQ) d q hq).symm
    · intro m P hP d q hq
      have hPadj_ana : f1ZIsAnalytic m V_src (f1ZAdjoint m P) :=
        h4b2c_f1ZIsAnalytic_adjoint hA hP
      rw [hAgree V_src V_tgt m (f1ZAdjoint m P) hVo hVc hVs hVto hVtc hVts hMaps hPadj_ana d q hq]
      have hAdj := (hT6.2.2 t0 0 q ht0 trivial (hD_tgt.2.2.1 (hVts hq)) (hMaps hq)).2.2.2.2.1 m P hP
        (fun τ hτ => hB_skew τ hτ) d
      dsimp only at hAdj
      rw [hAdj]
      exact (h4b2_f1ZAdjoint_congr hVto hVtc m
        (hAgree V_src V_tgt m P hVo hVc hVs hVto hVtc hVts hMaps hP) d q hq).symm
  simp only [h4TransportSheaf, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Glue finitely many sheaf-local operator maps `{φ_loc k}` on a conic open cover `{D_loc k}` of
`D_tgt` into a single sheaf-local operator map `h4b2GlueOp`, assuming agreement on analytic symbols
on pairwise intersections. -/
private def h4b2GlueOp {n : ℕ} (D_loc : Fin n → Set F1PhasePt)
    (φ_loc : Fin n → F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  fun d y p =>
    if h : ∃ k : Fin n, (y, p) ∈ D_loc k then φ_loc h.choose P d y p else 0

private lemma h4b2GlueOp_spec (hA : T_h_4b2a_linear_and_sheaf_mod_v1) {n : ℕ}
    {D_src D_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    {U_loc D_loc : Fin n → Set F1PhasePt} {φ_loc : Fin n → F1ZSym → F1ZSym}
    (hD_loc : ∀ k, IsOpen (D_loc k) ∧ f1IsConic (D_loc k))
    (hU_loc : ∀ k, IsOpen (U_loc k) ∧ f1IsConic (U_loc k) ∧
      Set.MapsTo Φ (D_loc k ∩ D_tgt) (U_loc k))
    (hCov : D_tgt ⊆ ⋃ k : Fin n, D_loc k)
    (hφ : ∀ k, f1IsSheafLocalOpMap (U_loc k) (D_loc k) (φ_loc k) Φ)
    (hOverlap : ∀ (k l : Fin n) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ U_loc k ∩ U_loc l →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_loc k ∩ D_loc l →
      Set.MapsTo Φ V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (φ_loc k P) (φ_loc l P)) :
    f1IsSheafLocalOpMap D_src D_tgt (h4b2GlueOp D_loc φ_loc) Φ ∧
    ∀ (k : Fin n) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt ∩ D_loc k →
      Set.MapsTo Φ V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (h4b2GlueOp D_loc φ_loc P) (φ_loc k P) := by
  have hAgreeOn : ∀ (k : Fin n) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt ∩ D_loc k →
      Set.MapsTo Φ V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (h4b2GlueOp D_loc φ_loc P) (φ_loc k P) := by
    intro k V_src V_tgt m P hVso hVsc _ hVto hVtc hVts hMaps hP d q hq
    have hex : ∃ j : Fin n, q ∈ D_loc j := ⟨k, (hVts hq).2⟩
    set j := hex.choose
    have hj : q ∈ D_loc j := hex.choose_spec
    simp only [h4b2GlueOp, hex, ↓reduceDIte]
    set Vs' : Set F1PhasePt := V_src ∩ (U_loc j ∩ U_loc k)
    set Vt' : Set F1PhasePt := V_tgt ∩ D_loc j
    have hVs'o : IsOpen Vs' := hVso.inter ((hU_loc j).1.inter (hU_loc k).1)
    have hVs'c : f1IsConic Vs' := fun w hw c hc =>
      ⟨hVsc w hw.1 c hc, (hU_loc j).2.1 w hw.2.1 c hc, (hU_loc k).2.1 w hw.2.2 c hc⟩
    have hVt'o : IsOpen Vt' := hVto.inter (hD_loc j).1
    have hVt'c : f1IsConic Vt' := fun w hw c hc => ⟨hVtc w hw.1 c hc, (hD_loc j).2 w hw.2 c hc⟩
    have hMaps' : Set.MapsTo Φ Vt' Vs' := fun w hw =>
      ⟨hMaps hw.1, (hU_loc j).2.2 ⟨hw.2, (hVts hw.1).1⟩, (hU_loc k).2.2 ⟨(hVts hw.1).2, (hVts hw.1).1⟩⟩
    exact hOverlap j k Vs' Vt' m P hVs'o hVs'c Set.inter_subset_right hVt'o hVt'c
      (fun w hw => ⟨hw.2, (hVts hw.1).2⟩) hMaps'
      (h4b2c_f1ZIsAnalytic_mono_set hA hVs'o hVs'c Set.inter_subset_left hP) d q ⟨hq, hj⟩
  refine ⟨?_, hAgreeOn⟩
  intro V_src V_tgt hVso hVsc hVss hVto hVtc hVts hMaps
  have hLoc : ∀ k : Fin n,
      f1IsLocalOpMap (V_src ∩ U_loc k) (V_tgt ∩ D_loc k) (φ_loc k) (fun f q => f (Φ q)) := by
    intro k
    refine hφ k (V_src ∩ U_loc k) (V_tgt ∩ D_loc k) (hVso.inter (hU_loc k).1)
      (fun w hw c hc => ⟨hVsc w hw.1 c hc, (hU_loc k).2.1 w hw.2 c hc⟩) Set.inter_subset_right
      (hVto.inter (hD_loc k).1) (fun w hw c hc => ⟨hVtc w hw.1 c hc, (hD_loc k).2 w hw.2 c hc⟩)
      Set.inter_subset_right (fun w hw => ⟨hMaps hw.1, (hU_loc k).2.2 ⟨hw.2, hVts hw.1⟩⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hPQ d q hq
    have hex : ∃ k : Fin n, q ∈ D_loc k := Set.mem_iUnion.mp (hCov (hVts hq))
    simp only [h4b2GlueOp, hex, ↓reduceDIte]
    exact (hLoc hex.choose).1 P Q (fun d' w hw => hPQ d' w hw.1) d q ⟨hq, hex.choose_spec⟩
  · intro d q hq
    have hex : ∃ k : Fin n, q ∈ D_loc k := Set.mem_iUnion.mp (hCov (hVts hq))
    simp only [h4b2GlueOp, hex, ↓reduceDIte]
    exact (hLoc hex.choose).2.1 d q ⟨hq, hex.choose_spec⟩
  · intro P Q d q hq
    have hex : ∃ k : Fin n, q ∈ D_loc k := Set.mem_iUnion.mp (hCov (hVts hq))
    simp only [h4b2GlueOp, f1ZAdd, hex, ↓reduceDIte]
    exact (hLoc hex.choose).2.2.1 P Q d q ⟨hq, hex.choose_spec⟩
  · intro c P d q hq
    have hex : ∃ k : Fin n, q ∈ D_loc k := Set.mem_iUnion.mp (hCov (hVts hq))
    simp only [h4b2GlueOp, f1ZSmul, hex, ↓reduceDIte]
    exact (hLoc hex.choose).2.2.2.1 c P d q ⟨hq, hex.choose_spec⟩
  · intro m P hP
    have hP_loc : ∀ k : Fin n,
        f1ZIsAnalytic m (V_tgt ∩ D_loc k) (φ_loc k P) ∧
        ∀ q ∈ V_tgt ∩ D_loc k, f1Principal m (φ_loc k P) q = f1Principal m P (Φ q) := fun k =>
      (hLoc k).2.2.2.2.1 m P (h4b2c_f1ZIsAnalytic_mono_set hA (hVso.inter (hU_loc k).1)
        (fun w hw c hc => ⟨hVsc w hw.1 c hc, (hU_loc k).2.1 w hw.2 c hc⟩) Set.inter_subset_left hP)
    have hEq_k : ∀ k : Fin n, f1ZEqOn (V_tgt ∩ D_loc k) (h4b2GlueOp D_loc φ_loc P) (φ_loc k P) :=
      fun k => hAgreeOn k V_src (V_tgt ∩ D_loc k) m P hVso hVsc hVss
        (hVto.inter (hD_loc k).1) (fun w hw c hc => ⟨hVtc w hw.1 c hc, (hD_loc k).2 w hw.2 c hc⟩)
        (fun w hw => ⟨hVts hw.1, hw.2⟩) (fun w hw => hMaps hw.1) hP
    refine ⟨⟨fun d hd q hq => ?_, hVto, hVtc, fun r => ?_, fun K hK hKV => ?_⟩, fun q hq => ?_⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts hq))
      rw [hEq_k k d q ⟨hq, hk⟩]
      exact (hP_loc k).1.1 d hd q ⟨hq, hk⟩
    · refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts hq))
        have hev : f1Piece (f1ToDrop m (h4b2GlueOp D_loc φ_loc P)) r =ᶠ[𝓝 q]
            f1Piece (f1ToDrop m (φ_loc k P)) r :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨V_tgt ∩ D_loc k, (hVto.inter (hD_loc k).1).mem_nhds ⟨hq, hk⟩,
              fun w hw => hEq_k k (m - r) w hw⟩
        exact ((hP_loc k).1.2.2.2.1 r).1 q ⟨hq, hk⟩ |>.congr hev.symm
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts hq))
        change h4b2GlueOp D_loc φ_loc P (m - r) q.1 (c • q.2) =
          c ^ (m - (r : ℤ)) * h4b2GlueOp D_loc φ_loc P (m - r) q.1 q.2
        rw [hEq_k k (m - r) (q.1, c • q.2) ⟨hVtc q hq c hc, (hD_loc k).2 q hk c hc⟩,
          hEq_k k (m - r) q ⟨hq, hk⟩]
        exact ((hP_loc k).1.2.2.2.1 r).2 q ⟨hq, hk⟩ c hc
    · -- Compact Gevrey bound by finite open-ball subcover of K
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ h => h.elim⟩
      have hBall : ∀ q ∈ K, ∃ (k : Fin n) (δ : ℝ), 0 < δ ∧
          Metric.closedBall q δ ⊆ V_tgt ∩ D_loc k := by
        intro q hq
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts (hKV hq)))
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hVto.inter (hD_loc k).1) q ⟨hKV hq, hk⟩
        exact ⟨k, ε / 2, half_pos hε,
          (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub⟩
      choose kOf δOf hδOf hSubOf using hBall
      have hOpenCov : K ⊆ ⋃ q : K, Metric.ball q.1 (δOf q.1 q.2) := fun q hq =>
        Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hδOf q hq)⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (δOf q.1 q.2))
        (fun q => Metric.isOpen_ball) hOpenCov
      have hGevBall : ∀ q : K, ∃ M A : ℝ,
          f1DropHasGevrey (Metric.closedBall q.1 (δOf q.1 q.2))
            (f1ToDrop m (φ_loc (kOf q.1 q.2) P)) M A := fun q =>
        (hP_loc (kOf q.1 q.2)).1.2.2.2.2 (Metric.closedBall q.1 (δOf q.1 q.2))
          (isCompact_closedBall q.1 (δOf q.1 q.2)) (hSubOf q.1 q.2)
      choose MOf AOf hGevOf using hGevBall
      have htne : t.Nonempty := by
        obtain ⟨q0, hq0⟩ := hKne
        have hmem := ht hq0
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨q1, hq1, _⟩ := hmem
        exact ⟨q1, hq1⟩
      set M : ℝ := t.sup' htne MOf
      set A : ℝ := t.sup' htne AOf
      obtain ⟨q1, hq1⟩ := htne
      refine ⟨M, A, (hGevOf q1).1.trans (Finset.le_sup' MOf hq1),
        lt_of_lt_of_le (hGevOf q1).2.1 (Finset.le_sup' AOf hq1), fun r q hq => ?_⟩
      have hmem := ht hq
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨qa, hqa_t, hqa_ball⟩ := hmem
      have hqa_cb : q ∈ Metric.closedBall qa.1 (δOf qa.1 qa.2) := Metric.ball_subset_closedBall hqa_ball
      have hq_loc : q ∈ V_tgt ∩ D_loc (kOf qa.1 qa.2) := hSubOf qa.1 qa.2 hqa_cb
      change ‖h4b2GlueOp D_loc φ_loc P (m - r) q.1 q.2‖ ≤ _
      rw [hEq_k (kOf qa.1 qa.2) (m - r) q hq_loc]
      have hbd := (hGevOf qa).2.2 r q hqa_cb
      have hMle : MOf qa ≤ M := Finset.le_sup' MOf hqa_t
      have hAle : AOf qa ≤ A := Finset.le_sup' AOf hqa_t
      have hApos : 0 ≤ AOf qa := le_of_lt (hGevOf qa).2.1
      have hMpos : 0 ≤ MOf qa := (hGevOf qa).1
      have hM0 : 0 ≤ M := le_trans hMpos hMle
      calc ‖φ_loc (kOf qa.1 qa.2) P (m - r) q.1 q.2‖
          ≤ MOf qa * (AOf qa) ^ r * (r.factorial : ℝ) := hbd
        _ ≤ M * A ^ r * (r.factorial : ℝ) := by gcongr
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts hq))
      change h4b2GlueOp D_loc φ_loc P m q.1 q.2 = f1Principal m P (Φ q)
      rw [hEq_k k m q ⟨hq, hk⟩]
      exact (hP_loc k).2 q ⟨hq, hk⟩
  · intro m n P Q hP hQ d q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts hq))
    have hVto_k : IsOpen (V_tgt ∩ D_loc k) := hVto.inter (hD_loc k).1
    have hVtc_k : f1IsConic (V_tgt ∩ D_loc k) := fun w hw c hc => ⟨hVtc w hw.1 c hc, (hD_loc k).2 w hw.2 c hc⟩
    have hEqPQ := hAgreeOn k V_src (V_tgt ∩ D_loc k) (m + n) (f1ZProd m n P Q) hVso hVsc hVss
      hVto_k hVtc_k (fun w hw => ⟨hVts hw.1, hw.2⟩) (fun w hw => hMaps hw.1)
      (h4b2c_f1ZIsAnalytic_prod hA hP hQ)
    have hEqP := hAgreeOn k V_src (V_tgt ∩ D_loc k) m P hVso hVsc hVss
      hVto_k hVtc_k (fun w hw => ⟨hVts hw.1, hw.2⟩) (fun w hw => hMaps hw.1) hP
    have hEqQ := hAgreeOn k V_src (V_tgt ∩ D_loc k) n Q hVso hVsc hVss
      hVto_k hVtc_k (fun w hw => ⟨hVts hw.1, hw.2⟩) (fun w hw => hMaps hw.1) hQ
    rw [hEqPQ d q ⟨hq, hk⟩]
    have hPk := h4b2c_f1ZIsAnalytic_mono_set hA (hVso.inter (hU_loc k).1)
      (fun w hw c hc => ⟨hVsc w hw.1 c hc, (hU_loc k).2.1 w hw.2 c hc⟩) Set.inter_subset_left hP
    have hQk := h4b2c_f1ZIsAnalytic_mono_set hA (hVso.inter (hU_loc k).1)
      (fun w hw c hc => ⟨hVsc w hw.1 c hc, (hU_loc k).2.1 w hw.2 c hc⟩) Set.inter_subset_left hQ
    rw [(hLoc k).2.2.2.2.2.1 m n P Q hPk hQk d q ⟨hq, hk⟩]
    exact (h4b2c_f1ZProd_congr hA hVto_k m n hEqP hEqQ d q ⟨hq, hk⟩).symm
  · intro m P hP d q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCov (hVts hq))
    have hVto_k : IsOpen (V_tgt ∩ D_loc k) := hVto.inter (hD_loc k).1
    have hVtc_k : f1IsConic (V_tgt ∩ D_loc k) := fun w hw c hc => ⟨hVtc w hw.1 c hc, (hD_loc k).2 w hw.2 c hc⟩
    have hEqPadj := hAgreeOn k V_src (V_tgt ∩ D_loc k) m (f1ZAdjoint m P) hVso hVsc hVss
      hVto_k hVtc_k (fun w hw => ⟨hVts hw.1, hw.2⟩) (fun w hw => hMaps hw.1)
      (h4b2c_f1ZIsAnalytic_adjoint hA hP)
    have hEqP := hAgreeOn k V_src (V_tgt ∩ D_loc k) m P hVso hVsc hVss
      hVto_k hVtc_k (fun w hw => ⟨hVts hw.1, hw.2⟩) (fun w hw => hMaps hw.1) hP
    rw [hEqPadj d q ⟨hq, hk⟩]
    have hPk := h4b2c_f1ZIsAnalytic_mono_set hA (hVso.inter (hU_loc k).1)
      (fun w hw c hc => ⟨hVsc w hw.1 c hc, (hU_loc k).2.1 w hw.2 c hc⟩) Set.inter_subset_left hP
    rw [(hLoc k).2.2.2.2.2.2 m P hPk d q ⟨hq, hk⟩]
    exact (h4b2_f1ZAdjoint_congr hVto_k hVtc_k m hEqP d q ⟨hq, hk⟩).symm


/-! ### Block 3.2B: First-Order Symbol Engine, Conjugation Sheaf-Locality, and `flatPhiOp` -/

private def coordDY (i : Fin 3) (g : F1Coord → ℂ) : F1Coord → ℂ :=
  fun y => fderiv ℂ g y (Pi.single i 1)

private def coordIterY (α : Fin 3 → ℕ) (g : F1Coord → ℂ) : F1Coord → ℂ :=
  (coordDY 2)^[α 2] ((coordDY 1)^[α 1] ((coordDY 0)^[α 0] g))

private lemma h4b2_coordDY_analyticOnNhd {U_Y : Set F1Coord} {g : F1Coord → ℂ}
    (hg : AnalyticOnNhd ℂ g U_Y) (i : Fin 3) :
    AnalyticOnNhd ℂ (coordDY i g) U_Y := fun y hy => by
  obtain ⟨p, r, hp⟩ := hg y hy
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4b2_coordDY_iter_analyticOnNhd {U_Y : Set F1Coord} {g : F1Coord → ℂ}
    (hg : AnalyticOnNhd ℂ g U_Y) (i : Fin 3) (n : ℕ) :
    AnalyticOnNhd ℂ ((coordDY i)^[n] g) U_Y := by
  induction n with
  | zero => exact hg
  | succ n ih =>
      rw [Function.iterate_succ']
      exact h4b2_coordDY_analyticOnNhd ih i

private lemma h4b2_coordIterY_analyticOnNhd {U_Y : Set F1Coord} {g : F1Coord → ℂ}
    (hg : AnalyticOnNhd ℂ g U_Y) (α : Fin 3 → ℕ) :
    AnalyticOnNhd ℂ (coordIterY α g) U_Y :=
  h4b2_coordDY_iter_analyticOnNhd
    (h4b2_coordDY_iter_analyticOnNhd (h4b2_coordDY_iter_analyticOnNhd hg 0 (α 0)) 1 (α 1)) 2 (α 2)

private lemma h4b2_f1DY_of_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U) (i : Fin 3) :
    Set.EqOn (f1DY i f) (fun q => coordDY i g q.1) U := by
  intro q hq
  rw [h4b2_f1DY_congr hUo i hEq hq]
  have hd : HasFDerivAt (fun w : F1PhasePt => g w.1)
      ((fderiv ℂ g q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
    (hg q.1 (hSub q hq)).differentiableAt.hasFDerivAt.comp q
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
  simp [f1DY, coordDY, hd.fderiv]

private lemma h4b2_f1DP_of_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U) (i : Fin 3) :
    Set.EqOn (f1DP i f) (fun _ => 0) U := by
  intro q hq
  rw [h4b2_f1DP_congr hUo i hEq hq]
  have hd : HasFDerivAt (fun w : F1PhasePt => g w.1)
      ((fderiv ℂ g q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
    (hg q.1 (hSub q hq)).differentiableAt.hasFDerivAt.comp q
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
  simp [f1DP, hd.fderiv]

private lemma h4b2_f1IterY_of_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α f) (fun q => coordIterY α g q.1) U := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (f0 : F1PhasePt → ℂ) (g0 : F1Coord → ℂ),
      AnalyticOnNhd ℂ g0 U_Y → Set.EqOn f0 (fun q => g0 q.1) U →
      Set.EqOn ((f1DY i)^[n] f0) (fun q => (coordDY i)^[n] g0 q.1) U := by
    intro i n
    induction n with
    | zero => intro f0 g0 _ h; exact h
    | succ n ih =>
        intro f0 g0 hg0 hf0
        rw [Function.iterate_succ', Function.iterate_succ']
        exact h4b2_f1DY_of_coord hUo hSub (h4b2_coordDY_iter_analyticOnNhd hg0 i n)
          (ih f0 g0 hg0 hf0) i
  exact hstep 2 (α 2) _ _ (h4b2_coordDY_iter_analyticOnNhd (h4b2_coordDY_iter_analyticOnNhd hg 0 (α 0)) 1 (α 1))
    (hstep 1 (α 1) _ _ (h4b2_coordDY_iter_analyticOnNhd hg 0 (α 0)) (hstep 0 (α 0) f g hg hEq))

private lemma h4b2_f1IterP_of_coord_zero {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U)
    {α : Fin 3 → ℕ} (hα : α ≠ 0) :
    Set.EqOn (f1IterP α f) (fun _ => 0) U := by
  have hzero_iter : ∀ (i : Fin 3) (n : ℕ) (h : F1PhasePt → ℂ),
      Set.EqOn h (fun _ => 0) U → Set.EqOn ((f1DP i)^[n] h) (fun _ => 0) U := by
    intro i n
    induction n with
    | zero => intro h hh; exact hh
    | succ n ih =>
        intro h hh q hq
        rw [Function.iterate_succ_apply', h4b2_f1DP_congr hUo i (ih h hh) hq]
        simp [f1DP]
  have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hα; ext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2]
  rcases hne with h0 | h1 | h2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hkill : Set.EqOn ((f1DP 0)^[α 0] f) (fun _ => 0) U := by
      rw [hk, Function.iterate_succ]
      exact hzero_iter 0 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 0)
    exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ hkill)
  · by_cases h0 : α 0 = 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
      have hkill : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) (fun _ => 0) U := by
        rw [h0, Function.iterate_zero, id_eq, hk, Function.iterate_succ]
        exact hzero_iter 1 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 1)
      exact hzero_iter 2 (α 2) _ hkill
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hkill : Set.EqOn ((f1DP 0)^[α 0] f) (fun _ => 0) U := by
        rw [hk, Function.iterate_succ]
        exact hzero_iter 0 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 0)
      exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ hkill)
  · by_cases h0 : α 0 = 0
    · by_cases h1 : α 1 = 0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
        rw [f1IterP, h0, h1, Function.iterate_zero, Function.iterate_zero, id_eq, id_eq,
          hk, Function.iterate_succ]
        exact hzero_iter 2 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 2)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have hkill : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) (fun _ => 0) U := by
          rw [h0, Function.iterate_zero, id_eq, hk, Function.iterate_succ]
          exact hzero_iter 1 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 1)
        exact hzero_iter 2 (α 2) _ hkill
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hkill : Set.EqOn ((f1DP 0)^[α 0] f) (fun _ => 0) U := by
        rw [hk, Function.iterate_succ]
        exact hzero_iter 0 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 0)
      exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ hkill)

private lemma h4b2_f1DY_of_linearP {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {a : Fin 3 → F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y)
    (hEq : Set.EqOn f (fun q => ∑ j : Fin 3, a j q.1 * q.2 j) U) (i : Fin 3) :
    Set.EqOn (f1DY i f) (fun q => ∑ j : Fin 3, coordDY i (a j) q.1 * q.2 j) U := by
  intro q hq
  rw [h4b2_f1DY_congr hUo i hEq hq]
  have hd : HasFDerivAt (fun w : F1PhasePt => ∑ j : Fin 3, a j w.1 * w.2 j)
      (∑ j : Fin 3,
        (q.2 j • ((fderiv ℂ (a j) q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
         a j q.1 • ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)))) q := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have h1 : HasFDerivAt (fun w : F1PhasePt => a j w.1)
        ((fderiv ℂ (a j) q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
      (ha j q.1 (hSub q hq)).differentiableAt.hasFDerivAt.comp q
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
    have h2 : HasFDerivAt (fun w : F1PhasePt => w.2 j)
        ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
    simpa only [add_comm] using h1.fun_mul h2
  simp [f1DY, coordDY, hd.fderiv, mul_comm]

private lemma h4b2_f1DP_of_linearP {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {a : Fin 3 → F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y)
    (hEq : Set.EqOn f (fun q => ∑ j : Fin 3, a j q.1 * q.2 j) U) (i : Fin 3) :
    Set.EqOn (f1DP i f) (fun q => a i q.1) U := by
  intro q hq
  rw [h4b2_f1DP_congr hUo i hEq hq]
  have hd : HasFDerivAt (fun w : F1PhasePt => ∑ j : Fin 3, a j w.1 * w.2 j)
      (∑ j : Fin 3,
        (q.2 j • ((fderiv ℂ (a j) q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
         a j q.1 • ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)))) q := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have h1 : HasFDerivAt (fun w : F1PhasePt => a j w.1)
        ((fderiv ℂ (a j) q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
      (ha j q.1 (hSub q hq)).differentiableAt.hasFDerivAt.comp q
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
    have h2 : HasFDerivAt (fun w : F1PhasePt => w.2 j)
        ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
    simpa only [add_comm] using h1.fun_mul h2
  simp [f1DP, hd.fderiv, Pi.single_apply]

private lemma h4b2_f1IterY_of_linearP {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {a : Fin 3 → F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y)
    (hEq : Set.EqOn f (fun q => ∑ j : Fin 3, a j q.1 * q.2 j) U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α f) (fun q => ∑ j : Fin 3, coordIterY α (a j) q.1 * q.2 j) U := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (f0 : F1PhasePt → ℂ) (a0 : Fin 3 → F1Coord → ℂ),
      (∀ j, AnalyticOnNhd ℂ (a0 j) U_Y) → Set.EqOn f0 (fun q => ∑ j : Fin 3, a0 j q.1 * q.2 j) U →
      Set.EqOn ((f1DY i)^[n] f0) (fun q => ∑ j : Fin 3, (coordDY i)^[n] (a0 j) q.1 * q.2 j) U := by
    intro i n
    induction n with
    | zero => intro f0 a0 _ h; exact h
    | succ n ih =>
        intro f0 a0 ha0 hf0 q hq
        have h := h4b2_f1DY_of_linearP hUo hSub (fun j => h4b2_coordDY_iter_analyticOnNhd (ha0 j) i n)
          (ih f0 a0 ha0 hf0) i hq
        simpa only [Function.iterate_succ_apply'] using h
  exact hstep 2 (α 2) _ _ (fun j => h4b2_coordDY_iter_analyticOnNhd (h4b2_coordDY_iter_analyticOnNhd (ha j) 0 (α 0)) 1 (α 1))
    (hstep 1 (α 1) _ _ (fun j => h4b2_coordDY_iter_analyticOnNhd (ha j) 0 (α 0)) (hstep 0 (α 0) f a ha hEq))

private lemma h4b2_f1IterP_of_linearP_zero {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {a : Fin 3 → F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y)
    (hEq : Set.EqOn f (fun q => ∑ j : Fin 3, a j q.1 * q.2 j) U)
    {α : Fin 3 → ℕ} (hα : 2 ≤ α 0 + α 1 + α 2) :
    Set.EqOn (f1IterP α f) (fun _ => 0) U := by
  have hzero_iter : ∀ (i : Fin 3) (n : ℕ) (h : F1PhasePt → ℂ),
      Set.EqOn h (fun _ => 0) U → Set.EqOn ((f1DP i)^[n] h) (fun _ => 0) U := by
    intro i n; induction n with
    | zero => intro h hh; exact hh
    | succ n ih =>
        intro h hh q hq
        rw [Function.iterate_succ_apply', h4b2_f1DP_congr hUo i (ih h hh) hq]; simp [f1DP]
  by_cases h0 : α 0 = 0
  · by_cases h1 : α 1 = 0
    · have h2 : 2 ≤ α 2 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
      rw [f1IterP, h0, h1, Function.iterate_zero, Function.iterate_zero, id_eq, id_eq, hk]
      rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ, Function.iterate_succ]
      exact hzero_iter 2 k _ (h4b2_f1DP_of_coord hUo hSub (ha 2)
        (h4b2_f1DP_of_linearP hUo hSub ha hEq 2) 2)
    · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
      have hmid : Set.EqOn ((f1DP 1) ((f1DP 0)^[α 0] f)) (fun q => a 1 q.1) U := by
        rw [h0, Function.iterate_zero, id_eq]; exact h4b2_f1DP_of_linearP hUo hSub ha hEq 1
      by_cases hk1z : k1 = 0
      · have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        rw [f1IterP, hk1, hk1z, Function.iterate_one, hk2, Function.iterate_succ]
        exact hzero_iter 2 k2 _ (h4b2_f1DP_of_coord hUo hSub (ha 1) hmid 2)
      · obtain ⟨m1, hm1⟩ := Nat.exists_eq_succ_of_ne_zero hk1z
        rw [f1IterP, hk1, hm1, Function.iterate_succ, Function.iterate_succ]
        exact hzero_iter 2 (α 2) _ (hzero_iter 1 m1 _ (h4b2_f1DP_of_coord hUo hSub (ha 1) hmid 1))
  · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmid : Set.EqOn (f1DP 0 f) (fun q => a 0 q.1) U := h4b2_f1DP_of_linearP hUo hSub ha hEq 0
    by_cases hk0z : k0 = 0
    · have h12 : α 1 ≠ 0 ∨ α 2 ≠ 0 := by omega
      have hneq : (![0, α 1, α 2] : Fin 3 → ℕ) ≠ 0 := by
        intro h
        rcases h12 with h1 | h2
        · exact h1 (by simpa using congrArg (fun g => g 1) h)
        · exact h2 (by simpa using congrArg (fun g => g 2) h)
      have hkill := h4b2_f1IterP_of_coord_zero hUo hSub (ha 0) hmid hneq
      simpa [f1IterP, hk0, hk0z] using hkill
    · obtain ⟨m0, hm0⟩ := Nat.exists_eq_succ_of_ne_zero hk0z
      rw [f1IterP, hk0, hm0, Function.iterate_succ, Function.iterate_succ]
      exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ (hzero_iter 0 m0 _
        (h4b2_f1DP_of_coord hUo hSub (ha 0) hmid 0)))

private lemma h4b2_coordIterY_zero (α : Fin 3 → ℕ) :
    coordIterY α (fun _ => (0 : ℂ)) = fun _ => 0 := by
  have h1 : ∀ (i : Fin 3) (n : ℕ), (coordDY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ih => funext _; rw [Function.iterate_succ_apply', ih]; simp [coordDY]
  simp [coordIterY, h1]

private lemma h4b2_f1MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  simp [f1MultiSum]

private lemma h4b2_f1MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := by
  simp [f1MultiSum, Finset.sum_range_succ]

private lemma h4b2_f1MultiFact_zero : f1MultiFact ![0, 0, 0] = 1 := by simp [f1MultiFact]
private lemma h4b2_f1MultiFact_e0 : f1MultiFact ![1, 0, 0] = 1 := by simp [f1MultiFact]
private lemma h4b2_f1MultiFact_e1 : f1MultiFact ![0, 1, 0] = 1 := by simp [f1MultiFact]
private lemma h4b2_f1MultiFact_e2 : f1MultiFact ![0, 0, 1] = 1 := by simp [f1MultiFact]
private lemma h4b2_f1IterP_zero (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterP ![0, 0, 0] f q = f q := by simp [f1IterP]
private lemma h4b2_f1IterP_e0 (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterP ![1, 0, 0] f q = f1DP 0 f q := by simp [f1IterP]
private lemma h4b2_f1IterP_e1 (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterP ![0, 1, 0] f q = f1DP 1 f q := by simp [f1IterP]
private lemma h4b2_f1IterP_e2 (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterP ![0, 0, 1] f q = f1DP 2 f q := by simp [f1IterP]
private lemma h4b2_f1IterY_zero (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterY ![0, 0, 0] f q = f q := by simp [f1IterY]
private lemma h4b2_f1IterY_e0 (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterY ![1, 0, 0] f q = f1DY 0 f q := by simp [f1IterY]
private lemma h4b2_f1IterY_e1 (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterY ![0, 1, 0] f q = f1DY 1 f q := by simp [f1IterY]
private lemma h4b2_f1IterY_e2 (f : F1PhasePt → ℂ) (q : F1PhasePt) : f1IterY ![0, 0, 1] f q = f1DY 2 f q := by simp [f1IterY]
private lemma h4b2_f1IterY_e0_fun (f : F1PhasePt → ℂ) : f1IterY ![1, 0, 0] f = f1DY 0 f := funext (h4b2_f1IterY_e0 f)
private lemma h4b2_f1IterY_e1_fun (f : F1PhasePt → ℂ) : f1IterY ![0, 1, 0] f = f1DY 1 f := funext (h4b2_f1IterY_e1 f)
private lemma h4b2_f1IterY_e2_fun (f : F1PhasePt → ℂ) : f1IterY ![0, 0, 1] f = f1DY 2 f := funext (h4b2_f1IterY_e2 f)

private lemma h4b2_f1MultiSum_zero_of_all {k : ℕ} {g : (Fin 3 → ℕ) → ℂ}
    (h0 : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → g α = 0) :
    f1MultiSum k g = 0 := by
  simp only [f1MultiSum]
  refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
  have hle0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
  have hle1 : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
  exact h0 ![a0, a1, k - a0 - a1] (by simp; omega)

/-- Two-term first-order differential symbol `∑_j a_j(y) p_j + b(y)`. -/
private def f1TwoTermSym (a : Fin 3 → F1Coord → ℂ) (b : F1Coord → ℂ) : F1ZSym :=
  fun d y p =>
    if d = 1 then ∑ j : Fin 3, a j y * p j
    else if d = 0 then b y
    else 0

private lemma h4b2_f1TwoTermSym_isAnalytic {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {a : Fin 3 → F1Coord → ℂ} {b : F1Coord → ℂ}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y) (hb : AnalyticOnNhd ℂ b U_Y) :
    f1ZIsAnalytic 1 U (f1TwoTermSym a b) := by
  have h0_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (f1TwoTermSym a b)) 0) U := by
    intro q hq
    have hfun : f1Piece (f1ToDrop 1 (f1TwoTermSym a b)) 0 =
        fun w : F1PhasePt => ∑ j : Fin 3, a j w.1 * w.2 j := by
      funext w; simp [f1Piece, f1ToDrop, f1TwoTermSym]
    rw [hfun]
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    exact ((ha j q.1 (hSub q hq)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt q)).mul
      (((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have h1_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (f1TwoTermSym a b)) 1) U := by
    intro q hq
    have hfun : f1Piece (f1ToDrop 1 (f1TwoTermSym a b)) 1 = fun w : F1PhasePt => b w.1 := by
      funext w; simp [f1Piece, f1ToDrop, f1TwoTermSym]
    rw [hfun]
    exact (hb q.1 (hSub q hq)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt q)
  refine ⟨fun d hd _ _ => by simp [f1TwoTermSym, show d ≠ 1 by omega, show d ≠ 0 by omega],
    hUo, hUc, fun r => ?_, fun K hK hKU => ?_⟩
  · match r with
    | 0 =>
        refine ⟨h0_ana, fun q _ c _ => ?_⟩
        simp only [f1Piece, f1ToDrop, f1TwoTermSym, Nat.cast_zero, sub_zero, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, zpow_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    | 1 =>
        refine ⟨h1_ana, fun q _ c _ => by simp [f1Piece, f1ToDrop, f1TwoTermSym]⟩
    | r + 2 =>
        have hz : f1Piece (f1ToDrop 1 (f1TwoTermSym a b)) (r + 2) = fun _ => 0 := by
          funext w; simp only [f1Piece, f1ToDrop, f1TwoTermSym,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
        rw [hz]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (h0_ana.continuousOn.mono hKU)
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (h1_ana.continuousOn.mono hKU)
    refine ⟨max (max M0 M1) 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    match r with
    | 0 =>
        simpa [f1Piece] using le_trans (hM0 q hq) (le_trans (le_max_left M0 M1) (le_max_left _ 0))
    | 1 =>
        simpa [f1Piece] using le_trans (hM1 q hq) (le_trans (le_max_right M0 M1) (le_max_left _ 0))
    | r + 2 =>
        have hz : f1ToDrop 1 (f1TwoTermSym a b) (r + 2) q.1 q.2 = 0 := by
          simp only [f1ToDrop, f1TwoTermSym,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
        rw [hz, norm_zero]; positivity

private lemma h4b2_g1OpP0_eq_twoTerm :
    g1OpP0 = f1TwoTermSym ![fun y => y 0, fun _ => 0, fun _ => 0] (fun _ => 1 / 2) := by
  funext d y p
  simp only [g1OpP0, f1ZAdd, f1ZProd, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne, g1OpZ, g1OpDz,
    f1ZCoordY, f1ZCoordP, f1TwoTermSym]
  by_cases hd1 : d = 1
  · subst hd1
    simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop,
      f1DropQ0, Fin.sum_univ_three]
  · have h00 : (if d ≤ 0 + 1 then f1DropProd (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0)))
        (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun q => q.2 0))) (0 + 1 - d).toNat y p else 0) = 0 := by
      split_ifs with hle
      · have hge1 : 1 ≤ (0 + 1 - d).toNat := by omega
        simp only [f1DropProd]
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        have hrs : r + s ≤ (0 + 1 - d).toNat := by
          have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
        by_cases hr0 : r = 0
        · subst hr0
          by_cases hs0 : s = 0
          · subst hs0
            refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
            have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
            rw [h4b2_f1IterP_of_coord_zero (U := Set.univ) (U_Y := Set.univ) isOpen_univ
              (fun _ _ => trivial) (fun z _ => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt z)
              (fun w _ => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]) hαne trivial]; simp
          · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
            have hEq0 : Set.EqOn (f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun q => q.2 0))) s) (fun _ => 0) Set.univ :=
              fun w _ => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
            rw [h4b2_f1IterY_of_coord (U := Set.univ) (U_Y := Set.univ) isOpen_univ (fun _ _ => trivial)
              (analyticOnNhd_const (v := (0 : ℂ))) hEq0 α trivial, h4b2_coordIterY_zero]; simp
        · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
          have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) r) (fun _ => 0) Set.univ :=
            fun w _ => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          have hP0 : f1IterP α (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) r) (y, p) = 0 := by
            by_cases hα0 : α = 0
            · subst hα0; simpa [f1IterP] using hEq0 trivial
            · exact h4b2_f1IterP_of_coord_zero (U := Set.univ) (U_Y := Set.univ) isOpen_univ
                (fun _ _ => trivial) (analyticOnNhd_const (v := (0 : ℂ))) hEq0 hα0 trivial
          rw [hP0]; simp
      · rfl
    rw [h00, zero_add]
    by_cases hd0 : d = 0
    · subst hd0; simp [hd1]
    · simp only [hd1, hd0, ↓reduceIte]; split_ifs <;> first | omega | simp

private lemma h4b2_f1ZProd_coord_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f g : F1Coord → ℂ} (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hf : AnalyticOnNhd ℂ f U_Y) :
    f1ZEqOn U (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => f q.1)) (f1OfDrop 0 (f1DropQ0 fun q => g q.1)))
      (f1OfDrop 0 (f1DropQ0 fun q => f q.1 * g q.1)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, add_zero]
  split_ifs with hle
  · by_cases hd0 : d = 0
    · subst hd0
      simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
    · have hne0 : (0 - d).toNat ≠ 0 := by omega
      simp only [f1DropQ0, hne0, ↓reduceIte, f1DropProd]
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
      have hrs : r + s ≤ (0 - d).toNat := by have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hs0 : s = 0
        · subst hs0
          refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
          have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
          rw [h4b2_f1IterP_of_coord_zero hUo hSub hf
            (fun w _ => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]) hαne hq]; simp
        · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
          have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun w => g w.1))) s) (fun _ => 0) U :=
            fun w _ => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          rw [h4b2_f1IterY_of_coord (U_Y := Set.univ) hUo (fun _ _ => trivial)
            (analyticOnNhd_const (v := (0 : ℂ))) hEq0 α hq, h4b2_coordIterY_zero]; simp
      · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
        have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun w => f w.1))) r) (fun _ => 0) U :=
          fun w _ => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
        have hP0' : f1IterP α (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun w => f w.1))) r) q = 0 := by
          by_cases hα0 : α = 0
          · subst hα0; simpa [f1IterP] using hEq0 hq
          · exact h4b2_f1IterP_of_coord_zero (U_Y := Set.univ) hUo (fun _ _ => trivial)
              (analyticOnNhd_const (v := (0 : ℂ))) hEq0 hα0 hq
        rw [hP0']; simp
  · rfl

/-- Exact skew-adjointness of `f1TwoTermSym a b` iff `2 b = ∑_i ∂_{y_i} a_i`. -/
private lemma h4b2_f1TwoTermSym_skew {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {a : Fin 3 → F1Coord → ℂ} {b : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y) (hb : AnalyticOnNhd ℂ b U_Y)
    (hdiv : ∀ y ∈ U_Y, 2 * b y = ∑ i : Fin 3, coordDY i (a i) y) :
    f1ZEqOn U (f1ZAdjoint 1 (f1TwoTermSym a b)) (f1ZSmul (-1) (f1TwoTermSym a b)) := by
  set P := f1TwoTermSym a b
  have hP0_neg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop 1 P) 0))
      (fun q => ∑ j : Fin 3, (-a j q.1) * q.2 j) U := fun q _ => by
    simp [f1NegMom, f1Piece, f1ToDrop, P, f1TwoTermSym, Finset.sum_neg_distrib]
  have hP1_neg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop 1 P) 1)) (fun q => b q.1) U := fun q _ => by
    simp [f1NegMom, f1Piece, f1ToDrop, P, f1TwoTermSym]
  have hPr_neg : ∀ r : ℕ, 2 ≤ r → Set.EqOn (f1NegMom (f1Piece (f1ToDrop 1 P) r)) (fun _ => 0) U :=
    fun r hr q _ => by
      simp only [f1NegMom, f1Piece, f1ToDrop, P, f1TwoTermSym,
        show (1 : ℤ) - (r : ℤ) ≠ 1 by omega, show (1 : ℤ) - (r : ℤ) ≠ 0 by omega, ↓reduceIte]
  have ha_neg : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun y => -a j y) U_Y := fun j => (ha j).neg
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop, f1ZSmul]
  by_cases hd1 : d = 1
  · subst hd1
    simp [f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop,
      P, f1TwoTermSym, Finset.sum_neg_distrib]
  · by_cases hd0 : d = 0
    · subst hd0
      have hle : (0 : ℤ) ≤ 1 := by omega
      have hnat : ((1 : ℤ) - 0).toNat = 1 := rfl
      have hDY : ∀ i : Fin 3, f1DP i (f1DY i (f1NegMom (f1Piece (f1ToDrop 1 P) 0))) q =
          -coordDY i (a i) q.1 := fun i => by
        have h1 := h4b2_f1DY_of_linearP hUo hSub ha_neg hP0_neg i
        have h2 := h4b2_f1DP_of_linearP hUo hSub (fun j => h4b2_coordDY_analyticOnNhd (ha_neg j) i) h1 i hq
        rw [h2]; simp [coordDY]
      have hdivq := hdiv q.1 (hSub q hq)
      rw [Fin.sum_univ_three] at hdivq
      simp only [hle, ↓reduceIte, hnat, f1DropAdjoint, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, h4b2_f1MultiSum_one,
        h4b2_f1MultiSum_zero, h4b2_f1MultiFact_zero, h4b2_f1MultiFact_e0, h4b2_f1MultiFact_e1,
        h4b2_f1MultiFact_e2, h4b2_f1IterP_zero, h4b2_f1IterP_e0, h4b2_f1IterP_e1, h4b2_f1IterP_e2,
        h4b2_f1IterY_zero, h4b2_f1IterY_e0_fun, h4b2_f1IterY_e1_fun, h4b2_f1IterY_e2_fun,
        Prod.mk.eta, Nat.cast_one, inv_one, one_mul, hDY, hP1_neg hq, P, f1TwoTermSym, hd1]
      linear_combination hdivq
    · by_cases hle : d ≤ 1
      · have hge2 : 2 ≤ (1 - d).toNat := by omega
        simp only [hle, ↓reduceIte, P, f1TwoTermSym, hd1, hd0, mul_zero]
        simp only [f1DropAdjoint]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrle : r ≤ (1 - d).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        match r with
        | 0 =>
            refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
            have hY := h4b2_f1IterY_of_linearP hUo hSub ha_neg hP0_neg α
            have hP0 := h4b2_f1IterP_of_linearP_zero hUo hSub
              (fun j => h4b2_coordIterY_analyticOnNhd (ha_neg j) α) hY (α := α) (by omega) hq
            rw [hP0, mul_zero]
        | 1 =>
            refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
            have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
            have hY := h4b2_f1IterY_of_coord hUo hSub hb hP1_neg α
            have hP0 := h4b2_f1IterP_of_coord_zero hUo hSub
              (h4b2_coordIterY_analyticOnNhd hb α) hY hαne hq
            rw [hP0, mul_zero]
        | r + 2 =>
            refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
            have hY := h4b2_f1IterY_of_coord hUo hSub (analyticOnNhd_const (v := (0 : ℂ)))
              (hPr_neg (r + 2) (by omega)) α
            have hY0 : Set.EqOn (f1IterY α (f1NegMom (f1Piece (f1ToDrop 1 P) (r + 2)))) (fun _ => 0) U := by
              intro w hw
              rw [hY hw, h4b2_coordIterY_zero]
            have hP0 : f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 1 P) (r + 2)))) q = 0 := by
              by_cases hα0 : α = 0
              · subst hα0; simpa [f1IterP] using hY0 hq
              · exact h4b2_f1IterP_of_coord_zero hUo hSub (analyticOnNhd_const (v := (0 : ℂ))) hY0 hα0 hq
            rw [hP0, mul_zero]
      · simp [hle, P, f1TwoTermSym, hd1, hd0]

/-- Exact commutator `[f1TwoTermSym a b, f1OfDrop 0 (f1DropQ0 (fun q => g q.1))]` is purely order-0
with value `∑_i a_i(y) ∂_{y_i} g(y)` and ZERO negative drops! -/
private lemma h4b2_f1ZComm_twoTerm_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {a : Fin 3 → F1Coord → ℂ} {b g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y) (hb : AnalyticOnNhd ℂ b U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) :
    f1ZEqOn U (f1ZComm 1 0 (f1TwoTermSym a b) (f1OfDrop 0 (f1DropQ0 fun q => g q.1)))
      (f1OfDrop 0 (f1DropQ0 fun q => ∑ i : Fin 3, a i q.1 * coordDY i g q.1)) := by
  set B := f1TwoTermSym a b
  set G := f1OfDrop 0 (f1DropQ0 fun q => g q.1)
  have hB0 : Set.EqOn (f1Piece (f1ToDrop 1 B) 0) (fun q => ∑ j : Fin 3, a j q.1 * q.2 j) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, B, f1TwoTermSym]
  have hB1 : Set.EqOn (f1Piece (f1ToDrop 1 B) 1) (fun q => b q.1) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, B, f1TwoTermSym]
  have hG0 : Set.EqOn (f1Piece (f1ToDrop 0 G) 0) (fun q => g q.1) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, G, f1OfDrop, f1DropQ0]
  have hBr : ∀ r, 2 ≤ r → Set.EqOn (f1Piece (f1ToDrop 1 B) r) (fun _ => 0) U := fun r hr q _ => by
    simp only [f1Piece, f1ToDrop, B, f1TwoTermSym,
      show (1 : ℤ) - (r : ℤ) ≠ 1 by omega, show (1 : ℤ) - (r : ℤ) ≠ 0 by omega, ↓reduceIte]
  have hGs : ∀ s, 1 ≤ s → Set.EqOn (f1Piece (f1ToDrop 0 G) s) (fun _ => 0) U := fun s hs q _ => by
    simp only [f1Piece, f1ToDrop, G, f1OfDrop, f1DropQ0]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  have hProdZero : ∀ (k : ℕ), 2 ≤ k → ∀ q ∈ U,
      f1DropProd (f1ToDrop 1 B) (f1ToDrop 0 G) k q.1 q.2 = 0 ∧
      f1DropProd (f1ToDrop 0 G) (f1ToDrop 1 B) k q.1 q.2 = 0 := by
    intro k hk q hq
    constructor
    · simp only [f1DropProd]
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
      have hrs : r + s ≤ k := by
        have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
      by_cases hs0 : s = 0
      · subst hs0
        match r with
        | 0 =>
            refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
            rw [h4b2_f1IterP_of_linearP_zero hUo hSub ha hB0 (α := α) (by omega) hq]; simp
        | 1 =>
            refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
            have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
            rw [h4b2_f1IterP_of_coord_zero hUo hSub hb hB1 hαne hq]; simp
        | r + 2 =>
            refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
            have hP0 : f1IterP α (f1Piece (f1ToDrop 1 B) (r + 2)) q = 0 := by
              by_cases hα0 : α = 0
              · subst hα0; simpa [f1IterP] using hBr (r + 2) (by omega) hq
              · exact h4b2_f1IterP_of_coord_zero hUo hSub (analyticOnNhd_const (v := (0 : ℂ)))
                  (hBr (r + 2) (by omega)) hα0 hq
            rw [hP0]; simp
      · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
        have hY0 : f1IterY α (f1Piece (f1ToDrop 0 G) s) q = 0 := by
          rw [h4b2_f1IterY_of_coord hUo hSub (analyticOnNhd_const (v := (0 : ℂ))) (hGs s (by omega)) α hq,
            h4b2_coordIterY_zero]
        rw [hY0]; simp
    · simp only [f1DropProd]
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
      have hrs : r + s ≤ k := by
        have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hsk : s < k
        · refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
          have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
          rw [h4b2_f1IterP_of_coord_zero hUo hSub hg hG0 hαne hq]; simp
        · have hseq : s = k := by omega
          subst hseq
          refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
          have hα0 : α = 0 := by
            ext i; fin_cases i
            · change α 0 = 0; omega
            · change α 1 = 0; omega
            · change α 2 = 0; omega
          subst hα0; simp [f1IterY, hBr s hk hq]
      · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
        have hP0 : f1IterP α (f1Piece (f1ToDrop 0 G) r) q = 0 := by
          by_cases hα0 : α = 0
          · subst hα0; simpa [f1IterP] using hGs r (by omega) hq
          · exact h4b2_f1IterP_of_coord_zero hUo hSub (analyticOnNhd_const (v := (0 : ℂ)))
              (hGs r (by omega)) hα0 hq
        rw [hP0]; simp
  intro d q hq
  simp only [f1ZComm, f1ZSub, f1ZProd, f1OfDrop, add_zero, zero_add]
  by_cases hd1 : d = 1
  · subst hd1
    simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, B, G,
      f1TwoTermSym, mul_comm]
  · by_cases hd0 : d = 0
    · subst hd0
      have hle : (0 : ℤ) ≤ 1 := by omega
      have hnat : ((1 : ℤ) - 0).toNat = 1 := rfl
      have hB0p : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 1 B) 0) q = a i q.1 :=
        fun i => h4b2_f1DP_of_linearP hUo hSub ha hB0 i hq
      have hG0y : ∀ i : Fin 3, f1DY i (f1Piece (f1ToDrop 0 G) 0) q = coordDY i g q.1 :=
        fun i => h4b2_f1DY_of_coord hUo hSub hg hG0 i hq
      have hG0p : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 G) 0) q = 0 :=
        fun i => h4b2_f1DP_of_coord hUo hSub hg hG0 i hq
      have hG10 : f1Piece (f1ToDrop 0 G) 1 q = 0 := hGs 1 le_rfl hq
      have hB10 : f1Piece (f1ToDrop 1 B) 1 q = b q.1 := hB1 hq
      have hG00 : f1Piece (f1ToDrop 0 G) 0 q = g q.1 := hG0 hq
      simp only [hle, ↓reduceIte, hnat, le_refl, sub_self, Int.toNat_zero, f1DropQ0,
        f1DropProd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, h4b2_f1MultiSum_one, h4b2_f1MultiSum_zero,
        h4b2_f1MultiFact_zero, h4b2_f1MultiFact_e0, h4b2_f1MultiFact_e1, h4b2_f1MultiFact_e2,
        h4b2_f1IterP_zero, h4b2_f1IterP_e0, h4b2_f1IterP_e1, h4b2_f1IterP_e2,
        h4b2_f1IterY_zero, h4b2_f1IterY_e0, h4b2_f1IterY_e1, h4b2_f1IterY_e2, Prod.mk.eta,
        Nat.cast_one, inv_one, one_mul, hB0p, hG0y, hG0p, hG10, hB10, hG00, Fin.sum_univ_three]
      ring
    · by_cases hle1 : d ≤ 1
      · have hge2 : 2 ≤ (1 - d).toNat := by omega
        have hle0 : d ≤ 0 := by omega
        have hne0 : (0 - d).toNat ≠ 0 := by omega
        simp only [hle1, hle0, ↓reduceIte, f1DropQ0, hne0]
        rw [(hProdZero (1 - d).toNat hge2 q hq).1, (hProdZero (1 - d).toNat hge2 q hq).2, sub_self]
      · simp [hle1, show ¬ d ≤ 0 by omega]

/-- Exact commutator `[f1TwoTermSym a b, f1TwoTermSym c e]` is purely a two-term first-order symbol
(zero drops for `d ≤ -1`)! -/
private lemma h4b2_f1ZComm_twoTerm_twoTerm {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {a c : Fin 3 → F1Coord → ℂ} {b e : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (a j) U_Y) (hb : AnalyticOnNhd ℂ b U_Y)
    (hc : ∀ j : Fin 3, AnalyticOnNhd ℂ (c j) U_Y) (he : AnalyticOnNhd ℂ e U_Y) :
    f1ZEqOn U (f1ZComm 1 1 (f1TwoTermSym a b) (f1TwoTermSym c e))
      (f1TwoTermSym
        (fun j y => ∑ i : Fin 3, (a i y * coordDY i (c j) y - c i y * coordDY i (a j) y))
        (fun y => ∑ i : Fin 3, (a i y * coordDY i e y - c i y * coordDY i b y))) := by
  set B := f1TwoTermSym a b
  set A := f1TwoTermSym c e
  have hB0 : Set.EqOn (f1Piece (f1ToDrop 1 B) 0) (fun q => ∑ j : Fin 3, a j q.1 * q.2 j) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, B, f1TwoTermSym]
  have hB1 : Set.EqOn (f1Piece (f1ToDrop 1 B) 1) (fun q => b q.1) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, B, f1TwoTermSym]
  have hA0 : Set.EqOn (f1Piece (f1ToDrop 1 A) 0) (fun q => ∑ j : Fin 3, c j q.1 * q.2 j) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, A, f1TwoTermSym]
  have hA1 : Set.EqOn (f1Piece (f1ToDrop 1 A) 1) (fun q => e q.1) U :=
    fun q _ => by simp [f1Piece, f1ToDrop, A, f1TwoTermSym]
  have hBr : ∀ r, 2 ≤ r → Set.EqOn (f1Piece (f1ToDrop 1 B) r) (fun _ => 0) U := fun r hr q _ => by
    simp only [f1Piece, f1ToDrop, B, f1TwoTermSym,
      show (1 : ℤ) - (r : ℤ) ≠ 1 by omega, show (1 : ℤ) - (r : ℤ) ≠ 0 by omega, ↓reduceIte]
  have hAr : ∀ r, 2 ≤ r → Set.EqOn (f1Piece (f1ToDrop 1 A) r) (fun _ => 0) U := fun r hr q _ => by
    simp only [f1Piece, f1ToDrop, A, f1TwoTermSym,
      show (1 : ℤ) - (r : ℤ) ≠ 1 by omega, show (1 : ℤ) - (r : ℤ) ≠ 0 by omega, ↓reduceIte]
  have hProd3 : ∀ (a1 c1 : Fin 3 → F1Coord → ℂ) (b1 e1 : F1Coord → ℂ),
      (∀ j, AnalyticOnNhd ℂ (a1 j) U_Y) → AnalyticOnNhd ℂ b1 U_Y →
      (∀ j, AnalyticOnNhd ℂ (c1 j) U_Y) → AnalyticOnNhd ℂ e1 U_Y →
      ∀ k : ℕ, 3 ≤ k → ∀ q ∈ U,
        f1DropProd (f1ToDrop 1 (f1TwoTermSym a1 b1)) (f1ToDrop 1 (f1TwoTermSym c1 e1)) k q.1 q.2 = 0 := by
    intro a1 c1 b1 e1 ha1 hb1 hc1 he1 k hk q hq
    have hL0 : Set.EqOn (f1Piece (f1ToDrop 1 (f1TwoTermSym a1 b1)) 0)
        (fun w => ∑ j : Fin 3, a1 j w.1 * w.2 j) U := fun _ _ => by simp [f1Piece, f1ToDrop, f1TwoTermSym]
    have hL1 : Set.EqOn (f1Piece (f1ToDrop 1 (f1TwoTermSym a1 b1)) 1) (fun w => b1 w.1) U :=
      fun _ _ => by simp [f1Piece, f1ToDrop, f1TwoTermSym]
    have hLr : ∀ r, 2 ≤ r → Set.EqOn (f1Piece (f1ToDrop 1 (f1TwoTermSym a1 b1)) r) (fun _ => 0) U :=
      fun r hr _ _ => by
        simp only [f1Piece, f1ToDrop, f1TwoTermSym,
          show (1 : ℤ) - (r : ℤ) ≠ 1 by omega, show (1 : ℤ) - (r : ℤ) ≠ 0 by omega, ↓reduceIte]
    have hRr : ∀ s, 2 ≤ s → Set.EqOn (f1Piece (f1ToDrop 1 (f1TwoTermSym c1 e1)) s) (fun _ => 0) U :=
      fun s hs _ _ => by
        simp only [f1Piece, f1ToDrop, f1TwoTermSym,
          show (1 : ℤ) - (s : ℤ) ≠ 1 by omega, show (1 : ℤ) - (s : ℤ) ≠ 0 by omega, ↓reduceIte]
    simp only [f1DropProd]
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
    have hrs : r + s ≤ k := by have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
    match r, s with
    | 0, 0 =>
        refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
        rw [h4b2_f1IterP_of_linearP_zero hUo hSub ha1 hL0 (α := α) (by omega) hq]; simp
    | 0, 1 =>
        refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
        rw [h4b2_f1IterP_of_linearP_zero hUo hSub ha1 hL0 (α := α) (by omega) hq]; simp
    | 1, 0 =>
        refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
        have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
        rw [h4b2_f1IterP_of_coord_zero hUo hSub hb1 hL1 hαne hq]; simp
    | 1, 1 =>
        refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
        have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
        rw [h4b2_f1IterP_of_coord_zero hUo hSub hb1 hL1 hαne hq]; simp
    | r + 2, _ =>
        refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
        have hP0 : f1IterP α (f1Piece (f1ToDrop 1 (f1TwoTermSym a1 b1)) (r + 2)) q = 0 := by
          by_cases hα0 : α = 0
          · subst hα0; simpa [f1IterP] using hLr (r + 2) (by omega) hq
          · exact h4b2_f1IterP_of_coord_zero hUo hSub (analyticOnNhd_const (v := (0 : ℂ)))
              (hLr (r + 2) (by omega)) hα0 hq
        rw [hP0]; simp
    | _, s + 2 =>
        refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
        have hY0 : f1IterY α (f1Piece (f1ToDrop 1 (f1TwoTermSym c1 e1)) (s + 2)) q = 0 := by
          rw [h4b2_f1IterY_of_coord hUo hSub (analyticOnNhd_const (v := (0 : ℂ))) (hRr (s + 2) (by omega)) α hq,
            h4b2_coordIterY_zero]
        rw [hY0]; simp
  intro d q hq
  simp only [f1ZComm, f1ZSub, f1ZProd, f1OfDrop]
  by_cases hd2 : d = 2
  · subst hd2
    have h2 : (1 : ℤ) + 1 = 2 := rfl
    simp [h2, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, B, A,
      f1TwoTermSym, mul_comm]
  · by_cases hd1 : d = 1
    · subst hd1
      have hle : (1 : ℤ) ≤ 1 + 1 := by omega
      have hnat : ((1 : ℤ) + 1 - 1).toNat = 1 := rfl
      have hB0p : ∀ i, f1DP i (f1Piece (f1ToDrop 1 B) 0) q = a i q.1 :=
        fun i => h4b2_f1DP_of_linearP hUo hSub ha hB0 i hq
      have hA0p : ∀ i, f1DP i (f1Piece (f1ToDrop 1 A) 0) q = c i q.1 :=
        fun i => h4b2_f1DP_of_linearP hUo hSub hc hA0 i hq
      have hB0y : ∀ i, f1DY i (f1Piece (f1ToDrop 1 B) 0) q = ∑ j : Fin 3, coordDY i (a j) q.1 * q.2 j :=
        fun i => h4b2_f1DY_of_linearP hUo hSub ha hB0 i hq
      have hA0y : ∀ i, f1DY i (f1Piece (f1ToDrop 1 A) 0) q = ∑ j : Fin 3, coordDY i (c j) q.1 * q.2 j :=
        fun i => h4b2_f1DY_of_linearP hUo hSub hc hA0 i hq
      simp only [hle, ↓reduceIte, hnat, f1TwoTermSym, f1DropProd, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
        h4b2_f1MultiSum_one, h4b2_f1MultiSum_zero, h4b2_f1MultiFact_zero, h4b2_f1MultiFact_e0,
        h4b2_f1MultiFact_e1, h4b2_f1MultiFact_e2, h4b2_f1IterP_zero, h4b2_f1IterP_e0,
        h4b2_f1IterP_e1, h4b2_f1IterP_e2, h4b2_f1IterY_zero, h4b2_f1IterY_e0, h4b2_f1IterY_e1,
        h4b2_f1IterY_e2, Prod.mk.eta, Nat.cast_one, inv_one, one_mul, hB0p, hA0p, hB0y, hA0y,
        hB0 hq, hB1 hq, hA0 hq, hA1 hq, Fin.sum_univ_three]
      ring
    · by_cases hd0 : d = 0
      · subst hd0
        have hle : (0 : ℤ) ≤ 1 + 1 := by omega
        have hnat : ((1 : ℤ) + 1 - 0).toNat = 2 := rfl
        have hB0p2 : f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1ToDrop 1 B) 0) q * f1IterY α (f1Piece (f1ToDrop 1 A) 0) q) = 0 :=
          h4b2_f1MultiSum_zero_of_all fun α hα => by
            rw [h4b2_f1IterP_of_linearP_zero hUo hSub ha hB0 (α := α) (by omega) hq]; simp
        have hA0p2 : f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1ToDrop 1 A) 0) q * f1IterY α (f1Piece (f1ToDrop 1 B) 0) q) = 0 :=
          h4b2_f1MultiSum_zero_of_all fun α hα => by
            rw [h4b2_f1IterP_of_linearP_zero hUo hSub hc hA0 (α := α) (by omega) hq]; simp
        have hB0p : ∀ i, f1DP i (f1Piece (f1ToDrop 1 B) 0) q = a i q.1 :=
          fun i => h4b2_f1DP_of_linearP hUo hSub ha hB0 i hq
        have hA0p : ∀ i, f1DP i (f1Piece (f1ToDrop 1 A) 0) q = c i q.1 :=
          fun i => h4b2_f1DP_of_linearP hUo hSub hc hA0 i hq
        have hB1p : ∀ i, f1DP i (f1Piece (f1ToDrop 1 B) 1) q = 0 :=
          fun i => h4b2_f1DP_of_coord hUo hSub hb hB1 i hq
        have hA1p : ∀ i, f1DP i (f1Piece (f1ToDrop 1 A) 1) q = 0 :=
          fun i => h4b2_f1DP_of_coord hUo hSub he hA1 i hq
        have hB1y : ∀ i, f1DY i (f1Piece (f1ToDrop 1 B) 1) q = coordDY i b q.1 :=
          fun i => h4b2_f1DY_of_coord hUo hSub hb hB1 i hq
        have hA1y : ∀ i, f1DY i (f1Piece (f1ToDrop 1 A) 1) q = coordDY i e q.1 :=
          fun i => h4b2_f1DY_of_coord hUo hSub he hA1 i hq
        simp only [hle, ↓reduceIte, hnat, f1TwoTermSym, hd1, f1DropProd, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
          show 2 - 1 = 1 by rfl, Prod.mk.eta, hB0p2, hA0p2, h4b2_f1MultiSum_one,
          h4b2_f1MultiSum_zero, h4b2_f1MultiFact_zero, h4b2_f1MultiFact_e0, h4b2_f1MultiFact_e1,
          h4b2_f1MultiFact_e2, h4b2_f1IterP_zero, h4b2_f1IterP_e0, h4b2_f1IterP_e1, h4b2_f1IterP_e2,
          h4b2_f1IterY_zero, h4b2_f1IterY_e0, h4b2_f1IterY_e1, h4b2_f1IterY_e2,
          Nat.cast_one, inv_one, one_mul, hB0p, hA0p, hB1p, hA1p, hB1y, hA1y, hB1 hq, hA1 hq,
          hBr 2 le_rfl hq, hAr 2 le_rfl hq, Fin.sum_univ_three]
        ring
      · by_cases hle2 : d ≤ 1 + 1
        · have hge3 : 3 ≤ (1 + 1 - d).toNat := by omega
          simp only [hle2, ↓reduceIte, f1TwoTermSym, hd1, hd0]
          rw [hProd3 a c b e ha hb hc he _ hge3 q hq, hProd3 c a e b hc he ha hb _ hge3 q hq, sub_self]
        · have hle2' : ¬ d ≤ 2 := by omega
          simp [hle2', f1TwoTermSym, hd1, hd0]


/-! ### Block 3.2B.3: Pure-Rational Cayley-Disk Flow and Global `flatPhi1Op`, `flatPhi2Op`, `flatPhiOp` -/

private lemma h4b2_f4FamilyIsAnalytic_twoTerm
    {D_t : Set ℂ} {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {a : ℂ → Fin 3 → F1Coord → ℂ} {b : ℂ → F1Coord → ℂ}
    (hDo : IsOpen D_t) (hUo : IsOpen U) (hUc : f1IsConic U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => a x.1 j x.2) (D_t ×ˢ U_Y))
    (hb : AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => b x.1 x.2) (D_t ×ˢ U_Y)) :
    f4FamilyIsAnalytic 1 (D_t ×ˢ (Set.univ : Set ℂ)) U
      (fun x : ℂ × ℂ => f1TwoTermSym (a x.1) (b x.1)) := by
  have h0_ana : AnalyticOnNhd ℂ
      (fun x : (ℂ × ℂ) × F1PhasePt => f1TwoTermSym (a x.1.1) (b x.1.1) 1 x.2.1 x.2.2)
      ((D_t ×ˢ (Set.univ : Set ℂ)) ×ˢ U) := by
    intro x hx
    have hfun : (fun z : (ℂ × ℂ) × F1PhasePt => f1TwoTermSym (a z.1.1) (b z.1.1) 1 z.2.1 z.2.2) =
        fun z => ∑ j : Fin 3, a z.1.1 j z.2.1 * z.2.2 j := by
      funext z; simp [f1TwoTermSym]
    rw [hfun]
    have hmap : AnalyticAt ℂ (fun z : (ℂ × ℂ) × F1PhasePt => (z.1.1, z.2.1)) x :=
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt))).analyticAt x
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    have hpj : AnalyticAt ℂ (fun z : (ℂ × ℂ) × F1PhasePt => z.2.2 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) j).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt))).analyticAt x
    exact (AnalyticAt.comp (g := fun y : ℂ × F1Coord => a y.1 j y.2)
      (f := fun z : (ℂ × ℂ) × F1PhasePt => (z.1.1, z.2.1))
      (ha j (x.1.1, x.2.1) ⟨hx.1.1, hSub x.2 hx.2⟩) hmap).mul hpj
  have h1_ana : AnalyticOnNhd ℂ
      (fun x : (ℂ × ℂ) × F1PhasePt => f1TwoTermSym (a x.1.1) (b x.1.1) 0 x.2.1 x.2.2)
      ((D_t ×ˢ (Set.univ : Set ℂ)) ×ˢ U) := by
    intro x hx
    have hfun : (fun z : (ℂ × ℂ) × F1PhasePt => f1TwoTermSym (a z.1.1) (b z.1.1) 0 z.2.1 z.2.2) =
        fun z => b z.1.1 z.2.1 := by
      funext z; simp [f1TwoTermSym]
    rw [hfun]
    have hmap : AnalyticAt ℂ (fun z : (ℂ × ℂ) × F1PhasePt => (z.1.1, z.2.1)) x :=
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt))).analyticAt x
    exact AnalyticAt.comp (g := fun y : ℂ × F1Coord => b y.1 y.2)
      (f := fun z : (ℂ × ℂ) × F1PhasePt => (z.1.1, z.2.1))
      (hb (x.1.1, x.2.1) ⟨hx.1.1, hSub x.2 hx.2⟩) hmap
  refine ⟨⟨hDo.prod isOpen_univ, hUo, hUc,
    fun x _ d hd _ _ => by simp [f1TwoTermSym, show d ≠ 1 by omega, show d ≠ 0 by omega],
    fun r => ?_⟩, fun S K hS hSD hK hKU => ?_⟩
  · match r with
    | 0 =>
        refine ⟨by simpa using h0_ana, fun x _ q _ c _ => ?_⟩
        simp only [f1ZPiece, f1TwoTermSym, Nat.cast_zero, sub_zero, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, zpow_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    | 1 =>
        refine ⟨by simpa using h1_ana, fun x _ q _ c _ => by simp [f1ZPiece, f1TwoTermSym]⟩
    | r + 2 =>
        have hz : (fun x : (ℂ × ℂ) × F1PhasePt =>
            f1TwoTermSym (a x.1.1) (b x.1.1) (1 - ((r + 2 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 := by
          funext x; simp only [f1TwoTermSym,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
        refine ⟨by rw [hz]; exact analyticOnNhd_const, fun x _ q _ c _ => ?_⟩
        simp only [f1ZPiece, f1TwoTermSym,
          show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
          show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, mul_zero]
  · have hSK : IsCompact (S ×ˢ K) := hS.prod hK
    have hSKsub : S ×ˢ K ⊆ (D_t ×ˢ (Set.univ : Set ℂ)) ×ˢ U := Set.prod_mono hSD hKU
    obtain ⟨M0, hM0⟩ := hSK.exists_bound_of_continuousOn (h0_ana.continuousOn.mono hSKsub)
    obtain ⟨M1, hM1⟩ := hSK.exists_bound_of_continuousOn (h1_ana.continuousOn.mono hSKsub)
    refine ⟨max (max M0 M1) 0, 1, le_max_right _ _, zero_lt_one, fun x hx =>
      ⟨le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    match r with
    | 0 =>
        have h := hM0 (x, q) ⟨hx, hq⟩
        simpa [f1ToDrop] using le_trans h (le_trans (le_max_left M0 M1) (le_max_left _ 0))
    | 1 =>
        have h := hM1 (x, q) ⟨hx, hq⟩
        simpa [f1ToDrop] using le_trans h (le_trans (le_max_right M0 M1) (le_max_left _ 0))
    | r + 2 =>
        have hz : f1ToDrop 1 (f1TwoTermSym (a x.1) (b x.1)) (r + 2) q.1 q.2 = 0 := by
          simp only [f1ToDrop, f1TwoTermSym,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
            show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
        dsimp only; rw [hz, norm_zero]; positivity

private lemma h4b2_f4FamilyIsFormalAnalytic_twoTerm
    {D_t : Set ℂ} {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {a : ℂ → Fin 3 → F1Coord → ℂ} {b : ℂ → F1Coord → ℂ}
    (hDo : IsOpen D_t) (hUo : IsOpen U) (hUc : f1IsConic U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (ha : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => a x.1 j x.2) (D_t ×ˢ U_Y))
    (hb : AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => b x.1 x.2) (D_t ×ˢ U_Y)) :
    f4FamilyIsFormalAnalytic 1 D_t U (fun s => f1TwoTermSym (a s) (b s)) := by
  refine ⟨hDo, hUo, hUc,
    fun s _ d hd _ _ => by simp [f1TwoTermSym, show d ≠ 1 by omega, show d ≠ 0 by omega],
    fun r => ?_⟩
  have hmap : ∀ x : ℂ × F1PhasePt, AnalyticAt ℂ (fun z : ℂ × F1PhasePt => (z.1, z.2.1)) x := fun x =>
    ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
      ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))).analyticAt x
  match r with
  | 0 =>
      refine ⟨fun x hx => ?_, fun s _ q _ c _ => by
        simp only [f1ZPiece, f1TwoTermSym, Nat.cast_zero, sub_zero, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, zpow_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring⟩
      have hfun : (fun z : ℂ × F1PhasePt => f1TwoTermSym (a z.1) (b z.1) (1 - ((0 : ℕ) : ℤ)) z.2.1 z.2.2) =
          fun z => ∑ j : Fin 3, a z.1 j z.2.1 * z.2.2 j := by funext z; simp [f1TwoTermSym]
      rw [hfun]
      refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
      have hpj : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => z.2.2 j) x :=
        ((ContinuousLinearMap.proj (R := ℂ) j).comp
          ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))).analyticAt x
      exact (AnalyticAt.comp (g := fun y : ℂ × F1Coord => a y.1 j y.2)
        (f := fun z : ℂ × F1PhasePt => (z.1, z.2.1))
        (ha j (x.1, x.2.1) ⟨hx.1, hSub x.2 hx.2⟩) (hmap x)).mul hpj
  | 1 =>
      refine ⟨fun x hx => ?_, fun s _ q _ c _ => by simp [f1ZPiece, f1TwoTermSym]⟩
      have hfun : (fun z : ℂ × F1PhasePt => f1TwoTermSym (a z.1) (b z.1) (1 - ((1 : ℕ) : ℤ)) z.2.1 z.2.2) =
          fun z => b z.1 z.2.1 := by funext z; simp [f1TwoTermSym]
      rw [hfun]
      exact AnalyticAt.comp (g := fun y : ℂ × F1Coord => b y.1 y.2)
        (f := fun z : ℂ × F1PhasePt => (z.1, z.2.1))
        (hb (x.1, x.2.1) ⟨hx.1, hSub x.2 hx.2⟩) (hmap x)
  | r + 2 =>
      have hz : (fun z : ℂ × F1PhasePt => f1TwoTermSym (a z.1) (b z.1) (1 - ((r + 2 : ℕ) : ℤ)) z.2.1 z.2.2) =
          fun _ => 0 := by
        funext z; simp only [f1TwoTermSym,
          show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
          show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      refine ⟨by rw [hz]; exact analyticOnNhd_const, fun s _ q _ c _ => ?_⟩
      simp only [f1ZPiece, f1TwoTermSym,
        show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 by omega,
        show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, mul_zero]

private lemma h4b2_f4FamilyIsFormalAnalytic_coord
    {D_t : Set ℂ} {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {g : ℂ → F1Coord → ℂ}
    (hDo : IsOpen D_t) (hUo : IsOpen U) (hUc : f1IsConic U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => g x.1 x.2) (D_t ×ˢ U_Y)) :
    f4FamilyIsFormalAnalytic 0 D_t U (fun s => f1OfDrop 0 (f1DropQ0 fun q => g s q.1)) := by
  refine ⟨hDo, hUo, hUc,
    fun s _ d hd _ _ => by simp [f1OfDrop, show ¬ d ≤ 0 by omega], fun r => ?_⟩
  cases r with
  | zero =>
      refine ⟨fun x hx => ?_, fun s _ q _ c _ => by simp [f1ZPiece, f1OfDrop, f1DropQ0]⟩
      have hfun : (fun z : ℂ × F1PhasePt =>
          f1OfDrop 0 (f1DropQ0 fun q => g z.1 q.1) (0 - ((0 : ℕ) : ℤ)) z.2.1 z.2.2) =
          fun z => g z.1 z.2.1 := by funext z; simp [f1OfDrop, f1DropQ0]
      rw [hfun]
      have hmap : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => (z.1, z.2.1)) x :=
        ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
          ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))).analyticAt x
      exact AnalyticAt.comp (g := fun y : ℂ × F1Coord => g y.1 y.2)
        (f := fun z : ℂ × F1PhasePt => (z.1, z.2.1))
        (hg (x.1, x.2.1) ⟨hx.1, hSub x.2 hx.2⟩) hmap
  | succ r =>
      have hz : (fun z : ℂ × F1PhasePt =>
          f1OfDrop 0 (f1DropQ0 fun q => g z.1 q.1) (0 - ((r + 1 : ℕ) : ℤ)) z.2.1 z.2.2) =
          fun _ => 0 := by
        funext z; simp only [f1OfDrop, f1DropQ0]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      refine ⟨by rw [hz]; exact analyticOnNhd_const, fun s _ q _ c _ => ?_⟩
      simp only [f1ZPiece, f1OfDrop, f1DropQ0]
      split_ifs with h1 h2
      · omega
      · simp
      · simp


private def flatPhi1 (y : P9Pt) : P9Pt :=
  ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]

private def flatPhi2 (y : P9Pt) : P9Pt :=
  ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]

/-- Exact classical phase-space lift of `flatPhi1`. -/
private def flatPhi1Phase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 / q.1 1, (q.1 1)⁻¹, q.1 2],
   ![q.1 1 * q.2 0, -q.1 0 * q.1 1 * q.2 0 - (q.1 1) ^ 2 * q.2 1, q.2 2])

/-- Exact classical phase-space lift of `flatPhi2`. -/
private def flatPhi2Phase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 / q.1 2, q.1 1, (q.1 2)⁻¹],
   ![q.1 2 * q.2 0, q.2 1, -q.1 0 * q.1 2 * q.2 0 - (q.1 2) ^ 2 * q.2 2])

private lemma flatPhi1Phase_eq_symplect {q : F1PhasePt} (hp0 : q.2 0 ≠ 0) (hy1 : q.1 1 ≠ 0) :
    f1ContactSymplect flatPhi1 (fun y => (y 1)⁻¹) q = flatPhi1Phase q := by
  ext i <;> fin_cases i <;>
    simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, flatPhi1, flatPhi1Phase] <;>
    field_simp [hp0, hy1]

private lemma flatPhi2Phase_eq_symplect {q : F1PhasePt} (hp0 : q.2 0 ≠ 0) (hy2 : q.1 2 ≠ 0) :
    f1ContactSymplect flatPhi2 (fun y => (y 4)⁻¹) q = flatPhi2Phase q := by
  ext i <;> fin_cases i <;>
    simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, flatPhi2, flatPhi2Phase] <;>
    field_simp [hp0, hy2]

private lemma flatPhi1Phase_invol {q : F1PhasePt} (hy1 : q.1 1 ≠ 0) :
    flatPhi1Phase (flatPhi1Phase q) = q := by
  ext i <;> fin_cases i
  · simp [flatPhi1Phase]; field_simp [hy1]
  · simp [flatPhi1Phase]
  · rfl
  · simp [flatPhi1Phase, hy1]
  · simp [flatPhi1Phase]; field_simp [hy1]; ring
  · rfl

private def flatRatD (s z : ℂ) : ℂ := (1 - s ^ 2) - 2 * Complex.I * s * z

private def flatRatN (s z : ℂ) : ℂ := (1 - s ^ 2) * z - 2 * Complex.I * s

private def flatRatA (s : ℂ) : Fin 3 → F1Coord → ℂ
  | 0 => fun y => (2 * Complex.I / (1 + s ^ 2)) * (y 0 * y 1)
  | 1 => fun y => (2 * Complex.I / (1 + s ^ 2)) * ((y 1) ^ 2 - 1)
  | 2 => fun _ => 0

private def flatRatB0 (s : ℂ) (y : F1Coord) : ℂ :=
  (3 * Complex.I / (1 + s ^ 2)) * y 1

private def flatRatB (s : ℂ) : F1ZSym :=
  f1TwoTermSym (flatRatA s) (flatRatB0 s)

private def flatRatH (s : ℂ) (q : F1PhasePt) : ℂ :=
  ∑ j : Fin 3, flatRatA s j q.1 * q.2 j

private def flatRatPhi (s : ℂ) (q : F1PhasePt) : F1PhasePt :=
  let D := flatRatD s (q.1 1)
  let N := flatRatN s (q.1 1)
  let u := 1 + s ^ 2
  (![u * q.1 0 / D, N / D, q.1 2],
   ![(D / u) * q.2 0,
     (-2 * Complex.I * s / u ^ 2) * q.1 0 * D * q.2 0 + (D ^ 2 / u ^ 2) * q.2 1,
     q.2 2])

private def flatRatPsi (s : ℂ) (q : F1PhasePt) : F1PhasePt :=
  flatRatPhi (-s) q

private def flatRatTimeDom : Set ℂ :=
  {s : ℂ | -(1 / 10 : ℝ) < s.re ∧ s.re < 11 / 10 ∧ |s.im| < 1 / 50}

private def flatCayleyDiskY (r : ℝ) : Set F1Coord :=
  {y : F1Coord | ‖y 1 - 1‖ < r * ‖y 1 + 1‖}

private def flatCayleyDisk (r : ℝ) : Set F1PhasePt :=
  {q ∈ f1ConicSector | q.1 ∈ flatCayleyDiskY r}

private lemma flatRatTimeDom_star : f4IsStarTimeDom flatRatTimeDom := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num⟩, fun s hs σ hσ => ?_⟩
  · have h1 : IsOpen {s : ℂ | -(1 / 10 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s.re < 11 / 10} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {s : ℂ | |s.im| < 1 / 50} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter h3)
  · have hre : ((σ : ℂ) * s).re = σ * s.re := by simp
    have him : |((σ : ℂ) * s).im| = σ * |s.im| := by simp [abs_mul, abs_of_nonneg hσ.1]
    rw [flatRatTimeDom, Set.mem_ofPred_eq, hre, him]
    have h0 := hs.1; have h1 := hs.2.1; have h2 := hs.2.2
    have habs : 0 ≤ |s.im| := abs_nonneg _
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hσ.1, hσ.2]

private lemma flatRatTimeDom_mem_one : (1 : ℂ) ∈ flatRatTimeDom := by
  simp [flatRatTimeDom]; norm_num

private lemma flatRatTimeDom_one_add_sq_ne {s : ℂ} (hs : s ∈ flatRatTimeDom) : 1 + s ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, Complex.zero_re] at hre
  have him : |s.im| < 1 / 50 := hs.2.2
  have hsq : s.im * s.im < (1 / 50 : ℝ) * (1 / 50) := by
    have h1 := abs_lt.mp him; nlinarith
  nlinarith [mul_self_nonneg s.re]

private lemma flatRatTimeDom_cayley_bound {s : ℂ} (hs : s ∈ flatRatTimeDom) :
    1 - Complex.I * s ≠ 0 ∧ 1 + Complex.I * s ≠ 0 ∧
    ‖(1 + Complex.I * s) ^ 2‖ ≤ (11 / 10 : ℝ) * ‖(1 - Complex.I * s) ^ 2‖ ∧
    ‖(1 - Complex.I * s) ^ 2‖ ≤ (11 / 10 : ℝ) * ‖(1 + Complex.I * s) ^ 2‖ := by
  have him : -(1 / 50 : ℝ) < s.im ∧ s.im < 1 / 50 := abs_lt.mp hs.2.2
  have hm_ne : 1 - Complex.I * s ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, sub_neg_eq_add, Complex.zero_re] at hre; linarith
  have hp_ne : 1 + Complex.I * s ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.zero_re] at hre; linarith
  have hn1 : ‖1 + Complex.I * s‖ ^ 2 = (1 - s.im) ^ 2 + s.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; ring
  have hn2 : ‖1 - Complex.I * s‖ ^ 2 = (1 + s.im) ^ 2 + s.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  refine ⟨hm_ne, hp_ne, ?_, ?_⟩
  · rw [norm_pow, norm_pow, hn1, hn2]; nlinarith [sq_nonneg s.re, sq_nonneg s.im]
  · rw [norm_pow, norm_pow, hn1, hn2]; nlinarith [sq_nonneg s.re, sq_nonneg s.im]

private lemma flatRat_cayley_identities (s z : ℂ) :
    flatRatN s z - flatRatD s z = (1 + Complex.I * s) ^ 2 * (z - 1) ∧
    flatRatN s z + flatRatD s z = (1 - Complex.I * s) ^ 2 * (z + 1) ∧
    2 * flatRatD s z = (1 - Complex.I * s) ^ 2 * (z + 1) - (1 + Complex.I * s) ^ 2 * (z - 1) := by
  have hI2 : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [flatRatN, flatRatD]; linear_combination (-(s ^ 2 * (z - 1))) * hI2
  · simp only [flatRatN, flatRatD]; linear_combination (-(s ^ 2 * (z + 1))) * hI2
  · simp only [flatRatD]; linear_combination (-2 * s ^ 2) * hI2

private lemma flatRatD_ne_zero {s : ℂ} (hs : s ∈ flatRatTimeDom) {r : ℝ} (hr : r ≤ 85 / 100)
    {z : ℂ} (hz : ‖z - 1‖ < r * ‖z + 1‖) : flatRatD s z ≠ 0 ∧ flatRatD (-s) z ≠ 0 := by
  have hcb := flatRatTimeDom_cayley_bound hs
  have hzp : 0 < ‖z + 1‖ := by
    by_contra hle; push Not at hle
    have hz0 : z + 1 = 0 := norm_le_zero_iff.mp hle
    have hzm : z - 1 = -2 := by linear_combination hz0
    rw [hzm, hz0, norm_zero, mul_zero, norm_neg] at hz; norm_num at hz
  have hr0 : 0 ≤ r * ‖z + 1‖ := le_trans (norm_nonneg _) (le_of_lt hz)
  have hpos1 : 0 < ‖(1 - Complex.I * s) ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hcb.1)
  have hpos2 : 0 < ‖(1 + Complex.I * s) ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hcb.2.1)
  constructor
  · intro hD
    have h2 := (flatRat_cayley_identities s z).2.2
    rw [hD, mul_zero] at h2
    have heq : (1 - Complex.I * s) ^ 2 * (z + 1) = (1 + Complex.I * s) ^ 2 * (z - 1) :=
      sub_eq_zero.mp h2.symm
    have hnorm := congrArg norm heq
    rw [norm_mul, norm_mul] at hnorm
    have hlt : ‖(1 + Complex.I * s) ^ 2‖ * ‖z - 1‖ < ‖(1 - Complex.I * s) ^ 2‖ * ‖z + 1‖ := by
      calc ‖(1 + Complex.I * s) ^ 2‖ * ‖z - 1‖
          < ‖(1 + Complex.I * s) ^ 2‖ * (r * ‖z + 1‖) := mul_lt_mul_of_pos_left hz hpos2
        _ ≤ ((11 / 10 : ℝ) * ‖(1 - Complex.I * s) ^ 2‖) * ((85 / 100 : ℝ) * ‖z + 1‖) :=
            mul_le_mul hcb.2.2.1 (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) hr0 (by positivity)
        _ < ‖(1 - Complex.I * s) ^ 2‖ * ‖z + 1‖ := by nlinarith [mul_pos hpos1 hzp]
    linarith
  · intro hD
    have h2 := (flatRat_cayley_identities (-s) z).2.2
    rw [hD, mul_zero] at h2
    have heq : (1 + Complex.I * s) ^ 2 * (z + 1) = (1 - Complex.I * s) ^ 2 * (z - 1) := by
      have h0 := sub_eq_zero.mp h2.symm; linear_combination h0
    have hnorm := congrArg norm heq
    rw [norm_mul, norm_mul] at hnorm
    have hlt : ‖(1 - Complex.I * s) ^ 2‖ * ‖z - 1‖ < ‖(1 + Complex.I * s) ^ 2‖ * ‖z + 1‖ := by
      calc ‖(1 - Complex.I * s) ^ 2‖ * ‖z - 1‖
          < ‖(1 - Complex.I * s) ^ 2‖ * (r * ‖z + 1‖) := mul_lt_mul_of_pos_left hz hpos1
        _ ≤ ((11 / 10 : ℝ) * ‖(1 + Complex.I * s) ^ 2‖) * ((85 / 100 : ℝ) * ‖z + 1‖) :=
            mul_le_mul hcb.2.2.2 (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) hr0 (by positivity)
        _ < ‖(1 + Complex.I * s) ^ 2‖ * ‖z + 1‖ := by nlinarith [mul_pos hpos2 hzp]
    linarith

private lemma flatRatPhi_maps_cayley {s : ℂ} (hs : s ∈ flatRatTimeDom)
    {r1 r2 : ℝ} (hr1 : r1 ≤ 85 / 100) (hstep : (11 / 10 : ℝ) * r1 ≤ r2)
    {q : F1PhasePt} (hq : q ∈ flatCayleyDisk r1) :
    flatRatPhi s q ∈ flatCayleyDisk r2 ∧ flatRatPsi s q ∈ flatCayleyDisk r2 := by
  have hD := flatRatD_ne_zero hs hr1 hq.2
  have hu := flatRatTimeDom_one_add_sq_ne hs
  have hcb := flatRatTimeDom_cayley_bound hs
  have hp0 : q.2 0 ≠ 0 := hq.1
  have hstep_map : ∀ (t : ℂ), flatRatD t (q.1 1) ≠ 0 → 1 + t ^ 2 ≠ 0 →
      ‖(1 + Complex.I * t) ^ 2‖ ≤ (11 / 10 : ℝ) * ‖(1 - Complex.I * t) ^ 2‖ →
      1 - Complex.I * t ≠ 0 → flatRatPhi t q ∈ flatCayleyDisk r2 := by
    intro t hDt hut htcb htm
    refine ⟨mul_ne_zero (div_ne_zero hDt hut) hp0, ?_⟩
    change ‖flatRatN t (q.1 1) / flatRatD t (q.1 1) - 1‖ <
      r2 * ‖flatRatN t (q.1 1) / flatRatD t (q.1 1) + 1‖
    have hsub : flatRatN t (q.1 1) / flatRatD t (q.1 1) - 1 =
        ((1 + Complex.I * t) ^ 2 * (q.1 1 - 1)) / flatRatD t (q.1 1) := by
      rw [div_sub_one hDt, (flatRat_cayley_identities t (q.1 1)).1]
    have hadd : flatRatN t (q.1 1) / flatRatD t (q.1 1) + 1 =
        ((1 - Complex.I * t) ^ 2 * (q.1 1 + 1)) / flatRatD t (q.1 1) := by
      rw [div_add_one hDt, (flatRat_cayley_identities t (q.1 1)).2.1]
    rw [hsub, hadd, norm_div, norm_div, norm_mul, norm_mul]
    have hDpos : 0 < ‖flatRatD t (q.1 1)‖ := norm_pos_iff.mpr hDt
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hDpos]
    have hzp : 0 < ‖q.1 1 + 1‖ := by
      by_contra hle; push Not at hle
      have hz0 : q.1 1 + 1 = 0 := norm_le_zero_iff.mp hle
      have hzm : q.1 1 - 1 = -2 := by linear_combination hz0
      have hq2 : ‖q.1 1 - 1‖ < r1 * ‖q.1 1 + 1‖ := hq.2
      rw [hzm, hz0, norm_zero, mul_zero, norm_neg] at hq2; norm_num at hq2
    have hpos_m : 0 < ‖(1 - Complex.I * t) ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 htm)
    have hlt1 : ‖(1 + Complex.I * t) ^ 2‖ * ‖q.1 1 - 1‖ ≤
        (11 / 10 : ℝ) * ‖(1 - Complex.I * t) ^ 2‖ * ‖q.1 1 - 1‖ :=
      mul_le_mul_of_nonneg_right htcb (norm_nonneg _)
    have hlt2 : (11 / 10 : ℝ) * ‖(1 - Complex.I * t) ^ 2‖ * ‖q.1 1 - 1‖ <
        (11 / 10 : ℝ) * ‖(1 - Complex.I * t) ^ 2‖ * (r1 * ‖q.1 1 + 1‖) :=
      mul_lt_mul_of_pos_left hq.2 (by positivity)
    have hle3 : (11 / 10 : ℝ) * ‖(1 - Complex.I * t) ^ 2‖ * (r1 * ‖q.1 1 + 1‖) ≤
        r2 * (‖(1 - Complex.I * t) ^ 2‖ * ‖q.1 1 + 1‖) := by
      have : ((11 / 10 : ℝ) * r1) * (‖(1 - Complex.I * t) ^ 2‖ * ‖q.1 1 + 1‖) ≤
          r2 * (‖(1 - Complex.I * t) ^ 2‖ * ‖q.1 1 + 1‖) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      linarith
    exact lt_of_le_of_lt hlt1 (lt_of_lt_of_le hlt2 hle3)
  refine ⟨hstep_map s hD.1 hu hcb.2.2.1 hcb.1, ?_⟩
  have h1 : 1 + Complex.I * (-s) = 1 - Complex.I * s := by ring
  have h2 : 1 - Complex.I * (-s) = 1 + Complex.I * s := by ring
  exact hstep_map (-s) hD.2 (by simpa using hu) (by rw [h1, h2]; exact hcb.2.2.2) (by rw [h2]; exact hcb.2.1)

private lemma flatRatPhi_inv {s : ℂ} (hs : s ∈ flatRatTimeDom)
    {q : F1PhasePt} (hD : flatRatD s (q.1 1) ≠ 0) :
    flatRatPsi s (flatRatPhi s q) = q := by
  have hu := flatRatTimeDom_one_add_sq_ne hs
  have hI2 : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
  have hDinv : flatRatD (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) =
      (1 + s ^ 2) ^ 2 / flatRatD s (q.1 1) := by
    rw [eq_div_iff hD]
    change ((1 - (-s) ^ 2) - 2 * Complex.I * (-s) * (flatRatN s (q.1 1) / flatRatD s (q.1 1))) *
      flatRatD s (q.1 1) = (1 + s ^ 2) ^ 2
    field_simp [hD]
    simp only [flatRatD, flatRatN]; linear_combination (-4 * s ^ 2) * hI2
  have hNinv : flatRatN (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) =
      (1 + s ^ 2) ^ 2 * q.1 1 / flatRatD s (q.1 1) := by
    rw [eq_div_iff hD]
    change ((1 - (-s) ^ 2) * (flatRatN s (q.1 1) / flatRatD s (q.1 1)) - 2 * Complex.I * (-s)) *
      flatRatD s (q.1 1) = (1 + s ^ 2) ^ 2 * q.1 1
    field_simp [hD]
    simp only [flatRatD, flatRatN]; linear_combination (-4 * s ^ 2 * q.1 1) * hI2
  ext i <;> fin_cases i
  · change (1 + (-s) ^ 2) * ((1 + s ^ 2) * q.1 0 / flatRatD s (q.1 1)) /
      flatRatD (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) = q.1 0
    rw [hDinv]; field_simp [hD, hu]
  · change flatRatN (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) /
      flatRatD (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) = q.1 1
    rw [hNinv, hDinv]; field_simp [hD, hu]
  · rfl
  · change (flatRatD (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) / (1 + (-s) ^ 2)) *
      ((flatRatD s (q.1 1) / (1 + s ^ 2)) * q.2 0) = q.2 0
    rw [hDinv]; field_simp [hD, hu]
  · change (-2 * Complex.I * (-s) / (1 + (-s) ^ 2) ^ 2) *
      ((1 + s ^ 2) * q.1 0 / flatRatD s (q.1 1)) *
      flatRatD (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) *
      ((flatRatD s (q.1 1) / (1 + s ^ 2)) * q.2 0) +
      (flatRatD (-s) (flatRatN s (q.1 1) / flatRatD s (q.1 1)) ^ 2 / (1 + (-s) ^ 2) ^ 2) *
      ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * flatRatD s (q.1 1) * q.2 0 +
        (flatRatD s (q.1 1) ^ 2 / (1 + s ^ 2) ^ 2) * q.2 1) = q.2 1
    rw [hDinv]; field_simp [hD, hu]; ring
  · rfl

private lemma flatRatPhi_inv_right {s : ℂ} (hs : s ∈ flatRatTimeDom)
    {q : F1PhasePt} (hD : flatRatD (-s) (q.1 1) ≠ 0) :
    flatRatPhi s (flatRatPsi s q) = q := by
  have hu := flatRatTimeDom_one_add_sq_ne hs
  have hI2 : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
  have hDinv : flatRatD s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) =
      (1 + s ^ 2) ^ 2 / flatRatD (-s) (q.1 1) := by
    rw [eq_div_iff hD]
    change ((1 - s ^ 2) - 2 * Complex.I * s * (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1))) *
      flatRatD (-s) (q.1 1) = (1 + s ^ 2) ^ 2
    field_simp [hD]
    simp only [flatRatD, flatRatN]; linear_combination (-4 * s ^ 2) * hI2
  have hNinv : flatRatN s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) =
      (1 + s ^ 2) ^ 2 * q.1 1 / flatRatD (-s) (q.1 1) := by
    rw [eq_div_iff hD]
    change ((1 - s ^ 2) * (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) - 2 * Complex.I * s) *
      flatRatD (-s) (q.1 1) = (1 + s ^ 2) ^ 2 * q.1 1
    field_simp [hD]
    simp only [flatRatD, flatRatN]; linear_combination (-4 * s ^ 2 * q.1 1) * hI2
  ext i <;> fin_cases i
  · change (1 + s ^ 2) * ((1 + (-s) ^ 2) * q.1 0 / flatRatD (-s) (q.1 1)) /
      flatRatD s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) = q.1 0
    rw [hDinv]; field_simp [hD, hu]
  · change flatRatN s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) /
      flatRatD s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) = q.1 1
    rw [hNinv, hDinv]; field_simp [hD, hu]
  · rfl
  · change (flatRatD s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) / (1 + s ^ 2)) *
      ((flatRatD (-s) (q.1 1) / (1 + (-s) ^ 2)) * q.2 0) = q.2 0
    rw [hDinv]; field_simp [hD, hu]
  · change (-2 * Complex.I * s / (1 + s ^ 2) ^ 2) *
      ((1 + (-s) ^ 2) * q.1 0 / flatRatD (-s) (q.1 1)) *
      flatRatD s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) *
      ((flatRatD (-s) (q.1 1) / (1 + (-s) ^ 2)) * q.2 0) +
      (flatRatD s (flatRatN (-s) (q.1 1) / flatRatD (-s) (q.1 1)) ^ 2 / (1 + s ^ 2) ^ 2) *
      ((-2 * Complex.I * (-s) / (1 + (-s) ^ 2) ^ 2) * q.1 0 * flatRatD (-s) (q.1 1) * q.2 0 +
        (flatRatD (-s) (q.1 1) ^ 2 / (1 + (-s) ^ 2) ^ 2) * q.2 1) = q.2 1
    rw [hDinv]; field_simp [hD, hu]; ring
  · rfl

private lemma flatCayleyDisk_open_conic (r : ℝ) :
    IsOpen (flatCayleyDisk r) ∧ f1IsConic (flatCayleyDisk r) := by
  have hYo : IsOpen (flatCayleyDiskY r) :=
    isOpen_lt (((continuous_apply (1 : Fin 3)).sub continuous_const).norm)
      (continuous_const.mul (((continuous_apply (1 : Fin 3)).add continuous_const).norm))
  refine ⟨(isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)).inter
    (hYo.preimage continuous_fst), fun q hq c hc => ⟨mul_ne_zero hc hq.1, hq.2⟩⟩

private lemma flatRat_AB_ana_fderiv (s : ℂ) :
    (∀ j : Fin 3, AnalyticOnNhd ℂ (flatRatA s j) Set.univ) ∧
    AnalyticOnNhd ℂ (flatRatB0 s) Set.univ ∧
    (∀ y : F1Coord, HasFDerivAt (flatRatA s 0)
      ((2 * Complex.I / (1 + s ^ 2)) • (y 1 • f1Proj 0 + y 0 • f1Proj 1)) y) ∧
    (∀ y : F1Coord, HasFDerivAt (flatRatA s 1)
      (((2 * Complex.I / (1 + s ^ 2)) * (2 * y 1)) • f1Proj 1) y) ∧
    (∀ y : F1Coord, HasFDerivAt (flatRatA s 2) (0 : F1Coord →L[ℂ] ℂ) y) ∧
    (∀ y : F1Coord, HasFDerivAt (flatRatB0 s)
      ((3 * Complex.I / (1 + s ^ 2)) • f1Proj 1) y) := by
  refine ⟨fun j y _ => ?_, fun y _ => analyticAt_const.mul ((f1Proj 1).analyticAt y),
    fun y => ?_, fun y => ?_, fun y => hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) y, fun y => ?_⟩
  · fin_cases j
    · exact analyticAt_const.mul (((f1Proj 0).analyticAt y).mul ((f1Proj 1).analyticAt y))
    · exact analyticAt_const.mul ((((f1Proj 1).analyticAt y).pow 2).sub analyticAt_const)
    · exact analyticAt_const
  · have h := (((f1Proj 0).hasFDerivAt (x := y)).fun_mul
      ((f1Proj 1).hasFDerivAt (x := y))).const_mul (2 * Complex.I / (1 + s ^ 2))
    have hL : (2 * Complex.I / (1 + s ^ 2)) • (y 0 • f1Proj 1 + y 1 • f1Proj 0) =
        (2 * Complex.I / (1 + s ^ 2)) • (y 1 • f1Proj 0 + y 0 • f1Proj 1) := by
      ext v; simp; ring
    exact hL ▸ h
  · have hsq : HasFDerivAt (fun w : F1Coord => (w 1) ^ 2) ((2 * y 1) • f1Proj 1) y := by
      have h1 := ((f1Proj 1).hasFDerivAt (x := y)).fun_mul ((f1Proj 1).hasFDerivAt (x := y))
      have hL : y 1 • f1Proj 1 + y 1 • f1Proj 1 = (2 * y 1) • f1Proj 1 := by ext v; simp; ring
      simpa only [sq] using hL ▸ h1
    have h := (hsq.sub_const 1).const_mul (2 * Complex.I / (1 + s ^ 2))
    have hL : (2 * Complex.I / (1 + s ^ 2)) • (2 * y 1) • f1Proj 1 =
        ((2 * Complex.I / (1 + s ^ 2)) * (2 * y 1)) • f1Proj 1 := by ext v; simp [mul_assoc]
    exact hL ▸ h
  · exact ((f1Proj 1).hasFDerivAt (x := y)).const_mul (3 * Complex.I / (1 + s ^ 2))

private lemma flatRat_tubeFlow :
    f4IsClassicalTubeFlow flatRatTimeDom (Set.univ : Set ℂ)
      (flatCayleyDisk (7 / 10)) (flatCayleyDisk (6 / 10)) (flatCayleyDisk (85 / 100))
      (fun s _ => flatRatH s) (fun s _ => flatRatPhi s) (fun s _ => flatRatPsi s) := by
  have hSub0B : flatCayleyDisk (6 / 10) ⊆ flatCayleyDisk (85 / 100) := fun q hq =>
    ⟨hq.1, lt_of_lt_of_le hq.2 (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩
  have hAnaBase : ∀ {r : ℝ} (hr : r ≤ 85 / 100) (sgn : ℂ), sgn = 1 ∨ sgn = -1 →
      AnalyticOnNhd ℂ (fun x : ℂ × ℂ × F1PhasePt => flatRatPhi (sgn * x.1) x.2.2)
        (flatRatTimeDom ×ˢ (Set.univ : Set ℂ) ×ˢ flatCayleyDisk r) := by
    intro r hr sgn hsgn x hx
    have hs : x.1 ∈ flatRatTimeDom := hx.1
    have hq : x.2.2 ∈ flatCayleyDisk r := hx.2.2
    have hDne : flatRatD (sgn * x.1) (x.2.2.1 1) ≠ 0 := by
      rcases hsgn with rfl | rfl
      · simpa using (flatRatD_ne_zero hs hr hq.2).1
      · simpa using (flatRatD_ne_zero hs hr hq.2).2
    have hune : 1 + (sgn * x.1) ^ 2 ≠ 0 := by
      rcases hsgn with rfl | rfl <;> simpa using flatRatTimeDom_one_add_sq_ne hs
    have hts : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => sgn * z.1) x :=
      analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ (ℂ × F1PhasePt)).analyticAt x)
    have hy0 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.1 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hy1 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.1 1) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hy2 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.1 2) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hp0 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.2 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hp1 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.2 1) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hp2 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.2 2) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hD : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => flatRatD (sgn * z.1) (z.2.2.1 1)) x :=
      (analyticAt_const.sub (hts.pow 2)).sub (((analyticAt_const.mul hts).mul hy1))
    have hN : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => flatRatN (sgn * z.1) (z.2.2.1 1)) x :=
      ((analyticAt_const.sub (hts.pow 2)).mul hy1).sub (analyticAt_const.mul hts)
    have hu : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => 1 + (sgn * z.1) ^ 2) x :=
      analyticAt_const.add (hts.pow 2)
    refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
    · fin_cases i
      · exact (hu.mul hy0).div hD hDne
      · exact hN.div hD hDne
      · exact hy2
    · fin_cases i
      · exact (hD.div hu hune).mul hp0
      · exact (((((analyticAt_const.mul hts).div (hu.pow 2) (pow_ne_zero 2 hune)).mul hy0).mul hD).mul hp0).add
          (((hD.pow 2).div (hu.pow 2) (pow_ne_zero 2 hune)).mul hp1)
      · exact hp2
  refine ⟨flatRatTimeDom_star, isOpen_univ,
    (flatCayleyDisk_open_conic _).1, (flatCayleyDisk_open_conic _).2,
    (flatCayleyDisk_open_conic _).1, (flatCayleyDisk_open_conic _).2,
    (flatCayleyDisk_open_conic _).1, (flatCayleyDisk_open_conic _).2,
    hSub0B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Analyticity of H
    intro x hx
    have hune := flatRatTimeDom_one_add_sq_ne hx.1
    have ht : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.1) x :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × F1PhasePt)).analyticAt x
    have hy0 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.1 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hy1 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.1 1) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hp0 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.2 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hp1 : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => z.2.2.2 1) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt x
    have hfun : (fun z : ℂ × ℂ × F1PhasePt => flatRatH z.1 z.2.2) =
        fun z => (2 * Complex.I / (1 + z.1 ^ 2)) * (z.2.2.1 0 * z.2.2.1 1) * z.2.2.2 0 +
          (2 * Complex.I / (1 + z.1 ^ 2)) * ((z.2.2.1 1) ^ 2 - 1) * z.2.2.2 1 := by
      funext z; simp [flatRatH, Fin.sum_univ_three, flatRatA]
    rw [hfun]
    have hfac : AnalyticAt ℂ (fun z : ℂ × ℂ × F1PhasePt => (2 * Complex.I) / (1 + z.1 ^ 2)) x :=
      (analyticAt_const (v := 2 * Complex.I)).div (analyticAt_const.add (ht.pow 2)) hune
    exact ((hfac.mul (hy0.mul hy1)).mul hp0).add ((hfac.mul ((hy1.pow 2).sub analyticAt_const)).mul hp1)
  · -- Homogeneity of H
    intro s _ _ _ q _ c _
    simp [flatRatH, Fin.sum_univ_three, flatRatA]; ring
  · -- Analyticity of Φ
    simpa [one_mul] using hAnaBase (r := 85 / 100) le_rfl 1 (Or.inl rfl)
  · -- Analyticity of Ψ
    simpa [flatRatPsi, neg_one_mul] using hAnaBase (r := 7 / 10) (by norm_num) (-1) (Or.inr rfl)
  · -- MapsTo & left inverse on U_tgt = 6/10
    intro s hs _ _ q hq
    exact ⟨(flatRatPhi_maps_cayley hs (by norm_num) (by norm_num) hq).1,
      flatRatPhi_inv hs (flatRatD_ne_zero hs (by norm_num) hq.2).1⟩
  · -- MapsTo & right inverse on U_src = 7/10
    intro s hs _ _ z hz
    exact ⟨(flatRatPhi_maps_cayley hs (by norm_num) (by norm_num) hz).2,
      flatRatPhi_inv_right hs (flatRatD_ne_zero hs (by norm_num) hz.2).2⟩
  · -- Φ 0 = id
    intro _ _ q _; ext i <;> fin_cases i <;> simp [flatRatPhi, flatRatD, flatRatN]
  · -- Ψ 0 = id
    intro _ _ z _; ext i <;> fin_cases i <;> simp [flatRatPsi, flatRatPhi, flatRatD, flatRatN]
  · -- Φ homogeneity
    intro s _ _ _ q _ c _; ext i <;> fin_cases i <;> simp [flatRatPhi] <;> ring
  · -- Ψ homogeneity
    intro s _ _ _ z _ c _; ext i <;> fin_cases i <;> simp [flatRatPsi, flatRatPhi] <;> ring
  · -- Hamiltonian ODE ∂_s Φ = {H, Φ}
    intro s hs _ _ q hq i
    have hDne := (flatRatD_ne_zero hs le_rfl hq.2).1
    have hune := flatRatTimeDom_one_add_sq_ne hs
    have hAB := flatRat_AB_ana_fderiv s
    have hHy : ∀ k : Fin 3, f1DY k (flatRatH s) q =
        match k with
        | 0 => (2 * Complex.I / (1 + s ^ 2)) * q.1 1 * q.2 0
        | 1 => (2 * Complex.I / (1 + s ^ 2)) * (q.1 0 * q.2 0 + 2 * q.1 1 * q.2 1)
        | 2 => 0 := by
      intro k
      have h1 := h4b2_f1DY_of_linearP (U := Set.univ) (U_Y := Set.univ) (f := flatRatH s)
        isOpen_univ (fun _ _ => trivial) hAB.1 (fun _ _ => rfl) k (x := q) trivial
      rw [h1]; dsimp only; rw [Fin.sum_univ_three]
      fin_cases k <;> simp [coordDY, (hAB.2.2.1 q.1).fderiv, (hAB.2.2.2.1 q.1).fderiv,
        (hAB.2.2.2.2.1 q.1).fderiv]
      ring
    have hHp : ∀ k : Fin 3, f1DP k (flatRatH s) q = flatRatA s k q.1 := fun k =>
      h4b2_f1DP_of_linearP (U := Set.univ) (U_Y := Set.univ) isOpen_univ (fun _ _ => trivial)
        hAB.1 (fun _ _ => rfl) k trivial
    have hdD : HasDerivAt (fun τ => flatRatD τ (q.1 1)) (-2 * s - 2 * Complex.I * q.1 1) s :=
      (((hasDerivAt_const s (1 : ℂ)).fun_sub ((hasDerivAt_id s).fun_pow 2)).fun_sub
        (((hasDerivAt_id s).const_mul (2 * Complex.I)).mul_const (q.1 1))).congr_deriv (by dsimp only [id]; ring)
    have hdN : HasDerivAt (fun τ => flatRatN τ (q.1 1)) (-2 * s * q.1 1 - 2 * Complex.I) s :=
      ((((hasDerivAt_const s (1 : ℂ)).fun_sub ((hasDerivAt_id s).fun_pow 2)).mul_const (q.1 1)).fun_sub
        ((hasDerivAt_id s).const_mul (2 * Complex.I))).congr_deriv (by dsimp only [id]; ring)
    have hdu : HasDerivAt (fun τ => 1 + τ ^ 2) (2 * s) s :=
      ((hasDerivAt_const s (1 : ℂ)).fun_add ((hasDerivAt_id s).fun_pow 2)).congr_deriv (by dsimp only [id]; ring)
    set py0 : F1PhasePt →L[ℂ] ℂ := (f1Proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    set py1 : F1PhasePt →L[ℂ] ℂ := (f1Proj 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    set pp0 : F1PhasePt →L[ℂ] ℂ := (f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    set pp1 : F1PhasePt →L[ℂ] ℂ := (f1Proj 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have hfy0 : HasFDerivAt (fun w : F1PhasePt => w.1 0) py0 q := py0.hasFDerivAt
    have hfp0 : HasFDerivAt (fun w : F1PhasePt => w.2 0) pp0 q := pp0.hasFDerivAt
    have hfp1 : HasFDerivAt (fun w : F1PhasePt => w.2 1) pp1 q := pp1.hasFDerivAt
    have hfD : HasFDerivAt (fun w : F1PhasePt => flatRatD s (w.1 1)) ((-2 * Complex.I * s) • py1) q := by
      have h1 := (hasFDerivAt_const (𝕜 := ℂ) (1 - s ^ 2) q).fun_sub (py1.hasFDerivAt.const_mul (2 * Complex.I * s))
      have hL : (0 : F1PhasePt →L[ℂ] ℂ) - (2 * Complex.I * s) • py1 = (-2 * Complex.I * s) • py1 :=
        ContinuousLinearMap.ext fun v => by simp
      exact hL ▸ h1
    have hfD_inv : HasFDerivAt (fun w : F1PhasePt => (flatRatD s (w.1 1))⁻¹)
        ((2 * Complex.I * s / (flatRatD s (q.1 1)) ^ 2) • py1) q := by
      have h1 := (hasDerivAt_inv hDne).comp_hasFDerivAt q hfD
      have hL : (-(flatRatD s (q.1 1) ^ 2)⁻¹) • (-2 * Complex.I * s) • py1 =
          (2 * Complex.I * s / (flatRatD s (q.1 1)) ^ 2) • py1 :=
        ContinuousLinearMap.ext fun v => by simp [py1]; ring
      exact hL ▸ h1
    have hfN : HasFDerivAt (fun w : F1PhasePt => flatRatN s (w.1 1)) ((1 - s ^ 2) • py1) q :=
      (py1.hasFDerivAt.const_mul (1 - s ^ 2)).sub_const (2 * Complex.I * s)
    have hI2 : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have halg2 : flatRatD s (q.1 1) * (1 - s ^ 2) - flatRatN s (q.1 1) * (-2 * Complex.I * s) =
        (1 + s ^ 2) ^ 2 := by
      simp only [flatRatD, flatRatN]; linear_combination (-4 * s ^ 2) * hI2
    fin_cases i
    · constructor
      · -- y_0
        change HasDerivAt (fun τ => (1 + τ ^ 2) * q.1 0 / flatRatD τ (q.1 1))
          (f1Poisson (flatRatH s) (fun w => (1 + s ^ 2) * w.1 0 / flatRatD s (w.1 1)) q) s
        have hdt := (hdu.mul_const (q.1 0)).fun_div hdD hDne
        have hfq : HasFDerivAt (fun w : F1PhasePt => (1 + s ^ 2) * w.1 0 / flatRatD s (w.1 1))
            (((1 + s ^ 2) / flatRatD s (q.1 1)) • py0 +
              ((1 + s ^ 2) * q.1 0 * (2 * Complex.I * s) / (flatRatD s (q.1 1)) ^ 2) • py1) q := by
          have h1 := (hfy0.const_mul (1 + s ^ 2)).fun_mul hfD_inv
          have hL : ((1 + s ^ 2) * q.1 0) • (2 * Complex.I * s / flatRatD s (q.1 1) ^ 2) • py1 +
              (flatRatD s (q.1 1))⁻¹ • (1 + s ^ 2) • py0 =
              (((1 + s ^ 2) / flatRatD s (q.1 1)) • py0 +
              ((1 + s ^ 2) * q.1 0 * (2 * Complex.I * s) / (flatRatD s (q.1 1)) ^ 2) • py1) :=
            ContinuousLinearMap.ext fun v => by simp [py0, py1]; field_simp [hDne]; ring
          have hfun : (fun w : F1PhasePt => (1 + s ^ 2) * w.1 0 * (flatRatD s (w.1 1))⁻¹) =
              fun w => (1 + s ^ 2) * w.1 0 / flatRatD s (w.1 1) := funext fun w => (div_eq_mul_inv _ _).symm
          exact hfun ▸ hL ▸ h1
        refine hdt.congr_deriv ?_
        simp only [f1Poisson, Fin.sum_univ_three, hHy, hHp]
        simp only [f1DY, f1DP, hfq.fderiv]
        simp [flatRatA, py0, py1]
        field_simp [hDne, hune]
        simp only [flatRatD]; ring_nf; rw [Complex.I_sq]; ring
      · -- p_0
        change HasDerivAt (fun τ => flatRatD τ (q.1 1) / (1 + τ ^ 2) * q.2 0)
          (f1Poisson (flatRatH s) (fun w => flatRatD s (w.1 1) / (1 + s ^ 2) * w.2 0) q) s
        have hdt := (hdD.fun_div hdu hune).mul_const (q.2 0)
        have hfq : HasFDerivAt (fun w : F1PhasePt => flatRatD s (w.1 1) / (1 + s ^ 2) * w.2 0)
            (((-2 * Complex.I * s / (1 + s ^ 2)) * q.2 0) • py1 +
              (flatRatD s (q.1 1) / (1 + s ^ 2)) • pp0) q := by
          have hDdiv : HasFDerivAt (fun w : F1PhasePt => flatRatD s (w.1 1) / (1 + s ^ 2))
              ((-2 * Complex.I * s / (1 + s ^ 2)) • py1) q := by
            have h1 := hfD.const_mul (1 + s ^ 2)⁻¹
            have hL : (1 + s ^ 2)⁻¹ • (-2 * Complex.I * s) • py1 = (-2 * Complex.I * s / (1 + s ^ 2)) • py1 :=
              ContinuousLinearMap.ext fun v => by simp [py1]; ring
            have hfun : (fun w : F1PhasePt => (1 + s ^ 2)⁻¹ * flatRatD s (w.1 1)) =
                fun w => flatRatD s (w.1 1) / (1 + s ^ 2) := funext fun w => (div_eq_inv_mul _ _).symm
            exact hfun ▸ hL ▸ h1
          have h1 := hDdiv.fun_mul hfp0
          have hL : (flatRatD s (q.1 1) / (1 + s ^ 2)) • pp0 +
              q.2 0 • (-2 * Complex.I * s / (1 + s ^ 2)) • py1 =
              (((-2 * Complex.I * s / (1 + s ^ 2)) * q.2 0) • py1 +
              (flatRatD s (q.1 1) / (1 + s ^ 2)) • pp0) :=
            ContinuousLinearMap.ext fun v => by simp [py1, pp0]; ring
          exact hL ▸ h1
        refine hdt.congr_deriv ?_
        simp only [f1Poisson, Fin.sum_univ_three, hHy, hHp]
        simp only [f1DY, f1DP, hfq.fderiv]
        simp [flatRatA, py1, pp0]
        field_simp [hune]
        simp only [flatRatD]; ring_nf; rw [Complex.I_sq]; ring
    · constructor
      · -- y_1
        change HasDerivAt (fun τ => flatRatN τ (q.1 1) / flatRatD τ (q.1 1))
          (f1Poisson (flatRatH s) (fun w => flatRatN s (w.1 1) / flatRatD s (w.1 1)) q) s
        have hdt := hdN.fun_div hdD hDne
        have hfq : HasFDerivAt (fun w : F1PhasePt => flatRatN s (w.1 1) / flatRatD s (w.1 1))
            (((1 + s ^ 2) ^ 2 / (flatRatD s (q.1 1)) ^ 2) • py1) q := by
          have h1 := hfN.fun_mul hfD_inv
          have hL : flatRatN s (q.1 1) • (2 * Complex.I * s / flatRatD s (q.1 1) ^ 2) • py1 +
              (flatRatD s (q.1 1))⁻¹ • (1 - s ^ 2) • py1 =
              (((1 + s ^ 2) ^ 2 / (flatRatD s (q.1 1)) ^ 2) • py1) :=
            ContinuousLinearMap.ext fun v => by simp [py1]; field_simp [hDne]; linear_combination (v.1 1) * halg2
          have hfun : (fun w : F1PhasePt => flatRatN s (w.1 1) * (flatRatD s (w.1 1))⁻¹) =
              fun w => flatRatN s (w.1 1) / flatRatD s (w.1 1) := funext fun w => (div_eq_mul_inv _ _).symm
          exact hfun ▸ hL ▸ h1
        refine hdt.congr_deriv ?_
        simp only [f1Poisson, Fin.sum_univ_three, hHp]
        simp only [f1DY, f1DP, hfq.fderiv]
        simp [flatRatA, py1]
        field_simp [hDne, hune]
        simp only [flatRatD, flatRatN]; ring
      · -- p_1
        change HasDerivAt
          (fun τ => (-2 * Complex.I * τ / (1 + τ ^ 2) ^ 2) * q.1 0 * flatRatD τ (q.1 1) * q.2 0 +
            (flatRatD τ (q.1 1)) ^ 2 / (1 + τ ^ 2) ^ 2 * q.2 1)
          (f1Poisson (flatRatH s) (fun w =>
            (-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * w.1 0 * flatRatD s (w.1 1) * w.2 0 +
            (flatRatD s (w.1 1)) ^ 2 / (1 + s ^ 2) ^ 2 * w.2 1) q) s
        have hdt1 := ((((hasDerivAt_id s).const_mul (-2 * Complex.I)).fun_div (hdu.fun_pow 2) (pow_ne_zero 2 hune)).mul_const
          (q.1 0)).fun_mul hdD |>.mul_const (q.2 0)
        have hdt2 := ((hdD.fun_pow 2).fun_div (hdu.fun_pow 2) (pow_ne_zero 2 hune)).mul_const (q.2 1)
        have hdt := hdt1.fun_add hdt2
        have hfq : HasFDerivAt
            (fun w : F1PhasePt =>
              (-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * w.1 0 * flatRatD s (w.1 1) * w.2 0 +
              (flatRatD s (w.1 1)) ^ 2 / (1 + s ^ 2) ^ 2 * w.2 1)
            (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * flatRatD s (q.1 1) * q.2 0) • py0 +
              (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * (-2 * Complex.I * s) * q.2 0 +
                (2 * flatRatD s (q.1 1) * (-2 * Complex.I * s) / (1 + s ^ 2) ^ 2) * q.2 1)) • py1 +
              ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * flatRatD s (q.1 1)) • pp0 +
              ((flatRatD s (q.1 1)) ^ 2 / (1 + s ^ 2) ^ 2) • pp1) q := by
          have hfq1 := ((hfy0.const_mul (-2 * Complex.I * s / (1 + s ^ 2) ^ 2)).fun_mul hfD).fun_mul hfp0
          have hfD2 : HasFDerivAt (fun w : F1PhasePt => (flatRatD s (w.1 1)) ^ 2 / (1 + s ^ 2) ^ 2)
              ((2 * flatRatD s (q.1 1) * (-2 * Complex.I * s) / (1 + s ^ 2) ^ 2) • py1) q := by
            have h1 := (hfD.fun_mul hfD).const_mul ((1 + s ^ 2) ^ 2)⁻¹
            have hL : ((1 + s ^ 2) ^ 2)⁻¹ • (flatRatD s (q.1 1) • (-2 * Complex.I * s) • py1 +
                flatRatD s (q.1 1) • (-2 * Complex.I * s) • py1) =
                (2 * flatRatD s (q.1 1) * (-2 * Complex.I * s) / (1 + s ^ 2) ^ 2) • py1 :=
              ContinuousLinearMap.ext fun v => by simp [py1]; ring
            have hfun : (fun w : F1PhasePt => ((1 + s ^ 2) ^ 2)⁻¹ * (flatRatD s (w.1 1) * flatRatD s (w.1 1))) =
                fun w => (flatRatD s (w.1 1)) ^ 2 / (1 + s ^ 2) ^ 2 :=
              funext fun w => by rw [div_eq_inv_mul, sq (flatRatD s (w.1 1))]
            exact hfun ▸ hL ▸ h1
          have hfq2 := hfD2.fun_mul hfp1
          have hL : (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2 * q.1 0 * flatRatD s (q.1 1)) • pp0 +
                q.2 0 • ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2 * q.1 0) • (-2 * Complex.I * s) • py1 +
                  flatRatD s (q.1 1) • (-2 * Complex.I * s / (1 + s ^ 2) ^ 2) • py0)) +
              ((flatRatD s (q.1 1) ^ 2 / (1 + s ^ 2) ^ 2) • pp1 +
                q.2 1 • (2 * flatRatD s (q.1 1) * (-2 * Complex.I * s) / (1 + s ^ 2) ^ 2) • py1)) =
              (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * flatRatD s (q.1 1) * q.2 0) • py0 +
              (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * (-2 * Complex.I * s) * q.2 0 +
                (2 * flatRatD s (q.1 1) * (-2 * Complex.I * s) / (1 + s ^ 2) ^ 2) * q.2 1)) • py1 +
              ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * flatRatD s (q.1 1)) • pp0 +
              ((flatRatD s (q.1 1)) ^ 2 / (1 + s ^ 2) ^ 2) • pp1) :=
            ContinuousLinearMap.ext fun v => by simp [py0, py1, pp0, pp1]; ring
          exact hL ▸ (hfq1.fun_add hfq2)
        refine hdt.congr_deriv ?_
        simp only [f1Poisson, Fin.sum_univ_three, hHy, hHp]
        simp only [f1DY, f1DP, hfq.fderiv]
        simp [flatRatA, py0, py1, pp0, pp1]
        field_simp [hune]
        simp only [flatRatD]; ring_nf; rw [hI3, Complex.I_sq]; ring
    · constructor
      · -- y_2
        change HasDerivAt (fun _ => q.1 2) (f1Poisson (flatRatH s) (fun w => w.1 2) q) s
        have hfq : HasFDerivAt (fun w : F1PhasePt => w.1 2)
            ((f1Proj 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
          ((f1Proj 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
        refine (hasDerivAt_const s (q.1 2)).congr_deriv ?_
        simp only [f1Poisson, Fin.sum_univ_three, hHp]
        simp only [f1DY, f1DP, hfq.fderiv]
        simp [flatRatA]
      · -- p_2
        change HasDerivAt (fun _ => q.2 2) (f1Poisson (flatRatH s) (fun w => w.2 2) q) s
        have hfq : HasFDerivAt (fun w : F1PhasePt => w.2 2)
            ((f1Proj 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
          ((f1Proj 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
        refine (hasDerivAt_const s (q.2 2)).congr_deriv ?_
        simp only [f1Poisson, Fin.sum_univ_three, hHy]
        simp only [f1DY, f1DP, hfq.fderiv]
        simp

private lemma flatRatB_family_ana :
    f4FamilyIsAnalytic 1 (flatRatTimeDom ×ˢ (Set.univ : Set ℂ)) (flatCayleyDisk (85 / 100))
      (fun x : ℂ × ℂ => flatRatB x.1) := by
  refine h4b2_f4FamilyIsAnalytic_twoTerm (U_Y := Set.univ) flatRatTimeDom_star.1
    (flatCayleyDisk_open_conic _).1 (flatCayleyDisk_open_conic _).2 (fun _ _ => trivial) ?_ ?_
  · intro j x hx
    have hune := flatRatTimeDom_one_add_sq_ne hx.1
    have ht : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.1) x := (ContinuousLinearMap.fst ℂ ℂ F1Coord).analyticAt x
    have hy0 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
    have hy1 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 1) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
    have hfac : AnalyticAt ℂ (fun z : ℂ × F1Coord => (2 * Complex.I) / (1 + z.1 ^ 2)) x :=
      (analyticAt_const (v := 2 * Complex.I)).div (analyticAt_const.add (ht.pow 2)) hune
    fin_cases j
    · exact hfac.mul (hy0.mul hy1)
    · exact hfac.mul ((hy1.pow 2).sub analyticAt_const)
    · exact analyticAt_const
  · intro x hx
    have hune := flatRatTimeDom_one_add_sq_ne hx.1
    have ht : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.1) x := (ContinuousLinearMap.fst ℂ ℂ F1Coord).analyticAt x
    have hy1 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 1) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
    exact (analyticAt_const.div (analyticAt_const.add (ht.pow 2)) hune).mul hy1

private lemma flatRatB_skew (s : ℂ) (_hs : s ∈ flatRatTimeDom) :
    f1ZEqOn (flatCayleyDisk (85 / 100)) (f1ZAdjoint 1 (flatRatB s)) (f1ZSmul (-1) (flatRatB s)) := by
  have hAB := flatRat_AB_ana_fderiv s
  refine h4b2_f1TwoTermSym_skew (U_Y := Set.univ) (flatCayleyDisk_open_conic _).1 (fun _ _ => trivial) hAB.1 hAB.2.1 fun y _ => ?_
  simp [Fin.sum_univ_three, coordDY, (hAB.2.2.1 y).fderiv, (hAB.2.2.2.1 y).fderiv,
    (hAB.2.2.2.2.1 y).fderiv, flatRatB0]; ring

private def flatDiskOp : F1ZSym → F1ZSym :=
  h4TransportSheaf (flatCayleyDisk (7 / 10)) (flatCayleyDisk (6 / 10)) flatRatB flatRatPhi flatRatPsi 1

private lemma flatDiskOp_spec (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    f1IsSheafLocalOpMap (flatCayleyDisk (7 / 10)) (flatCayleyDisk (6 / 10)) flatDiskOp (flatRatPhi 1) ∧
    ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ flatCayleyDisk (7 / 10) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatCayleyDisk (6 / 10) →
      Set.MapsTo (flatRatPhi 1) V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatDiskOp P) (f4NormalTransportZ flatRatB flatRatPhi flatRatPsi m P 1) := by
  have hFlow0 : f4IsClassicalTubeFlow flatRatTimeDom (Set.univ : Set ℂ)
      (flatCayleyDisk (7 / 10)) ∅ (flatCayleyDisk (85 / 100))
      (fun s _ => flatRatH s) (fun s _ => flatRatPhi s) (fun s _ => flatRatPsi s) := by
    rcases flatRat_tubeFlow with ⟨h1, h2, h3, h4, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      h10, h11, h12, h13, fun _ _ _ _ _ h => h.elim, h15, h16, h17, h18, h19, h20⟩
  exact h4b2_h4TransportSheaf_spec hA hF6 flatRatTimeDom_mem_one hFlow0
    (fun s hs q hq _ => flatRatPhi_inv hs (flatRatD_ne_zero hs le_rfl hq.2).1)
    ⟨(flatCayleyDisk_open_conic _).1, (flatCayleyDisk_open_conic _).2,
      fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩,
      fun q hq => (flatRatPhi_maps_cayley flatRatTimeDom_mem_one (by norm_num) (by norm_num) hq).1⟩
    flatRatB_family_ana
    (fun _ _ _ _ => by simp [f1Principal, flatRatB, f1TwoTermSym, flatRatH])
    flatRatB_skew

private def flatPhi1Dq0 : F1ZSym :=
  f1TwoTermSym
    (fun j => match j with
      | 0 => fun y => -y 0 * y 1
      | 1 => fun y => -(y 1) ^ 2
      | 2 => fun _ => 0)
    (fun y => -(3 / 2 : ℂ) * y 1)

/-- Exact zero-higher-drop action of `flatDiskOp` on `y_0, y_1, y_2, P_0, D_{q¹}, D_{q²}` via `T_f_4` (6d). -/
private lemma flatDiskOp_closed_forms
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    (∀ i : Fin 3, f1ZEqOn (flatCayleyDisk (6 / 10)) (flatDiskOp (f1ZCoordY i))
      (f1OfDrop 0 (f1DropQ0 fun q => (flatRatPhi 1 q).1 i))) ∧
    f1ZEqOn (flatCayleyDisk (6 / 10)) (flatDiskOp g1OpP0) g1OpP0 ∧
    f1ZEqOn (flatCayleyDisk (6 / 10)) (flatDiskOp (g1OpDq 0)) flatPhi1Dq0 ∧
    f1ZEqOn (flatCayleyDisk (6 / 10)) (flatDiskOp (g1OpDq 1)) (g1OpDq 1) := by
  have hUniq := (hF4.2.2.2.2.2.1 ℂ flatRatTimeDom Set.univ
    (flatCayleyDisk (7 / 10)) (flatCayleyDisk (6 / 10)) (flatCayleyDisk (85 / 100))
    (fun s _ => flatRatH s) (fun s _ => flatRatPhi s) (fun s _ => flatRatPsi s)
    (fun s _ => flatRatB s) flatRat_tubeFlow flatRatB_family_ana
    (fun _ _ _ _ _ _ => by simp [f1Principal, flatRatB, f1TwoTermSym, flatRatH])).2.2.2.2.2.2.2.1
  have hSpec := (flatDiskOp_spec hA hF6).2 (flatCayleyDisk (7 / 10)) (flatCayleyDisk (6 / 10))
  have hOpen7 := (flatCayleyDisk_open_conic (7 / 10)).1
  have hCon7 := (flatCayleyDisk_open_conic (7 / 10)).2
  have hOpen6 := (flatCayleyDisk_open_conic (6 / 10)).1
  have hCon6 := (flatCayleyDisk_open_conic (6 / 10)).2
  have hOpen85 := (flatCayleyDisk_open_conic (85 / 100)).1
  have hCon85 := (flatCayleyDisk_open_conic (85 / 100)).2
  have hMaps1 : Set.MapsTo (flatRatPhi 1) (flatCayleyDisk (6 / 10)) (flatCayleyDisk (7 / 10)) :=
    fun q hq => (flatRatPhi_maps_cayley flatRatTimeDom_mem_one (by norm_num) (by norm_num) hq).1
  have hA_ana : ∀ s : ℂ, ∀ j : Fin 3, AnalyticOnNhd ℂ (flatRatA s j) (flatCayleyDiskY (85 / 100)) :=
    fun s j => (flatRat_AB_ana_fderiv s).1 j |>.mono (Set.subset_univ _)
  have hB0_ana : ∀ s : ℂ, AnalyticOnNhd ℂ (flatRatB0 s) (flatCayleyDiskY (85 / 100)) :=
    fun s => (flatRat_AB_ana_fderiv s).2.1.mono (Set.subset_univ _)
  have hSub85 : ∀ q ∈ flatCayleyDisk (85 / 100), q.1 ∈ flatCayleyDiskY (85 / 100) := fun _ hq => hq.2
  have hODE_all := flatRat_tubeFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) f1ZCoordY i
    intro i
    let g : ℂ → F1Coord → ℂ := fun s y => (flatRatPhi s (y, ![1, 0, 0])).1 i
    let A : ℂ → F1ZSym := fun s => f1OfDrop 0 (f1DropQ0 fun q => g s q.1)
    have hg_eq : ∀ s q, g s q.1 = (flatRatPhi s q).1 i := fun s q => by
      fin_cases i <;> rfl
    have hg_ana : AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => g x.1 x.2)
        (flatRatTimeDom ×ˢ flatCayleyDiskY (85 / 100)) := by
      intro x hx
      have hDne := (flatRatD_ne_zero hx.1 le_rfl hx.2).1
      have ht : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.1) x := (ContinuousLinearMap.fst ℂ ℂ F1Coord).analyticAt x
      have hy0 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 0) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
      have hy1 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 1) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
      have hy2 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 2) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
      have hD : AnalyticAt ℂ (fun z : ℂ × F1Coord => flatRatD z.1 (z.2 1)) x :=
        (analyticAt_const.sub (ht.pow 2)).sub ((analyticAt_const.mul ht).mul hy1)
      have hN : AnalyticAt ℂ (fun z : ℂ × F1Coord => flatRatN z.1 (z.2 1)) x :=
        ((analyticAt_const.sub (ht.pow 2)).mul hy1).sub (analyticAt_const.mul ht)
      fin_cases i
      · exact ((analyticAt_const.add (ht.pow 2)).mul hy0).div hD hDne
      · exact hN.div hD hDne
      · exact hy2
    have hA_eq := hUniq 0 0 (f1ZCoordY i) A trivial (h4b2c_f1ZIsAnalytic_coordY hA hOpen7 hCon7 i)
      (h4b2_f4FamilyIsFormalAnalytic_coord flatRatTimeDom_star.1 hOpen85 hCon85 hSub85 hg_ana)
      (fun d q _ => by simp only [A, f1ZCoordY, f1OfDrop, f1DropQ0, g, flatRatPhi, flatRatD, flatRatN]; fin_cases i <;> simp)
      (fun s hs d hd q hq => by
        have hgs_ana : AnalyticOnNhd ℂ (g s) (flatCayleyDiskY (85 / 100)) := fun y hy =>
          AnalyticAt.comp (g := fun z : ℂ × F1Coord => g z.1 z.2) (f := fun w : F1Coord => (s, w))
            (hg_ana (s, y) ⟨hs, hy⟩) (analyticAt_const.prod analyticAt_id)
        have hComm := h4b2_f1ZComm_twoTerm_coord hOpen85 hSub85 (hA_ana s) (hB0_ana s) hgs_ana d q hq
        dsimp only [flatRatB, A]
        rw [hComm]
        by_cases hd0 : d = 0
        · subst hd0
          have hODE := (hODE_all s hs 0 trivial q hq i).1
          have hEqP : f1Poisson (flatRatH s) (fun w => (flatRatPhi s w).1 i) q =
              ∑ k : Fin 3, flatRatA s k q.1 * coordDY k (g s) q.1 := by
            simp only [f1Poisson]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hkp := h4b2_f1DP_of_linearP hOpen85 hSub85 (hA_ana s) (fun _ _ => rfl) k hq
            have hky := h4b2_f1DY_of_coord hOpen85 hSub85 hgs_ana (fun w _ => (hg_eq s w).symm) k hq
            have hqp := h4b2_f1DP_of_coord hOpen85 hSub85 hgs_ana (fun w _ => (hg_eq s w).symm) k hq
            have hHfun : flatRatH s = fun w => ∑ j : Fin 3, flatRatA s j w.1 * w.2 j := rfl
            rw [hHfun, hkp, hky, hqp, mul_zero, sub_zero]
          simpa [A, f1OfDrop, f1DropQ0, hg_eq, hEqP] using hODE
        · have hne : (0 - d).toNat ≠ 0 := by omega
          have hfun : (fun τ => A τ d q.1 q.2) = fun _ => (0 : ℂ) := by
            funext τ; simp only [A, f1OfDrop, f1DropQ0, hd, hne, ↓reduceIte]
          rw [hfun]
          simp only [f1OfDrop, f1DropQ0, hd, hne, ↓reduceIte]
          exact hasDerivAt_const s (0 : ℂ))
      1 flatRatTimeDom_mem_one
    intro d q hq
    have h1 := hSpec 0 (f1ZCoordY i) hOpen7 hCon7 Set.Subset.rfl hOpen6 hCon6 Set.Subset.rfl hMaps1
      (h4b2c_f1ZIsAnalytic_coordY hA hOpen7 hCon7 i) d q hq
    exact h1.trans ((hA_eq d q hq).symm.trans (by simp [A, hg_eq]))
  · -- (2) g1OpP0
    have hP0_eq := h4b2_g1OpP0_eq_twoTerm
    have hP0_ana7 : f1ZIsAnalytic 1 (flatCayleyDisk (7 / 10)) g1OpP0 := by
      rw [hP0_eq]
      exact h4b2_f1TwoTermSym_isAnalytic (U_Y := Set.univ) hOpen7 hCon7 (fun _ _ => trivial)
        (fun j y _ => by fin_cases j; exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt y; exact analyticAt_const; exact analyticAt_const)
        (fun _ _ => analyticAt_const)
    have hc_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (![fun y : F1Coord => y 0, fun _ => 0, fun _ => 0] j) (flatCayleyDiskY (85 / 100)) :=
      fun j y _ => by fin_cases j; exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt y; exact analyticAt_const; exact analyticAt_const
    have hA_eq := hUniq 1 0 g1OpP0 (fun _ => g1OpP0) trivial hP0_ana7
      (by
        rw [hP0_eq]
        exact h4b2_f4FamilyIsFormalAnalytic_twoTerm flatRatTimeDom_star.1 hOpen85 hCon85 hSub85
          (fun j x _ => by fin_cases j; exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x; exact analyticAt_const; exact analyticAt_const)
          (fun _ _ => analyticAt_const))
      (fun _ _ _ => rfl)
      (fun s _ d _ q hq => by
        dsimp only [flatRatB]
        rw [hP0_eq, h4b2_f1ZComm_twoTerm_twoTerm hOpen85 hSub85 (hA_ana s) (hB0_ana s) hc_ana
          (analyticOnNhd_const (v := (1 / 2 : ℂ))) d q hq]
        have hAB := flatRat_AB_ana_fderiv s
        have hd_y0 : HasFDerivAt (fun w : F1Coord => w 0) (f1Proj 0) q.1 := (f1Proj 0).hasFDerivAt
        refine (hasDerivAt_const s _).congr_deriv ?_
        dsimp only [f1TwoTermSym]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          coordDY, (hAB.2.2.1 q.1).fderiv, (hAB.2.2.2.1 q.1).fderiv, (hAB.2.2.2.2.1 q.1).fderiv,
          (hAB.2.2.2.2.2 q.1).fderiv, hd_y0.fderiv]
        split_ifs
        · simp [flatRatA, -mul_eq_zero, -zero_eq_mul]; ring
        · simp [flatRatA]
        · rfl)
      1 flatRatTimeDom_mem_one
    intro d q hq
    exact (hSpec 1 g1OpP0 hOpen7 hCon7 Set.Subset.rfl hOpen6 hCon6 Set.Subset.rfl hMaps1 hP0_ana7 d q hq).trans
      (hA_eq d q hq).symm
  · -- (3) g1OpDq 0 ↦ flatPhi1Dq0
    let cA : ℂ → Fin 3 → F1Coord → ℂ := fun s j =>
      match j with
      | 0 => fun y => (-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * y 0 * flatRatD s (y 1)
      | 1 => fun y => (flatRatD s (y 1)) ^ 2 / (1 + s ^ 2) ^ 2
      | 2 => fun _ => 0
    let eA : ℂ → F1Coord → ℂ := fun s y =>
      (-3 * Complex.I * s / (1 + s ^ 2) ^ 2) * flatRatD s (y 1)
    let A : ℂ → F1ZSym := fun s => f1TwoTermSym (cA s) (eA s)
    have hDq0_eq : g1OpDq 0 = A 0 := by
      funext d y p
      simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, A, f1TwoTermSym, cA, eA, flatRatD,
        Fin.sum_univ_three]
      by_cases hd1 : d = 1
      · subst hd1; simp
      · by_cases hd0 : d = 0
        · subst hd0; simp [hd1]
        · split_ifs <;> first | omega | rfl
    have hA1_eq : A 1 = flatPhi1Dq0 := by
      have hI2 : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
      funext d y p
      simp only [A, flatPhi1Dq0, f1TwoTermSym, cA, eA, flatRatD, Fin.sum_univ_three]
      split_ifs
      · linear_combination (y 0 * y 1 * p 0 + (y 1) ^ 2 * p 1) * hI2
      · linear_combination ((3 / 2 : ℂ) * y 1) * hI2
      · rfl
    have hDq0_ana7 : f1ZIsAnalytic 1 (flatCayleyDisk (7 / 10)) (g1OpDq 0) :=
      h4b2c_f1ZIsAnalytic_coordP hA hOpen7 hCon7 1
    have hcA_joint : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => cA x.1 j x.2)
        (flatRatTimeDom ×ˢ flatCayleyDiskY (85 / 100)) := fun j x hx => by
      have hune := flatRatTimeDom_one_add_sq_ne hx.1
      have ht : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.1) x := (ContinuousLinearMap.fst ℂ ℂ F1Coord).analyticAt x
      have hy0 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 0) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
      have hy1 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 1) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
      have hD : AnalyticAt ℂ (fun z : ℂ × F1Coord => flatRatD z.1 (z.2 1)) x :=
        (analyticAt_const.sub (ht.pow 2)).sub ((analyticAt_const.mul ht).mul hy1)
      have hu2 : AnalyticAt ℂ (fun z : ℂ × F1Coord => (1 + z.1 ^ 2) ^ 2) x :=
        (analyticAt_const.add (ht.pow 2)).pow 2
      fin_cases j
      · exact (((analyticAt_const.mul ht).div hu2 (pow_ne_zero 2 hune)).mul hy0).mul hD
      · exact (hD.pow 2).div hu2 (pow_ne_zero 2 hune)
      · exact analyticAt_const
    have heA_joint : AnalyticOnNhd ℂ (fun x : ℂ × F1Coord => eA x.1 x.2)
        (flatRatTimeDom ×ˢ flatCayleyDiskY (85 / 100)) := fun x hx => by
      have hune := flatRatTimeDom_one_add_sq_ne hx.1
      have ht : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.1) x := (ContinuousLinearMap.fst ℂ ℂ F1Coord).analyticAt x
      have hy1 : AnalyticAt ℂ (fun z : ℂ × F1Coord => z.2 1) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt x
      have hD : AnalyticAt ℂ (fun z : ℂ × F1Coord => flatRatD z.1 (z.2 1)) x :=
        (analyticAt_const.sub (ht.pow 2)).sub ((analyticAt_const.mul ht).mul hy1)
      have hu2 : AnalyticAt ℂ (fun z : ℂ × F1Coord => (1 + z.1 ^ 2) ^ 2) x :=
        (analyticAt_const.add (ht.pow 2)).pow 2
      exact ((analyticAt_const.mul ht).div hu2 (pow_ne_zero 2 hune)).mul hD
    have hA_eq := hUniq 1 0 (g1OpDq 0) A trivial hDq0_ana7
      (h4b2_f4FamilyIsFormalAnalytic_twoTerm flatRatTimeDom_star.1 hOpen85 hCon85 hSub85 hcA_joint heA_joint)
      (fun d q _ => by rw [hDq0_eq])
      (fun s hs d _ q hq => by
        have hune := flatRatTimeDom_one_add_sq_ne hs
        have hAB := flatRat_AB_ana_fderiv s
        have hcAs_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (cA s j) (flatCayleyDiskY (85 / 100)) := fun j y hy =>
          AnalyticAt.comp (g := fun z : ℂ × F1Coord => cA z.1 j z.2) (f := fun w : F1Coord => (s, w))
            (hcA_joint j (s, y) ⟨hs, hy⟩) (analyticAt_const.prod analyticAt_id)
        have heAs_ana : AnalyticOnNhd ℂ (eA s) (flatCayleyDiskY (85 / 100)) := fun y hy =>
          AnalyticAt.comp (g := fun z : ℂ × F1Coord => eA z.1 z.2) (f := fun w : F1Coord => (s, w))
            (heA_joint (s, y) ⟨hs, hy⟩) (analyticAt_const.prod analyticAt_id)
        dsimp only [flatRatB, A]
        rw [h4b2_f1ZComm_twoTerm_twoTerm hOpen85 hSub85 (hA_ana s) (hB0_ana s) hcAs_ana heAs_ana d q hq]
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        have hdD : HasDerivAt (fun τ => flatRatD τ (q.1 1)) (-2 * s - 2 * Complex.I * q.1 1) s :=
          (((hasDerivAt_const s (1 : ℂ)).fun_sub ((hasDerivAt_id s).fun_pow 2)).fun_sub
            (((hasDerivAt_id s).const_mul (2 * Complex.I)).mul_const (q.1 1))).congr_deriv (by dsimp only [id]; ring)
        have hdu : HasDerivAt (fun τ => 1 + τ ^ 2) (2 * s) s :=
          ((hasDerivAt_const s (1 : ℂ)).fun_add ((hasDerivAt_id s).fun_pow 2)).congr_deriv (by dsimp only [id]; ring)
        have hfD : HasFDerivAt (fun w : F1Coord => flatRatD s (w 1))
            ((-2 * Complex.I * s) • f1Proj 1) q.1 := by
          have h := (hasFDerivAt_const (𝕜 := ℂ) (1 - s ^ 2) q.1).fun_sub
            (((f1Proj 1).hasFDerivAt (x := q.1)).const_mul (2 * Complex.I * s))
          have hL : (0 : F1Coord →L[ℂ] ℂ) - (2 * Complex.I * s) • f1Proj 1 =
              (-2 * Complex.I * s) • f1Proj 1 := by
            ext v; simp
          exact hL ▸ h
        have hd_c0 : HasFDerivAt (cA s 0)
            (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * flatRatD s (q.1 1)) • f1Proj 0 +
              ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * (-2 * Complex.I * s)) • f1Proj 1) q.1 := by
          have h := (((f1Proj 0).hasFDerivAt (x := q.1)).const_mul
            (-2 * Complex.I * s / (1 + s ^ 2) ^ 2)).fun_mul hfD
          have hL : ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2 * (f1Proj 0) q.1) • (-2 * Complex.I * s) • f1Proj 1 +
              flatRatD s (q.1 1) • (-2 * Complex.I * s / (1 + s ^ 2) ^ 2) • f1Proj 0) =
              (((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * flatRatD s (q.1 1)) • f1Proj 0 +
              ((-2 * Complex.I * s / (1 + s ^ 2) ^ 2) * q.1 0 * (-2 * Complex.I * s)) • f1Proj 1) := by
            ext v; simp; ring
          exact hL ▸ h
        have hd_c1 : HasFDerivAt (cA s 1)
            (((2 * flatRatD s (q.1 1) * (-2 * Complex.I * s)) / (1 + s ^ 2) ^ 2) • f1Proj 1) q.1 := by
          have h := (hfD.fun_mul hfD).const_mul ((1 + s ^ 2) ^ 2)⁻¹
          have hL : ((1 + s ^ 2) ^ 2)⁻¹ • (flatRatD s (q.1 1) • (-2 * Complex.I * s) • f1Proj 1 +
              flatRatD s (q.1 1) • (-2 * Complex.I * s) • f1Proj 1) =
              (((2 * flatRatD s (q.1 1) * (-2 * Complex.I * s)) / (1 + s ^ 2) ^ 2) • f1Proj 1) := by
            ext v; simp; ring
          have hfun : (fun y : F1Coord => ((1 + s ^ 2) ^ 2)⁻¹ * (flatRatD s (y 1) * flatRatD s (y 1))) =
              cA s 1 := funext fun y => by simp [cA, sq, div_eq_inv_mul]
          exact hfun ▸ hL ▸ h
        have hd_e : HasFDerivAt (eA s)
            (((-3 * Complex.I * s / (1 + s ^ 2) ^ 2) * (-2 * Complex.I * s)) • f1Proj 1) q.1 := by
          have h := hfD.const_mul (-3 * Complex.I * s / (1 + s ^ 2) ^ 2)
          have hL : (-3 * Complex.I * s / (1 + s ^ 2) ^ 2) • (-2 * Complex.I * s) • f1Proj 1 =
              (((-3 * Complex.I * s / (1 + s ^ 2) ^ 2) * (-2 * Complex.I * s)) • f1Proj 1) := by
            ext v; simp [mul_assoc]
          exact hL ▸ h
        by_cases hd1 : d = 1
        · subst hd1
          have hfun : (fun τ => A τ 1 q.1 q.2) = fun τ =>
              ((-2 * Complex.I * τ / (1 + τ ^ 2) ^ 2) * q.1 0 * flatRatD τ (q.1 1)) * q.2 0 +
              ((flatRatD τ (q.1 1)) ^ 2 / (1 + τ ^ 2) ^ 2) * q.2 1 := by
            funext τ; simp [A, f1TwoTermSym, cA, Fin.sum_univ_three]
          rw [hfun]
          have hdt1 := ((((hasDerivAt_id s).const_mul (-2 * Complex.I)).fun_div (hdu.fun_pow 2) (pow_ne_zero 2 hune)).mul_const
            (q.1 0)).fun_mul hdD |>.mul_const (q.2 0)
          have hdt2 := ((hdD.fun_pow 2).fun_div (hdu.fun_pow 2) (pow_ne_zero 2 hune)).mul_const (q.2 1)
          refine (hdt1.fun_add hdt2).congr_deriv ?_
          simp only [f1TwoTermSym, ↓reduceIte, Fin.sum_univ_three, coordDY, (hAB.2.2.1 q.1).fderiv,
            (hAB.2.2.2.1 q.1).fderiv, (hAB.2.2.2.2.1 q.1).fderiv, hd_c0.fderiv, hd_c1.fderiv]
          simp [flatRatA, cA]
          field_simp [hune]
          simp only [flatRatD]; ring_nf; rw [hI3, Complex.I_sq]; ring
        · by_cases hd0 : d = 0
          · subst hd0
            have hfun : (fun τ => A τ 0 q.1 q.2) = fun τ => eA τ q.1 := by
              funext τ; simp [A, f1TwoTermSym]
            rw [hfun]
            have hdt := (((hasDerivAt_id s).const_mul (-3 * Complex.I)).fun_div (hdu.fun_pow 2) (pow_ne_zero 2 hune)).fun_mul hdD
            refine hdt.congr_deriv ?_
            simp only [f1TwoTermSym, hd1, ↓reduceIte, Fin.sum_univ_three, coordDY,
              (hAB.2.2.2.2.2 q.1).fderiv, hd_e.fderiv]
            simp [flatRatA, cA]
            field_simp [hune]
            simp only [flatRatD]; ring_nf; rw [Complex.I_sq]; ring
          · have hfun : (fun τ => A τ d q.1 q.2) = fun _ => (0 : ℂ) := by
              funext τ; simp [A, f1TwoTermSym, hd1, hd0]
            rw [hfun]; simp [f1TwoTermSym, hd1, hd0]; exact hasDerivAt_const s (0 : ℂ))
      1 flatRatTimeDom_mem_one
    intro d q hq
    have h1 := hSpec 1 (g1OpDq 0) hOpen7 hCon7 Set.Subset.rfl hOpen6 hCon6 Set.Subset.rfl hMaps1 hDq0_ana7 d q hq
    exact h1.trans ((hA_eq d q hq).symm.trans (by rw [hA1_eq]))
  · -- (4) g1OpDq 1 ↦ g1OpDq 1
    let e2 : Fin 3 → F1Coord → ℂ := fun j => match j with | 0 => fun _ => 0 | 1 => fun _ => 0 | 2 => fun _ => 1
    have hDq1_eq : g1OpDq 1 = f1TwoTermSym e2 (fun _ => 0) := by
      funext d y p
      simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, f1TwoTermSym, e2, Fin.sum_univ_three]
      by_cases hd1 : d = 1
      · subst hd1; simp
      · by_cases hd0 : d = 0
        · subst hd0; simp [hd1]
        · split_ifs <;> first | omega | rfl
    have hDq1_ana7 : f1ZIsAnalytic 1 (flatCayleyDisk (7 / 10)) (g1OpDq 1) :=
      h4b2c_f1ZIsAnalytic_coordP hA hOpen7 hCon7 2
    have hA_eq := hUniq 1 0 (g1OpDq 1) (fun _ => g1OpDq 1) trivial hDq1_ana7
      (by
        rw [hDq1_eq]
        exact h4b2_f4FamilyIsFormalAnalytic_twoTerm flatRatTimeDom_star.1 hOpen85 hCon85 hSub85
          (fun j _ _ => by fin_cases j <;> exact analyticAt_const) (fun _ _ => analyticAt_const))
      (fun _ _ _ => rfl)
      (fun s _ d _ q hq => by
        dsimp only [flatRatB]
        rw [hDq1_eq, h4b2_f1ZComm_twoTerm_twoTerm hOpen85 hSub85 (hA_ana s) (hB0_ana s)
          (fun j _ _ => by fin_cases j <;> exact analyticAt_const) (analyticOnNhd_const (v := (0 : ℂ))) d q hq]
        have hAB := flatRat_AB_ana_fderiv s
        refine (hasDerivAt_const s _).congr_deriv ?_
        dsimp only [f1TwoTermSym]
        simp only [Fin.sum_univ_three, coordDY, (hAB.2.2.1 q.1).fderiv,
          (hAB.2.2.2.1 q.1).fderiv, (hAB.2.2.2.2.1 q.1).fderiv, (hAB.2.2.2.2.2 q.1).fderiv]
        split_ifs <;> simp [flatRatA, e2])
      1 flatRatTimeDom_mem_one
    intro d q hq
    exact (hSpec 1 (g1OpDq 1) hOpen7 hCon7 Set.Subset.rfl hOpen6 hCon6 Set.Subset.rfl hMaps1 hDq1_ana7 d q hq).trans
      (hA_eq d q hq).symm

/-- Diagonal rotation matrices `R_k = diag(1, i^k, 1)` and `L_k = diag(-i * i^k, i^k, 1)`. -/
private def flatRotR (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, Complex.I ^ (k : ℕ), 0], ![0, 0, 1]]

private def flatRotL (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(-Complex.I) * Complex.I ^ (k : ℕ), 0, 0], ![0, Complex.I ^ (k : ℕ), 0], ![0, 0, 1]]

private def flatSwapM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

private lemma flatRot_sheafLocal (hA : T_h_4b2a_linear_and_sheaf_mod_v1) (k : Fin 4) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp (flatRotR k)) (h4LinearBasePhase (flatRotR k)) ∧
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp (flatRotL k)) (h4LinearBasePhase (flatRotL k)) ∧
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp flatSwapM) (h4LinearBasePhase flatSwapM) := by
  have hIk : Complex.I ^ (k : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have h := h4b2c_part1a hA (Matrix.of ![![Complex.I ^ (k : ℕ), 0], ![0, 1]]) 1 1
      (by simp [Matrix.det_fin_two, hIk]) one_ne_zero one_ne_zero
    have hM : (Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, Complex.I ^ (k : ℕ), 0], ![0, 0, 1]]) = flatRotR k := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flatRotR]
    dsimp only at h
    exact hM ▸ h
  · have hlam : (Complex.I * (Complex.I ^ (k : ℕ))⁻¹) ≠ 0 := mul_ne_zero Complex.I_ne_zero (inv_ne_zero hIk)
    have h := h4b2c_part1a hA (Matrix.of ![![Complex.I ^ (k : ℕ), 0], ![0, 1]])
      (Complex.I * (Complex.I ^ (k : ℕ))⁻¹) 1
      (by simp [Matrix.det_fin_two, hIk]) hlam one_ne_zero
    have hinv : (Complex.I * (Complex.I ^ (k : ℕ))⁻¹)⁻¹ = (-Complex.I) * Complex.I ^ (k : ℕ) := by
      rw [mul_inv, inv_inv, Complex.inv_I]
    have hM : (Matrix.of ![![(Complex.I * (Complex.I ^ (k : ℕ))⁻¹)⁻¹, 0, 0],
        ![0, Complex.I ^ (k : ℕ), 0], ![0, 0, 1]]) = flatRotL k := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flatRotL, hinv]
    dsimp only at h
    exact hM ▸ h
  · have h := h4b2c_part1a hA (Matrix.of ![![0, 1], ![1, 0]]) 1 1
      (by simp [Matrix.det_fin_two]) one_ne_zero one_ne_zero
    have hM : (Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, 0, 1], ![0, 1, 0]]) = flatSwapM := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flatSwapM]
    dsimp only at h
    exact hM ▸ h

private lemma flatRot_inv_mul (k : Fin 4) :
    (flatRotR k)⁻¹ = Matrix.of ![![1, 0, 0], ![0, (Complex.I ^ (k : ℕ))⁻¹, 0], ![0, 0, 1]] ∧
    (flatRotL k)⁻¹ = Matrix.of ![![Complex.I * (Complex.I ^ (k : ℕ))⁻¹, 0, 0], ![0, (Complex.I ^ (k : ℕ))⁻¹, 0], ![0, 0, 1]] ∧
    flatSwapM⁻¹ = flatSwapM := by
  have hIk : Complex.I ^ (k : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine ⟨Matrix.inv_eq_right_inv ?_, Matrix.inv_eq_right_inv ?_, Matrix.inv_eq_right_inv ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [flatRotR, Matrix.mul_apply, Fin.sum_univ_three, hIk]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [flatRotL, Matrix.mul_apply, Fin.sum_univ_three, hIk]
    field_simp [hIk]; rw [Complex.I_sq]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [flatSwapM, Matrix.mul_apply, Fin.sum_univ_three]

private lemma flatRot_conj_phase (k : Fin 4) {q : F1PhasePt} (hy1 : q.1 1 ≠ 0) :
    h4LinearBasePhase (flatRotL k) (flatRatPhi 1 (h4LinearBasePhase (flatRotR k) q)) = flatPhi1Phase q := by
  have hIk : Complex.I ^ (k : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hinv := flatRot_inv_mul k
  ext i <;> fin_cases i
  · simp [h4LinearBasePhase, flatRatPhi, flatRatD, flatRotL, flatRotR, flatPhi1Phase,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hIk, hy1, Complex.I_ne_zero]; ring
  · simp [h4LinearBasePhase, flatRatPhi, flatRatD, flatRatN, flatRotL, flatRotR, flatPhi1Phase,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hIk, hy1, Complex.I_ne_zero]
  · simp [h4LinearBasePhase, flatRatPhi, flatRotL, flatRotR, flatPhi1Phase,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · dsimp only [h4LinearBasePhase]
    rw [hinv.1, hinv.2.1]
    simp [flatRatPhi, flatRatD, flatRotR, flatPhi1Phase,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (1 + 1 : ℂ) = 2 := by norm_num
    rw [h2]; field_simp [hIk]; rw [Complex.I_sq]; ring
  · dsimp only [h4LinearBasePhase]
    rw [hinv.1, hinv.2.1]
    simp [flatRatPhi, flatRatD, flatRotR, flatPhi1Phase,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (1 + 1 : ℂ) = 2 := by norm_num
    rw [h2]; field_simp [hIk]; rw [Complex.I_sq]; ring
  · dsimp only [h4LinearBasePhase]
    rw [hinv.1, hinv.2.1]
    simp [flatRatPhi, flatRotR, flatPhi1Phase,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private def flatAnn1 : Set F1PhasePt :=
  {q ∈ f1ConicSector | (1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2}

private def flatAnn2 : Set F1PhasePt :=
  {q ∈ f1ConicSector | (1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2}

private def flatDLoc1 (k : Fin 4) : Set F1PhasePt :=
  {q ∈ flatAnn1 | h4LinearBasePhase (flatRotR k) q ∈ flatCayleyDisk (6 / 10)}

private def flatULoc1 (k : Fin 4) : Set F1PhasePt :=
  {q ∈ flatAnn1 | h4LinearBasePhase (flatRotL k)⁻¹ q ∈ flatCayleyDisk (7 / 10)}

private def flatPhi1Loc (k : Fin 4) (P : F1ZSym) : F1ZSym :=
  h4LinearBaseOp (flatRotR k) (flatDiskOp (h4LinearBaseOp (flatRotL k) P))

private lemma flatAnn1_cover : flatAnn1 ⊆ ⋃ k : Fin 4, flatDLoc1 k := by
  intro q hq
  set z : ℂ := q.1 1
  set r : ℝ := ‖z‖
  have hr_lo : (1 / 2 : ℝ) < r := hq.2.1
  have hr_hi : r < 2 := hq.2.2
  have hsq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hex : ∃ k : Fin 4, (7 / 10 : ℝ) * r ≤ (Complex.I ^ (k : ℕ) * z).re := by
    by_cases h0 : (7 / 10 : ℝ) * r ≤ z.re
    · exact ⟨0, by simpa using h0⟩
    · by_cases h2 : (7 / 10 : ℝ) * r ≤ -z.re
      · exact ⟨2, by simpa [sq, Complex.I_mul_I] using h2⟩
      · by_cases h3 : (7 / 10 : ℝ) * r ≤ z.im
        · exact ⟨3, by
            have hI3 : Complex.I ^ 3 = -Complex.I := by ring_nf; simp
            simpa [hI3] using h3⟩
        · have h1 : (7 / 10 : ℝ) * r ≤ -z.im := by
            by_contra hlt; push Not at h0 h2 h3 hlt
            have hre2 : z.re ^ 2 < ((7 / 10 : ℝ) * r) ^ 2 := by nlinarith
            have him2 : z.im ^ 2 < ((7 / 10 : ℝ) * r) ^ 2 := by nlinarith
            nlinarith
          exact ⟨1, by simpa using h1⟩
  obtain ⟨k, hk⟩ := hex
  refine Set.mem_iUnion.mpr ⟨k, hq, ?_⟩
  set w : ℂ := Complex.I ^ (k : ℕ) * z
  have hwnorm : ‖w‖ = r := by simp [w, norm_pow, r]
  have hw_eq : (h4LinearBasePhase (flatRotR k) q).1 1 = w := by
    simp [h4LinearBasePhase, flatRotR, dotProduct, Fin.sum_univ_three, w, z]
  have hp0 : (h4LinearBasePhase (flatRotR k) q).2 0 = q.2 0 := by
    dsimp only [h4LinearBasePhase]; rw [(flatRot_inv_mul k).1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨by change (h4LinearBasePhase (flatRotR k) q).2 0 ≠ 0; rw [hp0]; exact hq.1, ?_⟩
  change ‖(h4LinearBasePhase (flatRotR k) q).1 1 - 1‖ <
    (6 / 10 : ℝ) * ‖(h4LinearBasePhase (flatRotR k) q).1 1 + 1‖
  rw [hw_eq]
  have hn_sub : ‖w - 1‖ ^ 2 = r ^ 2 - 2 * w.re + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [← hwnorm, Complex.sq_norm, Complex.normSq_apply]; ring
  have hn_add : ‖w + 1‖ ^ 2 = r ^ 2 + 2 * w.re + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [← hwnorm, Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq_lt : ‖w - 1‖ ^ 2 < ((6 / 10 : ℝ) * ‖w + 1‖) ^ 2 := by
    rw [mul_pow, hn_sub, hn_add]
    nlinarith [hk, hr_lo, hr_hi]
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

private lemma flatRot_mulVec_eval (k : Fin 4) (y p : F1Coord) :
    (flatRotR k).mulVec y = ![y 0, Complex.I ^ (k : ℕ) * y 1, y 2] ∧
    (flatRotR k)⁻¹.transpose.mulVec p = ![p 0, (Complex.I ^ (k : ℕ))⁻¹ * p 1, p 2] ∧
    (flatRotL k).mulVec y = ![(-Complex.I) * Complex.I ^ (k : ℕ) * y 0, Complex.I ^ (k : ℕ) * y 1, y 2] ∧
    (flatRotL k)⁻¹.transpose.mulVec p =
      ![Complex.I * (Complex.I ^ (k : ℕ))⁻¹ * p 0, (Complex.I ^ (k : ℕ))⁻¹ * p 1, p 2] := by
  have hInv := flatRot_inv_mul k
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [flatRotR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hInv.1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [flatRotL, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hInv.2.1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma h4LinearBasePhase_cont_hom (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Continuous (h4LinearBasePhase M) ∧
    ∀ (q : F1PhasePt) (c : ℂ),
      h4LinearBasePhase M (q.1, c • q.2) = ((h4LinearBasePhase M q).1, c • (h4LinearBasePhase M q).2) :=
  ⟨((Matrix.toLin' M).toContinuousLinearMap.continuous.comp continuous_fst).prodMk
    ((Matrix.toLin' M⁻¹.transpose).toContinuousLinearMap.continuous.comp continuous_snd),
   fun q c => by simp [h4LinearBasePhase, Matrix.mulVec_smul]⟩

private lemma flatRatPhi1_cont_hom :
    ContinuousOn (flatRatPhi 1) (flatCayleyDisk (6 / 10)) ∧
    ∀ q ∈ flatCayleyDisk (6 / 10), ∀ c : ℂ, c ≠ 0 →
      flatRatPhi 1 (q.1, c • q.2) = ((flatRatPhi 1 q).1, c • (flatRatPhi 1 q).2) := by
  have hDne : ∀ q ∈ flatCayleyDisk (6 / 10), flatRatD 1 (q.1 1) ≠ 0 := fun q hq =>
    (flatRatD_ne_zero (r := 6 / 10) flatRatTimeDom_mem_one (by norm_num) hq.2).1
  have hy : ∀ k : Fin 3, ContinuousOn (fun q : F1PhasePt => q.1 k) (flatCayleyDisk (6 / 10)) := fun k =>
    ((continuous_apply k).comp continuous_fst).continuousOn
  have hp : ∀ k : Fin 3, ContinuousOn (fun q : F1PhasePt => q.2 k) (flatCayleyDisk (6 / 10)) := fun k =>
    ((continuous_apply k).comp continuous_snd).continuousOn
  have hDc : ContinuousOn (fun q : F1PhasePt => flatRatD 1 (q.1 1)) (flatCayleyDisk (6 / 10)) :=
    continuousOn_const.sub (continuousOn_const.mul (hy 1))
  have hNc : ContinuousOn (fun q : F1PhasePt => flatRatN 1 (q.1 1)) (flatCayleyDisk (6 / 10)) :=
    (continuousOn_const.mul (hy 1)).sub continuousOn_const
  refine ⟨(continuousOn_pi.mpr fun i => ?_).prodMk (continuousOn_pi.mpr fun i => ?_),
    fun q _ c _ => by ext i <;> fin_cases i <;> simp [flatRatPhi] <;> ring⟩
  · fin_cases i
    · exact (continuousOn_const.mul (hy 0)).div hDc hDne
    · exact hNc.div hDc hDne
    · exact hy 2
  · fin_cases i
    · exact (hDc.div_const _).mul (hp 0)
    · exact (((continuousOn_const.mul (hy 0)).mul hDc).mul (hp 0)).add
        (((hDc.pow 2).div_const _).mul (hp 1))
    · exact hp 2

private lemma flatPhi1Loc_sheaf_aux
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (ML MR : Matrix (Fin 3) (Fin 3) ℂ)
    (U D : Set F1PhasePt)
    (hUsub : U ⊆ f1ConicSector) (hDsub : D ⊆ f1ConicSector)
    (hDR : Set.MapsTo (h4LinearBasePhase MR) D (flatCayleyDisk (6 / 10)))
    (hRotR : f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp MR) (h4LinearBasePhase MR))
    (hRotL : f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp ML) (h4LinearBasePhase ML)) :
    f1IsSheafLocalOpMap U D
      (fun P => h4LinearBaseOp MR (flatDiskOp (h4LinearBaseOp ML P)))
      (fun q => h4LinearBasePhase ML (flatRatPhi 1 (h4LinearBasePhase MR q))) := by
  have hDisk := (flatDiskOp_spec hA hF6).1
  have hML := h4LinearBasePhase_cont_hom ML
  have hP1 := flatRatPhi1_cont_hom
  have hLsub : f1IsSheafLocalOpMap U (flatCayleyDisk (7 / 10))
      (h4LinearBaseOp ML) (h4LinearBasePhase ML) :=
    fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
      hRotL V1 V2 h1o h1c (h1s.trans hUsub) h2o h2c (h2s.trans fun _ h => h.1) hM
  have hComp1 : f1IsSheafLocalOpMap U (flatCayleyDisk (6 / 10))
      (fun P => flatDiskOp (h4LinearBaseOp ML P))
      (fun q => h4LinearBasePhase ML (flatRatPhi 1 q)) :=
    h4b2c_sheafLocal_comp hA (flatCayleyDisk_open_conic (7 / 10)).1 (flatCayleyDisk_open_conic (7 / 10)).2
      hML.1.continuousOn (fun q _ c _ => hML.2 q c)
      (fun q hq => (flatRatPhi_maps_cayley flatRatTimeDom_mem_one (by norm_num) (by norm_num) hq).1)
      hLsub hDisk
  have hRsub : f1IsSheafLocalOpMap (flatCayleyDisk (6 / 10)) D
      (h4LinearBaseOp MR) (h4LinearBasePhase MR) :=
    fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
      hRotR V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans hDsub) hM
  exact h4b2c_sheafLocal_comp hA
    (Φ1 := fun q => h4LinearBasePhase ML (flatRatPhi 1 q)) (Φ2 := h4LinearBasePhase MR)
    (flatCayleyDisk_open_conic (6 / 10)).1 (flatCayleyDisk_open_conic (6 / 10)).2
    (hML.1.continuousOn.comp hP1.1 (fun _ _ => Set.mem_univ _))
    (fun q hq c hc => by rw [hP1.2 q hq c hc, hML.2])
    hDR hComp1 hRsub

private lemma flatPhi1Loc_sheaf
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF6 : T_f_6_tube_transport_v1) (k : Fin 4) :
    f1IsSheafLocalOpMap (flatULoc1 k) (flatDLoc1 k) (flatPhi1Loc k) flatPhi1Phase := by
  have hRot := flatRot_sheafLocal hA k
  have hComp2 : f1IsSheafLocalOpMap (flatULoc1 k) (flatDLoc1 k) (flatPhi1Loc k)
      (fun q => h4LinearBasePhase (flatRotL k) (flatRatPhi 1 (h4LinearBasePhase (flatRotR k) q))) :=
    flatPhi1Loc_sheaf_aux hA hF6 (flatRotL k) (flatRotR k) (flatULoc1 k) (flatDLoc1 k)
      (fun _ h => h.1.1) (fun _ h => h.1.1) (fun _ hq => hq.2) hRot.1 hRot.2.1
  have hPhiEq : ∀ q ∈ flatDLoc1 k,
      h4LinearBasePhase (flatRotL k) (flatRatPhi 1 (h4LinearBasePhase (flatRotR k) q)) = flatPhi1Phase q :=
    fun q hq => flatRot_conj_phase k (by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith)
  intro V1 V2 h1o h1c h1s h2o h2c h2s hM
  have hM' : Set.MapsTo (fun q => h4LinearBasePhase (flatRotL k) (flatRatPhi 1 (h4LinearBasePhase (flatRotR k) q))) V2 V1 :=
    fun q hq => by dsimp only; rw [hPhiEq q (h2s hq)]; exact hM hq
  have hL := hComp2 V1 V2 h1o h1c h1s h2o h2c h2s hM'
  refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
    fun q hq => by
      have h := (hL.2.2.2.2.1 m P hP).2 q hq
      dsimp only at h
      rwa [hPhiEq q (h2s hq)] at h⟩,
    hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩

private lemma flatPhi1Loc_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) (k : Fin 4) :
    f1IsSheafLocalOpMap (flatULoc1 k) (flatDLoc1 k) (flatPhi1Loc k) flatPhi1Phase ∧
    (∀ i : Fin 3, f1ZEqOn (flatDLoc1 k) (flatPhi1Loc k (f1ZCoordY i))
      (f1OfDrop 0 (f1DropQ0 fun q => (flatPhi1Phase q).1 i))) ∧
    f1ZEqOn (flatDLoc1 k) (flatPhi1Loc k g1OpP0) g1OpP0 ∧
    f1ZEqOn (flatDLoc1 k) (flatPhi1Loc k (g1OpDq 0)) flatPhi1Dq0 ∧
    f1ZEqOn (flatDLoc1 k) (flatPhi1Loc k (g1OpDq 1)) (g1OpDq 1) := by
  have hIk : Complex.I ^ (k : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hDisk := (flatDiskOp_spec hA hF6).1
  have hCl := flatDiskOp_closed_forms hA hF4 hF6
  have hDiskLoc := hDisk (flatCayleyDisk (7 / 10)) (flatCayleyDisk (6 / 10))
    (flatCayleyDisk_open_conic _).1 (flatCayleyDisk_open_conic _).2 Set.Subset.rfl
    (flatCayleyDisk_open_conic _).1 (flatCayleyDisk_open_conic _).2 Set.Subset.rfl
    (fun q hq => (flatRatPhi_maps_cayley flatRatTimeDom_mem_one (by norm_num) (by norm_num) hq).1)
  refine ⟨flatPhi1Loc_sheaf hA hF6 k, ?_, ?_, ?_, ?_⟩
  · intro i d q hq
    have hL_Y : h4LinearBaseOp (flatRotL k) (f1ZCoordY i) =
        f1ZSmul (match i with | 0 => (-Complex.I) * Complex.I ^ (k : ℕ) | 1 => Complex.I ^ (k : ℕ) | 2 => 1)
          (f1ZCoordY i) := by
      funext deg y p
      dsimp only [h4LinearBaseOp, f1ZCoordY, f1ZSmul, f1OfDrop, f1DropQ0]
      rw [(flatRot_mulVec_eval k y p).2.2.1]
      split_ifs
      · fin_cases i <;> simp
      · simp
      · simp
    have hqR : h4LinearBasePhase (flatRotR k) q ∈ flatCayleyDisk (6 / 10) := hq.2
    have hhy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
    change flatDiskOp (h4LinearBaseOp (flatRotL k) (f1ZCoordY i)) d
      (h4LinearBasePhase (flatRotR k) q).1 (h4LinearBasePhase (flatRotR k) q).2 = _
    rw [hL_Y, hDiskLoc.2.2.2.1 _ _ d _ hqR]
    simp only [f1ZSmul]
    rw [hCl.1 i d _ hqR]
    dsimp only [h4LinearBasePhase]
    rw [(flatRot_mulVec_eval k q.1 q.2).1]
    fin_cases i
    · dsimp only [f1OfDrop, f1DropQ0, flatRatPhi]
      split_ifs
      · simp [flatRatD, flatPhi1Phase]
        field_simp [hIk, hhy1, Complex.I_ne_zero]; ring
      · simp
      · simp
    · dsimp only [f1OfDrop, f1DropQ0, flatRatPhi]
      split_ifs
      · simp [flatRatD, flatRatN, flatPhi1Phase]
        field_simp [hIk, hhy1, Complex.I_ne_zero]
      · simp
      · simp
    · dsimp only [f1OfDrop, f1DropQ0, flatRatPhi]
      split_ifs
      · simp [flatPhi1Phase]
      · simp
      · simp
  · -- g1OpP0
    have hL_P0 : h4LinearBaseOp (flatRotL k) g1OpP0 = g1OpP0 := by
      funext d y p
      dsimp only [h4LinearBaseOp]
      rw [(flatRot_mulVec_eval k y p).2.2.1, (flatRot_mulVec_eval k y p).2.2.2, h4b2_g1OpP0_eq_twoTerm]
      simp only [f1TwoTermSym, Fin.sum_univ_three]
      split_ifs
      · simp; field_simp [hIk]; rw [Complex.I_sq]; ring
      · rfl
      · rfl
    have hR_P0 : h4LinearBaseOp (flatRotR k) g1OpP0 = g1OpP0 := by
      funext d y p
      dsimp only [h4LinearBaseOp]
      rw [(flatRot_mulVec_eval k y p).1, (flatRot_mulVec_eval k y p).2.1, h4b2_g1OpP0_eq_twoTerm]
      simp only [f1TwoTermSym, Fin.sum_univ_three]
      split_ifs <;> simp
    intro d q hq
    change flatDiskOp (h4LinearBaseOp (flatRotL k) g1OpP0) d (h4LinearBasePhase (flatRotR k) q).1
      (h4LinearBasePhase (flatRotR k) q).2 = g1OpP0 d q.1 q.2
    rw [hL_P0, hCl.2.1 d _ hq.2]
    exact congrFun (congrFun (congrFun hR_P0 d) q.1) q.2
  · -- g1OpDq 0
    have hL_D0 : h4LinearBaseOp (flatRotL k) (g1OpDq 0) = f1ZSmul (Complex.I ^ (k : ℕ))⁻¹ (g1OpDq 0) := by
      funext d y p
      dsimp only [h4LinearBaseOp, f1ZSmul]
      rw [(flatRot_mulVec_eval k y p).2.2.2]
      simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
      split_ifs
      · simp
      · simp
      · simp
    intro d q hq
    change flatDiskOp (h4LinearBaseOp (flatRotL k) (g1OpDq 0)) d (h4LinearBasePhase (flatRotR k) q).1
      (h4LinearBasePhase (flatRotR k) q).2 = flatPhi1Dq0 d q.1 q.2
    rw [hL_D0, hDiskLoc.2.2.2.1 _ _ d _ hq.2]
    simp only [f1ZSmul]
    rw [hCl.2.2.1 d _ hq.2]
    dsimp only [h4LinearBasePhase, flatPhi1Dq0, f1TwoTermSym]
    rw [(flatRot_mulVec_eval k q.1 q.2).1, (flatRot_mulVec_eval k q.1 q.2).2.1]
    split_ifs
    · simp [Fin.sum_univ_three]; field_simp [hIk]
    · simp; field_simp [hIk]
    · simp
  · -- g1OpDq 1
    have hL_D1 : h4LinearBaseOp (flatRotL k) (g1OpDq 1) = g1OpDq 1 := by
      funext d y p
      dsimp only [h4LinearBaseOp]
      rw [(flatRot_mulVec_eval k y p).2.2.2]
      simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
      split_ifs
      · simp
      · rfl
      · rfl
    intro d q hq
    change flatDiskOp (h4LinearBaseOp (flatRotL k) (g1OpDq 1)) d (h4LinearBasePhase (flatRotR k) q).1
      (h4LinearBasePhase (flatRotR k) q).2 = g1OpDq 1 d q.1 q.2
    rw [hL_D1, hCl.2.2.2 d _ hq.2]
    dsimp only [h4LinearBasePhase, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
    rw [(flatRot_mulVec_eval k q.1 q.2).2.1]
    split_ifs
    · simp
    · rfl
    · rfl

private lemma flatPhi1Loc_agree
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    (∀ (j k : Fin 4) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ flatULoc1 j ∩ flatULoc1 k →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatDLoc1 j ∩ flatDLoc1 k →
      Set.MapsTo flatPhi1Phase V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhi1Loc j P) (flatPhi1Loc k P)) ∧
    (∀ (j : Fin 4) (V : Set F1PhasePt),
      IsOpen V → f1IsConic V → V ⊆ flatDLoc1 j →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (flatPhi1Loc j (flatPhi1Loc (-j) P)) P) ∧
    (∀ j : Fin 4, Set.MapsTo flatPhi1Phase (flatDLoc1 j) (flatDLoc1 (-j))) ∧
    (∀ j : Fin 4, flatDLoc1 j ⊆ flatULoc1 (-j)) := by
  have hPhi1Cont : ContinuousOn flatPhi1Phase flatAnn1 := by
    have h1 : ∀ q ∈ flatAnn1, q.1 1 ≠ 0 := fun q hq h => by
      have := hq.2.1; rw [h, norm_zero] at this; linarith
    refine (continuousOn_pi.mpr fun i => ?_).prodMk (continuousOn_pi.mpr fun i => ?_)
    · fin_cases i
      · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn.div
          ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn h1
      · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn.inv₀ h1
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn
    · fin_cases i
      · exact (((continuous_apply (1 : Fin 3)).comp continuous_fst).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
      · exact (((((continuous_apply (0 : Fin 3)).comp continuous_fst).neg.mul
          ((continuous_apply (1 : Fin 3)).comp continuous_fst)).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).sub
          ((((continuous_apply (1 : Fin 3)).comp continuous_fst).pow 2).mul
          ((continuous_apply (1 : Fin 3)).comp continuous_snd))).continuousOn
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn
  have hPhi1Hom : ∀ q ∈ flatAnn1, ∀ c : ℂ, c ≠ 0 →
      flatPhi1Phase (q.1, c • q.2) = ((flatPhi1Phase q).1, c • (flatPhi1Phase q).2) := fun q _ c _ => by
    ext i <;> fin_cases i <;> simp [flatPhi1Phase] <;> ring
  have hPhi1_D_maps : ∀ j : Fin 4, Set.MapsTo flatPhi1Phase (flatDLoc1 j) (flatDLoc1 (-j)) := by
    intro j q hq
    have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
    have hlo : (1 / 2 : ℝ) < ‖(q.1 1)⁻¹‖ := by
      rw [norm_inv, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by linarith [hq.1.2.1]) hq.1.2.2
    have hhi : ‖(q.1 1)⁻¹‖ < 2 := by
      rw [norm_inv, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hq.1.2.1
    refine ⟨⟨mul_ne_zero hy1 hq.1.1, hlo, hhi⟩, ?_⟩
    have hIneg : Complex.I ^ ((-j : Fin 4) : ℕ) = (Complex.I ^ (j : ℕ))⁻¹ := by
      fin_cases j
      · simp
      · change Complex.I ^ 3 = (Complex.I ^ 1)⁻¹; ring_nf; simp [Complex.inv_I]
      · change Complex.I ^ 2 = (Complex.I ^ 2)⁻¹; simp [Complex.I_sq]
      · change Complex.I ^ 1 = (Complex.I ^ 3)⁻¹
        have hI3 : Complex.I ^ 3 = -Complex.I := by ring_nf; simp
        simp [hI3, Complex.inv_I]
    have h1 : (h4LinearBasePhase (flatRotR (-j)) (flatPhi1Phase q)).1 1 =
        ((h4LinearBasePhase (flatRotR j) q).1 1)⁻¹ := by
      simp [h4LinearBasePhase, flatRotR, flatPhi1Phase, dotProduct, Fin.sum_univ_three, hIneg]
    have hp0 : (h4LinearBasePhase (flatRotR (-j)) (flatPhi1Phase q)).2 0 = q.1 1 * q.2 0 := by
      dsimp only [h4LinearBasePhase]; rw [(flatRot_inv_mul (-j)).1]
      simp [flatPhi1Phase, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨by change (h4LinearBasePhase (flatRotR (-j)) (flatPhi1Phase q)).2 0 ≠ 0; rw [hp0]; exact mul_ne_zero hy1 hq.1.1, ?_⟩
    change ‖(h4LinearBasePhase (flatRotR (-j)) (flatPhi1Phase q)).1 1 - 1‖ <
      (6 / 10 : ℝ) * ‖(h4LinearBasePhase (flatRotR (-j)) (flatPhi1Phase q)).1 1 + 1‖
    rw [h1]
    set w := (h4LinearBasePhase (flatRotR j) q).1 1
    have hwne : w ≠ 0 := by
      simp only [w, h4LinearBasePhase, flatRotR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simpa using mul_ne_zero (pow_ne_zero (j : ℕ) Complex.I_ne_zero) hy1
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    have hsub : w⁻¹ - 1 = -(w - 1) / w := by field_simp [hwne]; ring
    have hadd : w⁻¹ + 1 = (w + 1) / w := by field_simp [hwne]; ring
    rw [hsub, hadd, norm_div, norm_div, norm_neg, ← mul_div_assoc, div_lt_div_iff_of_pos_right hwpos]
    exact hq.2.2
  have hPhi1_D_sub_U : ∀ j : Fin 4, flatDLoc1 j ⊆ flatULoc1 (-j) := by
    intro j q hq
    refine ⟨hq.1, ?_⟩
    have hInv := flatRot_inv_mul (-j)
    have hIneg : (Complex.I ^ ((-j : Fin 4) : ℕ))⁻¹ = Complex.I ^ (j : ℕ) := by
      fin_cases j
      · simp
      · change (Complex.I ^ 3)⁻¹ = Complex.I ^ 1
        have hI3 : Complex.I ^ 3 = -Complex.I := by ring_nf; simp
        simp [hI3, Complex.inv_I]
      · change (Complex.I ^ 2)⁻¹ = Complex.I ^ 2; simp [Complex.I_sq]
      · change (Complex.I ^ 1)⁻¹ = Complex.I ^ 3
        have hI3 : Complex.I ^ 3 = -Complex.I := by ring_nf; simp
        simp [hI3, Complex.inv_I]
    have h1 : (h4LinearBasePhase (flatRotL (-j))⁻¹ q).1 1 = (h4LinearBasePhase (flatRotR j) q).1 1 := by
      dsimp only [h4LinearBasePhase]; rw [hInv.2.1]
      simp [flatRotR, dotProduct, Fin.sum_univ_three, hIneg]
    have hp0 : (h4LinearBasePhase (flatRotL (-j))⁻¹ q).2 0 ≠ 0 := by
      have hII : (flatRotL (-j))⁻¹⁻¹ = flatRotL (-j) := Matrix.nonsing_inv_nonsing_inv _
        (by
          have hdet : (flatRotL (-j)).det ≠ 0 := by
            simp [flatRotL, Matrix.det_fin_three, Complex.I_ne_zero]
          exact isUnit_iff_ne_zero.mpr hdet)
      dsimp only [h4LinearBasePhase]; rw [hII]
      simp [flatRotL, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.I_ne_zero]
      exact hq.1.1
    exact ⟨hp0, by
      change ‖(h4LinearBasePhase (flatRotL (-j))⁻¹ q).1 1 - 1‖ <
        (7 / 10 : ℝ) * ‖(h4LinearBasePhase (flatRotL (-j))⁻¹ q).1 1 + 1‖
      rw [h1]
      exact lt_of_lt_of_le hq.2.2 (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩
  have hYinv_ana_of : ∀ {W : Set F1PhasePt}, IsOpen W → f1IsConic W → (∀ q ∈ W, q.1 1 ≠ 0) →
      f1ZIsAnalytic 0 W (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)) := by
    intro W hWo hWc hne1
    have hana : AnalyticOnNhd ℂ (fun q : F1PhasePt => (q.1 1)⁻¹) W :=
      fun q hq => (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q).inv (hne1 q hq)
    refine ⟨fun deg hdeg _ _ => by simp [f1OfDrop, show ¬ deg ≤ 0 by omega], hWo, hWc,
      fun r => match r with
        | 0 => ⟨by
            have heq : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) 0 =
                fun q : F1PhasePt => (q.1 1)⁻¹ := by
              funext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
            rw [heq]; exact hana,
            fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]⟩
        | r + 1 =>
            have hz : ∀ w, f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) (r + 1) w = 0 :=
              fun w => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
            ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hWo (fun w _ => (hz w).symm),
             fun _ _ _ _ => by simp [hz]⟩,
      fun K hK hKs => by
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hana.continuousOn.mono hKs)
        refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r z hz => ?_⟩
        cases r with
        | zero => simpa [f1ToDrop, f1OfDrop, f1DropQ0] using le_trans (hM z hz) (le_max_left M 0)
        | succ r =>
            have h0 : f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)) (r + 1) z.1 z.2 = 0 := by
              simp only [f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
            rw [h0, norm_zero]; positivity⟩
  -- For any j, flatPhi1Loc j ∘ flatPhi1Loc (-j) = id on any conic open V ⊆ flatDLoc1 j
  have hInvolLoc : ∀ (j : Fin 4) (V : Set F1PhasePt),
      IsOpen V → f1IsConic V → V ⊆ flatDLoc1 j →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (flatPhi1Loc j (flatPhi1Loc (-j) P)) P := by
    intro j V hVo hVc hVs m P hP
    have hVimg_o : IsOpen (flatAnn1 ∩ flatPhi1Phase ⁻¹' V) :=
      hPhi1Cont.isOpen_inter_preimage
        ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).inter
          ((isOpen_lt continuous_const ((continuous_apply 1).comp continuous_fst).norm).inter
           (isOpen_lt ((continuous_apply 1).comp continuous_fst).norm continuous_const))) hVo
    have hVimg_c : f1IsConic (flatAnn1 ∩ flatPhi1Phase ⁻¹' V) := fun q hq c hc =>
      ⟨⟨mul_ne_zero hc hq.1.1, hq.1.2⟩, by
        change flatPhi1Phase (q.1, c • q.2) ∈ V
        rw [hPhi1Hom q hq.1 c hc]; exact hVc _ hq.2 c hc⟩
    have hVimg_subD : flatAnn1 ∩ flatPhi1Phase ⁻¹' V ⊆ flatDLoc1 (-j) := fun q hq => by
      have h1 := hPhi1_D_maps j (hVs hq.2)
      have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
      rwa [flatPhi1Phase_invol hy1] at h1
    have hSpec_j := flatPhi1Loc_spec hA hF4 hF6 j
    have hSpec_nj := flatPhi1Loc_spec hA hF4 hF6 (-j)
    have hSh1 : f1IsSheafLocalOpMap V (flatAnn1 ∩ flatPhi1Phase ⁻¹' V) (flatPhi1Loc (-j)) flatPhi1Phase :=
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hSpec_nj.1 V1 V2 h1o h1c (h1s.trans (hVs.trans (hPhi1_D_sub_U j)))
          h2o h2c (h2s.trans hVimg_subD) hM
    have hSh2 : f1IsSheafLocalOpMap (flatAnn1 ∩ flatPhi1Phase ⁻¹' V) V (flatPhi1Loc j) flatPhi1Phase :=
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hSpec_j.1 V1 V2 h1o h1c (h1s.trans (hVimg_subD.trans (by simpa using hPhi1_D_sub_U (-j))))
          h2o h2c (h2s.trans hVs) hM
    have hComp := h4b2c_sheafLocal_comp hA hVimg_o hVimg_c
      (hPhi1Cont.mono fun _ h => h.1) (fun q hq c hc => hPhi1Hom q hq.1 c hc)
      (fun q hq => ⟨(hPhi1_D_maps j (hVs hq)).1, by
        change flatPhi1Phase (flatPhi1Phase q) ∈ V
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith
        rwa [flatPhi1Phase_invol hy1]⟩) hSh1 hSh2
    have hCompId : f1IsSheafLocalOpMap V V (fun Q => flatPhi1Loc j (flatPhi1Loc (-j) Q)) id := by
      intro V1 V2 h1o h1c h1s h2o h2c h2s hM
      have hM' : Set.MapsTo (fun q => flatPhi1Phase (flatPhi1Phase q)) V2 V1 := fun q hq => by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs (h2s hq)).1.2.1; rw [h, norm_zero] at this; linarith
        dsimp only; rw [flatPhi1Phase_invol hy1]; exact hM hq
      have hL := hComp V1 V2 h1o h1c h1s h2o h2c h2s hM'
      refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
        fun q hq => by
          have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs (h2s hq)).1.2.1; rw [h, norm_zero] at this; linarith
          simpa [flatPhi1Phase_invol hy1] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
    refine h4b2c_sheafLocal_id_of_fix_Y hA hVo hVc (hVs.trans fun _ h => h.1.1) hCompId (fun i => ?_) hP
    have hSh2Loc := hSh2 (flatAnn1 ∩ flatPhi1Phase ⁻¹' V) V hVimg_o hVimg_c Set.Subset.rfl hVo hVc Set.Subset.rfl
      (fun q hq => ⟨(hPhi1_D_maps j (hVs hq)).1, by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith
        change flatPhi1Phase (flatPhi1Phase q) ∈ V; rwa [flatPhi1Phase_invol hy1]⟩)
    have hImgY := fun d q (hq : q ∈ flatAnn1 ∩ flatPhi1Phase ⁻¹' V) =>
      hSpec_nj.2.1 i d q (hVimg_subD hq)
    have hY_ana : ∀ a : Fin 3, f1ZIsAnalytic 0 (flatAnn1 ∩ flatPhi1Phase ⁻¹' V) (f1ZCoordY a) :=
      fun a => h4b2c_f1ZIsAnalytic_coordY hA hVimg_o hVimg_c a
    have hYinv_ana := hYinv_ana_of hVimg_o hVimg_c (fun q hq h => by have := hq.1.2.1; rw [h, norm_zero] at this; linarith)
    have hProdY1 : f1ZEqOn (flatAnn1 ∩ flatPhi1Phase ⁻¹' V)
        (f1ZProd 0 0 (f1ZCoordY 1) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) f1ZOne := by
      intro d q hq
      have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
      have h1 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 1)
        hVimg_o (fun _ _ => trivial) (fun z _ => (f1Proj 1).analyticAt z) (g := fun y => (y 1)⁻¹) d q hq
      refine h1.trans ?_
      simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, mul_inv_cancel₀ hy1]
    have hProdY0 : f1ZEqOn (flatAnn1 ∩ flatPhi1Phase ⁻¹' V)
        (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)))
        (f1OfDrop 0 (f1DropQ0 fun q => q.1 0 / q.1 1)) := by
      intro d q hq
      have h1 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 0)
        hVimg_o (fun _ _ => trivial) (fun z _ => (f1Proj 0).analyticAt z) (g := fun y => (y 1)⁻¹) d q hq
      simpa only [f1ZCoordY, div_eq_mul_inv] using h1
    have hImageYinv : f1ZEqOn V (flatPhi1Loc j (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) (f1ZCoordY 1) := by
      set Qinv := flatPhi1Loc j (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))
      have hQinv_a : f1ZIsAnalytic 0 V Qinv := (hSh2Loc.2.2.2.2.1 0 _ hYinv_ana).1
      have hMul1 : f1ZEqOn V (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)) Qinv) f1ZOne := by
        intro d q hq
        have h1 := h4b2c_f1ZProd_congr hA hVo 0 0 (Q1 := Qinv) (Q2 := Qinv)
          (fun deg w hw => (hSpec_j.2.1 1 deg w (hVs hw)).symm) (fun _ _ _ => rfl) d q hq
        have h2 := hSh2Loc.2.2.2.2.2.1 0 0 (f1ZCoordY 1) _ (hY_ana 1) hYinv_ana d q hq
        have h3 := hSh2Loc.1 _ _ hProdY1 d q hq
        have h4 := hSh2Loc.2.1 d q hq
        exact h1.trans (h2.symm.trans (h3.trans h4))
      have hY1V := h4b2c_f1ZIsAnalytic_coordY hA hVo hVc 1
      have hYinvV := hYinv_ana_of hVo hVc (fun q hq h => by have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith)
      have hAssoc := (hF1.1 V 0 0 0 (f1ToDrop 0 (f1ZCoordY 1))
        (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) (f1ToDrop 0 Qinv)
        hY1V.2 hYinvV.2 hQinv_a.2).2.2.1
      have hY1YinvV : f1ZEqOn V (f1ZProd 0 0 (f1ZCoordY 1) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) f1ZOne := by
        intro d q hq
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith
        have h1 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 1)
          hVo (fun _ _ => trivial) (fun z _ => (f1Proj 1).analyticAt z) (g := fun y => (y 1)⁻¹) d q hq
        refine h1.trans ?_
        simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, mul_inv_cancel₀ hy1]
      intro d q hq
      have hL1 := h4b2c_f1ZProd_one_left hA 0 hQinv_a.1 d q hq
      have hL2 := h4b2c_f1ZProd_congr hA hVo 0 0 (Q1 := Qinv) (Q2 := Qinv) hY1YinvV (fun _ _ _ => rfl) d q hq
      have hR1 := h4b2c_f1ZProd_congr hA hVo 0 0 (P1 := f1ZCoordY 1) (P2 := f1ZCoordY 1)
        (fun _ _ _ => rfl) hMul1 d q hq
      have hR2 := h4b2c_f1ZProd_one_right hA 0 hY1V.1 d q hq
      have hAss : f1ZProd 0 0 (f1ZProd 0 0 (f1ZCoordY 1) (f1OfDrop 0 (f1DropQ0 fun w => (w.1 1)⁻¹))) Qinv d q.1 q.2 =
          f1ZProd 0 0 (f1ZCoordY 1) (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => (w.1 1)⁻¹)) Qinv) d q.1 q.2 := by
        simp only [f1ZProd, f1OfDrop, add_zero]
        split_ifs with hle
        · have h1 := hAssoc (0 - d).toNat q hq
          simpa only [h4b2_f1ToDrop_ofDrop] using h1
        · rfl
      exact hL1.symm.trans (hL2.symm.trans (hAss.trans (hR1.trans hR2)))
    fin_cases i
    · intro d q hq
      have h1 := hSh2Loc.1 _ _ (fun deg w hw => (hImgY deg w hw).trans (hProdY0 deg w hw).symm) d q hq
      have h2 := hSh2Loc.2.2.2.2.2.1 0 0 (f1ZCoordY 0) _ (hY_ana 0) hYinv_ana d q hq
      have h3 := h4b2c_f1ZProd_congr hA hVo 0 0 (fun deg w hw => hSpec_j.2.1 0 deg w (hVs hw)) hImageYinv d q hq
      have h4 : f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 1)) (f1ZCoordY 1) d q.1 q.2 =
          f1ZCoordY 0 d q.1 q.2 := by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith
        have hAna : AnalyticOnNhd ℂ (fun y : F1Coord => y 0 / y 1) {y | y 1 ≠ 0} :=
          fun y hy => ((f1Proj 0).analyticAt y).div ((f1Proj 1).analyticAt y) hy
        have h5 := h4b2_f1ZProd_coord_coord hVo (U_Y := {y | y 1 ≠ 0})
          (fun w hw h => by have := (hVs hw).1.2.1; rw [h, norm_zero] at this; linarith)
          hAna (g := fun y => y 1) d q hq
        refine h5.trans ?_
        simp only [f1ZCoordY, f1OfDrop, f1DropQ0, div_mul_cancel₀ _ hy1]
      exact h1.trans (h2.trans (h3.trans h4))
    · intro d q hq
      exact (hSh2Loc.1 _ _ hImgY d q hq).trans (hImageYinv d q hq)
    · intro d q hq
      have h1 := hSh2Loc.1 _ _ (fun deg w hw => by simpa [flatPhi1Phase, f1ZCoordY] using hImgY deg w hw) d q hq
      exact h1.trans (by simpa [flatPhi1Phase, f1ZCoordY] using hSpec_j.2.1 2 d q (hVs hq))
  refine ⟨?_, hInvolLoc, hPhi1_D_maps, hPhi1_D_sub_U⟩
  intro j k V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
  set V_img : Set F1PhasePt := flatAnn1 ∩ flatPhi1Phase ⁻¹' V_tgt
  have hImgo : IsOpen V_img := hPhi1Cont.isOpen_inter_preimage
    ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).inter
      ((isOpen_lt continuous_const ((continuous_apply 1).comp continuous_fst).norm).inter
       (isOpen_lt ((continuous_apply 1).comp continuous_fst).norm continuous_const))) h2o
  have hImgc : f1IsConic V_img := fun q hq c hc =>
    ⟨⟨mul_ne_zero hc hq.1.1, hq.1.2⟩, by
      change flatPhi1Phase (q.1, c • q.2) ∈ V_tgt; rw [hPhi1Hom q hq.1 c hc]; exact h2c _ hq.2 c hc⟩
  have hImg_sub_src : V_img ⊆ V_src := fun q hq => by
    have h1 := hMaps hq.2
    have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
    rwa [flatPhi1Phase_invol hy1] at h1
  have hImg_sub_Dj : V_img ⊆ flatDLoc1 (-j) := fun q hq => by
    have h1 := hPhi1_D_maps j (h2s hq.2).1
    have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
    rwa [flatPhi1Phase_invol hy1] at h1
  have hSpec_j := flatPhi1Loc_spec hA hF4 hF6 j
  have hSpec_nj := flatPhi1Loc_spec hA hF4 hF6 (-j)
  have hSpec_k := flatPhi1Loc_spec hA hF4 hF6 k
  have hSh_k : f1IsSheafLocalOpMap V_img V_tgt (flatPhi1Loc k) flatPhi1Phase :=
    fun U1 U2 hUo hUc hUs hVo hVc hVs hM =>
      hSpec_k.1 U1 U2 hUo hUc (hUs.trans (hImg_sub_src.trans (h1s.trans Set.inter_subset_right)))
        hVo hVc (hVs.trans (h2s.trans Set.inter_subset_right)) hM
  have hSh_nj : f1IsSheafLocalOpMap V_tgt V_img (flatPhi1Loc (-j)) flatPhi1Phase :=
    fun U1 U2 hUo hUc hUs hVo hVc hVs hM =>
      hSpec_nj.1 U1 U2 hUo hUc (hUs.trans ((h2s.trans Set.inter_subset_left).trans (hPhi1_D_sub_U j)))
        hVo hVc (hVs.trans hImg_sub_Dj) hM
  have hComp_jk := h4b2c_sheafLocal_comp hA h2o h2c (hPhi1Cont.mono fun _ h => (h2s h).1.1)
    (fun q hq c hc => hPhi1Hom q (h2s hq).1.1 c hc) (fun _ hq => hq.2) hSh_k hSh_nj
  have hCompId : f1IsSheafLocalOpMap V_img V_img (fun Q => flatPhi1Loc (-j) (flatPhi1Loc k Q)) id := by
    intro U1 U2 hUo hUc hUs hVo hVc hVs hM
    have hM' : Set.MapsTo (fun q => flatPhi1Phase (flatPhi1Phase q)) U2 U1 := fun q hq => by
      have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith
      dsimp only; rw [flatPhi1Phase_invol hy1]; exact hM hq
    have hL := hComp_jk U1 U2 hUo hUc hUs hVo hVc hVs hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hVs hq).1.2.1; rw [h, norm_zero] at this; linarith
        simpa [flatPhi1Phase_invol hy1] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hStep : f1ZEqOn V_img (flatPhi1Loc (-j) (flatPhi1Loc k P)) P := by
    refine h4b2c_sheafLocal_id_of_fix_Y hA hImgo hImgc (fun _ h => h.1.1) hCompId (fun i => ?_)
      (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)
    have hEq_Y : f1ZEqOn V_tgt (flatPhi1Loc k (f1ZCoordY i)) (flatPhi1Loc j (f1ZCoordY i)) :=
      fun d q hq => (hSpec_k.2.1 i d q (h2s hq).2).trans (hSpec_j.2.1 i d q (h2s hq).1).symm
    have hSh_nj_loc := hSh_nj V_tgt V_img h2o h2c Set.Subset.rfl hImgo hImgc Set.Subset.rfl (fun _ hq => hq.2)
    have h1 := hSh_nj_loc.1 _ _ hEq_Y
    have h2 := hInvolLoc (-j) V_img hImgo hImgc hImg_sub_Dj 0 (f1ZCoordY i)
      (h4b2c_f1ZIsAnalytic_coordY hA hImgo hImgc i)
    intro d q hq
    exact (h1 d q hq).trans (by simpa using h2 d q hq)
  have hSh_j : f1IsLocalOpMap V_img V_tgt (flatPhi1Loc j) (fun f q => f (flatPhi1Phase q)) :=
    hSpec_j.1 V_img V_tgt hImgo hImgc (hImg_sub_src.trans (h1s.trans Set.inter_subset_left))
      h2o h2c (h2s.trans Set.inter_subset_left) (fun q hq => ⟨(hPhi1_D_maps j (h2s hq).1).1, by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (h2s hq).1.1.2.1; rw [h, norm_zero] at this; linarith
        change flatPhi1Phase (flatPhi1Phase q) ∈ V_tgt; rwa [flatPhi1Phase_invol hy1]⟩)
  have hFkP_ana : f1ZIsAnalytic m V_tgt (flatPhi1Loc k P) :=
    ((hSh_k V_img V_tgt hImgo hImgc Set.Subset.rfl h2o h2c Set.Subset.rfl
      (fun q hq => ⟨(hPhi1_D_maps j (h2s hq).1).1, by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (h2s hq).1.1.2.1; rw [h, norm_zero] at this; linarith
        change flatPhi1Phase (flatPhi1Phase q) ∈ V_tgt; rwa [flatPhi1Phase_invol hy1]⟩)).2.2.2.2.1 m P
      (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)).1
  have hInv_k := hInvolLoc j V_tgt h2o h2c (h2s.trans Set.inter_subset_left) m (flatPhi1Loc k P) hFkP_ana
  intro d q hq
  exact (hSh_j.1 _ _ hStep d q hq).symm.trans (hInv_k d q hq)

private def flatPhi1Op : F1ZSym → F1ZSym :=
  h4b2GlueOp flatDLoc1 flatPhi1Loc

private def flatPhi2Op (P : F1ZSym) : F1ZSym :=
  h4LinearBaseOp flatSwapM (flatPhi1Op (h4LinearBaseOp flatSwapM P))

private def flatPhiOp (σ τ : P1P1Chart) (P : F1ZSym) : F1ZSym :=
  (if σ.1 = τ.1 then id else flatPhi1Op) ((if σ.2 = τ.2 then id else flatPhi2Op) P)

/-! ### Section 4: Complete Laws of `flatPhi1Op`, `flatPhi2Op`, and `flatPhiOp` -/

private def flatPhi2Dq1 : F1ZSym :=
  f1TwoTermSym
    (fun j => match j with
      | 0 => fun y => -y 0 * y 2
      | 1 => fun _ => 0
      | 2 => fun y => -(y 2) ^ 2)
    (fun y => -(3 / 2 : ℂ) * y 2)

private lemma h4b2c_f1ZIsAnalytic_coord0 {U : Set F1PhasePt} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hg : ∀ q ∈ U, AnalyticAt ℂ g q.1) :
    f1ZIsAnalytic 0 U (f1OfDrop 0 (f1DropQ0 fun q => g q.1)) := by
  have hana : AnalyticOnNhd ℂ (fun q : F1PhasePt => g q.1) U := fun q hq =>
    (hg q hq).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt q)
  refine ⟨fun deg hdeg _ _ => by simp [f1OfDrop, show ¬ deg ≤ 0 by omega], hUo, hUc,
    fun r => match r with
      | 0 => ⟨by
          have heq : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) 0 =
              fun q : F1PhasePt => g q.1 := by
            funext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
          rw [heq]; exact hana,
          fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]⟩
      | r + 1 =>
          have hz : ∀ w, f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) (r + 1) w = 0 :=
            fun w => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hUo (fun w _ => (hz w).symm),
           fun _ _ _ _ => by simp [hz]⟩,
    fun K hK hKs => by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hana.continuousOn.mono hKs)
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r z hz => ?_⟩
      cases r with
      | zero => simpa [f1ToDrop, f1OfDrop, f1DropQ0] using le_trans (hM z hz) (le_max_left M 0)
      | succ r =>
          have h0 : f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1)) (r + 1) z.1 z.2 = 0 := by
            simp only [f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          rw [h0, norm_zero]; positivity⟩

private lemma h4b2c_sheafLocal_inv_coord
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {V_src V_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    {g : F1Coord → ℂ} (a : Fin 3)
    (hVso : IsOpen V_src) (hVsc : f1IsConic V_src)
    (hVto : IsOpen V_tgt) (hVtc : f1IsConic V_tgt)
    (hMaps : Set.MapsTo Φ V_tgt V_src)
    (hφ : f1IsSheafLocalOpMap V_src V_tgt φ Φ)
    (hne_src : ∀ q ∈ V_src, q.1 a ≠ 0)
    (hg_ana : ∀ q ∈ V_tgt, AnalyticAt ℂ g q.1)
    (hg_ne : ∀ q ∈ V_tgt, g q.1 ≠ 0)
    (hImgA : f1ZEqOn V_tgt (φ (f1ZCoordY a)) (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) :
    f1ZEqOn V_tgt (φ (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹)))
      (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)) := by
  have hLoc := hφ V_src V_tgt hVso hVsc Set.Subset.rfl hVto hVtc Set.Subset.rfl hMaps
  have hYa_src : f1ZIsAnalytic 0 V_src (f1ZCoordY a) := h4b2c_f1ZIsAnalytic_coordY hA hVso hVsc a
  have hYinv_src : f1ZIsAnalytic 0 V_src (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹)) :=
    h4b2c_f1ZIsAnalytic_coord0 hVso hVsc fun q hq =>
      ((ContinuousLinearMap.proj (R := ℂ) a).analyticAt q.1).inv (hne_src q hq)
  set Qinv := φ (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹))
  have hQinv_a : f1ZIsAnalytic 0 V_tgt Qinv := (hLoc.2.2.2.2.1 0 _ hYinv_src).1
  have hProdSrc : f1ZEqOn V_src
      (f1ZProd 0 0 (f1ZCoordY a) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹))) f1ZOne := by
    intro d q hq
    have h1 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y a)
      hVso (fun _ _ => trivial) (fun z _ => (f1Proj a).analyticAt z) (g := fun y => (y a)⁻¹) d q hq
    refine h1.trans ?_
    simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, mul_inv_cancel₀ (hne_src q hq)]
  have hMul1 : f1ZEqOn V_tgt (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1)) Qinv) f1ZOne := by
    intro d q hq
    have h1 := h4b2c_f1ZProd_congr hA hVto 0 0 (Q1 := Qinv) (Q2 := Qinv)
      (fun deg w hw => (hImgA deg w hw).symm) (fun _ _ _ => rfl) d q hq
    have h2 := hLoc.2.2.2.2.2.1 0 0 (f1ZCoordY a) _ hYa_src hYinv_src d q hq
    have h3 := hLoc.1 _ _ hProdSrc d q hq
    have h4 := hLoc.2.1 d q hq
    exact h1.trans (h2.symm.trans (h3.trans h4))
  have hg_sym := h4b2c_f1ZIsAnalytic_coord0 hVto hVtc hg_ana
  have hginv_sym : f1ZIsAnalytic 0 V_tgt (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)) :=
    h4b2c_f1ZIsAnalytic_coord0 (g := fun y => (g y)⁻¹) hVto hVtc fun q hq => (hg_ana q hq).inv (hg_ne q hq)
  have hAssoc := (hF1.1 V_tgt 0 0 0 (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)))
    (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) (f1ToDrop 0 Qinv)
    hginv_sym.2 hg_sym.2 hQinv_a.2).2.2.1
  have hGinvG : f1ZEqOn V_tgt
      (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)) (f1OfDrop 0 (f1DropQ0 fun q => g q.1)))
      f1ZOne := by
    intro d q hq
    have hU_Y : AnalyticOnNhd ℂ (fun y => (g y)⁻¹) {y | AnalyticAt ℂ g y ∧ g y ≠ 0} :=
      fun y hy => hy.1.inv hy.2
    have h1 := h4b2_f1ZProd_coord_coord hVto (U_Y := {y | AnalyticAt ℂ g y ∧ g y ≠ 0})
      (fun w hw => ⟨hg_ana w hw, hg_ne w hw⟩) hU_Y (g := g) d q hq
    refine h1.trans ?_
    simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, inv_mul_cancel₀ (hg_ne q hq)]
  intro d q hq
  have hL1 := h4b2c_f1ZProd_one_left hA 0 hQinv_a.1 d q hq
  have hL2 := h4b2c_f1ZProd_congr hA hVto 0 0 (Q1 := Qinv) (Q2 := Qinv) hGinvG (fun _ _ _ => rfl) d q hq
  have hR1 := h4b2c_f1ZProd_congr hA hVto 0 0
    (P1 := f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹))
    (P2 := f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹)) (fun _ _ _ => rfl) hMul1 d q hq
  have hR2 := h4b2c_f1ZProd_one_right hA 0 hginv_sym.1 d q hq
  have hAss : f1ZProd 0 0 (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹))
      (f1OfDrop 0 (f1DropQ0 fun w => g w.1))) Qinv d q.1 q.2 =
      f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹))
        (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => g w.1)) Qinv) d q.1 q.2 := by
    simp only [f1ZProd, f1OfDrop, add_zero]
    split_ifs with hle
    · have h1 := hAssoc (0 - d).toNat q hq
      simpa only [h4b2_f1ToDrop_ofDrop] using h1
    · rfl
  exact hL1.symm.trans (hL2.symm.trans (hAss.trans (hR1.trans hR2)))

private lemma flatConicSector_open_conic : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd),
   fun _ hq _ hc => mul_ne_zero hc hq⟩

private lemma flatAnn1_open_conic : IsOpen flatAnn1 ∧ f1IsConic flatAnn1 :=
  ⟨flatConicSector_open_conic.1.inter
    ((isOpen_lt continuous_const ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm).inter
     (isOpen_lt ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm continuous_const)),
   fun _ hq _ hc => ⟨mul_ne_zero hc hq.1, hq.2⟩⟩

private lemma flatAnn2_open_conic : IsOpen flatAnn2 ∧ f1IsConic flatAnn2 :=
  ⟨flatConicSector_open_conic.1.inter
    ((isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm).inter
     (isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm continuous_const)),
   fun _ hq _ hc => ⟨mul_ne_zero hc hq.1, hq.2⟩⟩

private lemma flatPhi1Phase_props :
    ContinuousOn flatPhi1Phase flatAnn1 ∧
    (∀ q ∈ flatAnn1, ∀ c : ℂ, c ≠ 0 →
      flatPhi1Phase (q.1, c • q.2) = ((flatPhi1Phase q).1, c • (flatPhi1Phase q).2)) ∧
    Set.MapsTo flatPhi1Phase flatAnn1 flatAnn1 ∧
    (∀ q, q ∈ flatAnn2 → q.1 1 ≠ 0 → flatPhi1Phase q ∈ flatAnn2) ∧
    (∀ q, (conjVec (flatPhi1Phase (conjVec q.1, conjVec q.2)).1,
      conjVec (flatPhi1Phase (conjVec q.1, conjVec q.2)).2) = flatPhi1Phase q) := by
  have h1 : ∀ q ∈ flatAnn1, q.1 1 ≠ 0 := fun q hq h => by
    have := hq.2.1; rw [h, norm_zero] at this; linarith
  refine ⟨?_, fun q _ c _ => by ext i <;> fin_cases i <;> simp [flatPhi1Phase] <;> ring,
    fun q hq => ?_, fun q hq hy1 => ⟨mul_ne_zero hy1 hq.1, hq.2⟩, fun q => ?_⟩
  · refine (continuousOn_pi.mpr fun i => ?_).prodMk (continuousOn_pi.mpr fun i => ?_)
    · fin_cases i
      · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn.div
          ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn h1
      · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn.inv₀ h1
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn
    · fin_cases i
      · exact (((continuous_apply (1 : Fin 3)).comp continuous_fst).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
      · exact (((((continuous_apply (0 : Fin 3)).comp continuous_fst).neg.mul
          ((continuous_apply (1 : Fin 3)).comp continuous_fst)).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).sub
          ((((continuous_apply (1 : Fin 3)).comp continuous_fst).pow 2).mul
          ((continuous_apply (1 : Fin 3)).comp continuous_snd))).continuousOn
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn
  · have hy1 := h1 q hq
    refine ⟨mul_ne_zero hy1 hq.1, ?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖(q.1 1)⁻¹‖
      rw [norm_inv, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by linarith [hq.2.1]) hq.2.2
    · change ‖(q.1 1)⁻¹‖ < 2
      rw [norm_inv, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hq.2.1
  · ext i <;> fin_cases i <;> simp [flatPhi1Phase, conjVec]

private lemma flatSwapM_props :
    (∀ q : F1PhasePt, h4LinearBasePhase flatSwapM (h4LinearBasePhase flatSwapM q) = q) ∧
    (∀ P : F1ZSym, h4LinearBaseOp flatSwapM (h4LinearBaseOp flatSwapM P) = P) ∧
    (∀ q : F1PhasePt, h4LinearBasePhase flatSwapM q ∈ flatAnn1 ↔ q ∈ flatAnn2) ∧
    (∀ q : F1PhasePt, h4LinearBasePhase flatSwapM q ∈ flatAnn2 ↔ q ∈ flatAnn1) ∧
    (∀ q : F1PhasePt, h4LinearBasePhase flatSwapM (flatPhi1Phase (h4LinearBasePhase flatSwapM q)) =
      flatPhi2Phase q) ∧
    (∀ P : F1ZSym, f1ZConj (h4LinearBaseOp flatSwapM P) = h4LinearBaseOp flatSwapM (f1ZConj P)) ∧
    Continuous (h4LinearBasePhase flatSwapM) ∧
    (∀ (q : F1PhasePt) (c : ℂ),
      h4LinearBasePhase flatSwapM (q.1, c • q.2) =
        ((h4LinearBasePhase flatSwapM q).1, c • (h4LinearBasePhase flatSwapM q).2)) := by
  have hinv : flatSwapM⁻¹ = flatSwapM := (flatRot_inv_mul 0).2.2
  have hsq : ∀ v : F1Coord, flatSwapM.mulVec (flatSwapM.mulVec v) = v := fun v => by
    ext i; fin_cases i <;> simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  have htrans : flatSwapM.transpose = flatSwapM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [flatSwapM]
  refine ⟨fun q => by
      dsimp only [h4LinearBasePhase]; rw [hinv, htrans, hsq, hsq],
    fun P => by
      funext d y p; dsimp only [h4LinearBaseOp]; rw [hinv, htrans, hsq, hsq],
    fun q => by
      dsimp only [flatAnn1, flatAnn2, f1ConicSector, h4LinearBasePhase]
      rw [hinv, htrans]; simp [flatSwapM, dotProduct, Fin.sum_univ_three],
    fun q => by
      dsimp only [flatAnn1, flatAnn2, f1ConicSector, h4LinearBasePhase]
      rw [hinv, htrans]; simp [flatSwapM, dotProduct, Fin.sum_univ_three],
    fun q => by
      dsimp only [h4LinearBasePhase]; rw [hinv, htrans]
      ext i <;> fin_cases i <;> simp [flatSwapM, flatPhi1Phase, flatPhi2Phase, dotProduct, Fin.sum_univ_three],
    fun P => by
      funext d y p; dsimp only [f1ZConj, h4LinearBaseOp]; rw [hinv, htrans]
      have hc : ∀ v : F1Coord, flatSwapM.mulVec (conjVec v) = conjVec (flatSwapM.mulVec v) := fun v => by
        ext i; fin_cases i <;> simp [flatSwapM, conjVec, dotProduct, Fin.sum_univ_three]
      rw [hc, hc],
    ((Matrix.toLin' flatSwapM).toContinuousLinearMap.continuous.comp continuous_fst).prodMk
      ((Matrix.toLin' flatSwapM⁻¹.transpose).toContinuousLinearMap.continuous.comp continuous_snd),
    fun q c => by simp [h4LinearBasePhase, Matrix.mulVec_smul]⟩

private lemma flatPhi2Phase_props :
    ContinuousOn flatPhi2Phase flatAnn2 ∧
    (∀ q ∈ flatAnn2, ∀ c : ℂ, c ≠ 0 →
      flatPhi2Phase (q.1, c • q.2) = ((flatPhi2Phase q).1, c • (flatPhi2Phase q).2)) ∧
    Set.MapsTo flatPhi2Phase flatAnn2 flatAnn2 ∧
    (∀ q, q ∈ flatAnn1 → q.1 2 ≠ 0 → flatPhi2Phase q ∈ flatAnn1) ∧
    (∀ {q : F1PhasePt}, q.1 2 ≠ 0 → flatPhi2Phase (flatPhi2Phase q) = q) ∧
    (∀ {q : F1PhasePt}, q.1 1 ≠ 0 → q.1 2 ≠ 0 →
      flatPhi1Phase (flatPhi2Phase q) = flatPhi2Phase (flatPhi1Phase q)) ∧
    (∀ q, (conjVec (flatPhi2Phase (conjVec q.1, conjVec q.2)).1,
      conjVec (flatPhi2Phase (conjVec q.1, conjVec q.2)).2) = flatPhi2Phase q) := by
  have hS := flatSwapM_props
  have h1 := flatPhi1Phase_props
  refine ⟨?_, fun q _ c _ => by ext i <;> fin_cases i <;> simp [flatPhi2Phase] <;> ring,
    fun q hq => by
      rw [← hS.2.2.2.2.1]; rw [hS.2.2.2.1]
      exact h1.2.2.1 ((hS.2.2.1 q).mpr hq),
    fun q hq hy2 => ⟨mul_ne_zero hy2 hq.1, hq.2⟩,
    fun {q} hy2 => by
      ext i <;> fin_cases i
      · simp [flatPhi2Phase]; field_simp [hy2]
      · rfl
      · simp [flatPhi2Phase]
      · simp [flatPhi2Phase]; field_simp [hy2]
      · rfl
      · simp [flatPhi2Phase]; field_simp [hy2]; ring,
    fun {q} hy1 hy2 => by
      ext i <;> fin_cases i <;> simp [flatPhi1Phase, flatPhi2Phase] <;> field_simp [hy1, hy2],
    fun q => by ext i <;> fin_cases i <;> simp [flatPhi2Phase, conjVec]⟩
  · have hEq : Set.EqOn flatPhi2Phase
        (fun q => h4LinearBasePhase flatSwapM (flatPhi1Phase (h4LinearBasePhase flatSwapM q))) flatAnn2 :=
      fun q _ => (hS.2.2.2.2.1 q).symm
    exact (hS.2.2.2.2.2.2.1.continuousOn.comp
      (h1.1.comp hS.2.2.2.2.2.2.1.continuousOn (fun q hq => (hS.2.2.1 q).mpr hq))
      (fun _ _ => Set.mem_univ _)).congr hEq

private lemma flatPhi1Op_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    f1IsSheafLocalOpMap f1ConicSector flatAnn1 flatPhi1Op flatPhi1Phase ∧
    (∀ i : Fin 3, f1ZEqOn flatAnn1 (flatPhi1Op (f1ZCoordY i))
      (f1OfDrop 0 (f1DropQ0 fun q => (flatPhi1Phase q).1 i))) ∧
    f1ZEqOn flatAnn1 (flatPhi1Op g1OpP0) g1OpP0 ∧
    f1ZEqOn flatAnn1 (flatPhi1Op (g1OpDq 0)) flatPhi1Dq0 ∧
    f1ZEqOn flatAnn1 (flatPhi1Op (g1OpDq 1)) (g1OpDq 1) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatAnn1 → V_tgt ⊆ V_src →
      f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (flatPhi1Op (flatPhi1Op P)) P) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatAnn1 →
      Set.MapsTo flatPhi1Phase V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (f1ZConj (flatPhi1Op (f1ZConj P))) (flatPhi1Op P)) := by
  have hAg := flatPhi1Loc_agree hA hF1 hF4 hF6
  have hLinCont : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, Continuous (h4LinearBasePhase M) := fun M =>
    ((Matrix.toLin' M).toContinuousLinearMap.continuous.comp continuous_fst).prodMk
      ((Matrix.toLin' M⁻¹.transpose).toContinuousLinearMap.continuous.comp continuous_snd)
  have hLinHom : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (q : F1PhasePt) (c : ℂ),
      h4LinearBasePhase M (q.1, c • q.2) = ((h4LinearBasePhase M q).1, c • (h4LinearBasePhase M q).2) :=
    fun M q c => by simp [h4LinearBasePhase, Matrix.mulVec_smul]
  have hD_oc : ∀ k : Fin 4, IsOpen (flatDLoc1 k) ∧ f1IsConic (flatDLoc1 k) := fun k =>
    ⟨flatAnn1_open_conic.1.inter ((flatCayleyDisk_open_conic _).1.preimage (hLinCont _)),
     fun q hq c hc => ⟨flatAnn1_open_conic.2 q hq.1 c hc, by
       change h4LinearBasePhase (flatRotR k) (q.1, c • q.2) ∈ flatCayleyDisk (6 / 10)
       rw [hLinHom]; exact (flatCayleyDisk_open_conic _).2 _ hq.2 c hc⟩⟩
  have hU_oc : ∀ k : Fin 4, IsOpen (flatULoc1 k) ∧ f1IsConic (flatULoc1 k) ∧
      Set.MapsTo flatPhi1Phase (flatDLoc1 k ∩ flatAnn1) (flatULoc1 k) := fun k =>
    ⟨flatAnn1_open_conic.1.inter ((flatCayleyDisk_open_conic _).1.preimage (hLinCont _)),
     fun q hq c hc => ⟨flatAnn1_open_conic.2 q hq.1 c hc, by
       change h4LinearBasePhase (flatRotL k)⁻¹ (q.1, c • q.2) ∈ flatCayleyDisk (7 / 10)
       rw [hLinHom]; exact (flatCayleyDisk_open_conic _).2 _ hq.2 c hc⟩,
     fun q hq => by
       have h1 := hAg.2.2.2 (-k) (hAg.2.2.1 k hq.1)
       simpa using h1⟩
  have hGlue := h4b2GlueOp_spec hA (D_src := f1ConicSector) (D_tgt := flatAnn1) (Φ := flatPhi1Phase)
    hD_oc hU_oc flatAnn1_cover (fun k => (flatPhi1Loc_spec hA hF4 hF6 k).1) hAg.1
  have hP0_ana : f1ZIsAnalytic 1 f1ConicSector g1OpP0 := by
    rw [h4b2_g1OpP0_eq_twoTerm]
    exact h4b2_f1TwoTermSym_isAnalytic (U_Y := Set.univ) flatConicSector_open_conic.1
      flatConicSector_open_conic.2 (fun _ _ => trivial)
      (fun j y _ => by fin_cases j; exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt y; exact analyticAt_const; exact analyticAt_const)
      (fun _ _ => analyticAt_const)
  have hInvol : ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatAnn1 → V_tgt ⊆ V_src →
      f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (flatPhi1Op (flatPhi1Op P)) P := by
    intro V_src V_tgt m P h1o h1c h1s h2o h2c h2s hSub hP d q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (flatAnn1_cover (h2s hq))
    set W := V_tgt ∩ flatDLoc1 k
    have hWo : IsOpen W := h2o.inter (hD_oc k).1
    have hWc : f1IsConic W := fun w hw c hc => ⟨h2c w hw.1 c hc, (hD_oc k).2 w hw.2 c hc⟩
    set W_img := flatAnn1 ∩ flatPhi1Phase ⁻¹' W
    have hWio : IsOpen W_img := flatPhi1Phase_props.1.isOpen_inter_preimage flatAnn1_open_conic.1 hWo
    have hWic : f1IsConic W_img := fun w hw c hc =>
      ⟨flatAnn1_open_conic.2 w hw.1 c hc, by
        change flatPhi1Phase (w.1, c • w.2) ∈ W
        rw [flatPhi1Phase_props.2.1 w hw.1 c hc]; exact hWc _ hw.2 c hc⟩
    have hWi_subD : W_img ⊆ flatDLoc1 (-k) := fun w hw => by
      have h1 := hAg.2.2.1 k hw.2.2
      have hy1 : w.1 1 ≠ 0 := by intro h; have := hw.1.2.1; rw [h, norm_zero] at this; linarith
      rwa [flatPhi1Phase_invol hy1] at h1
    have hMaps_W : Set.MapsTo flatPhi1Phase W W_img := fun w hw =>
      ⟨flatPhi1Phase_props.2.2.1 (h2s hw.1), by
        have hy1 : w.1 1 ≠ 0 := by intro h; have := (h2s hw.1).2.1; rw [h, norm_zero] at this; linarith
        change flatPhi1Phase (flatPhi1Phase w) ∈ W; rwa [flatPhi1Phase_invol hy1]⟩
    have hMaps_Wi : Set.MapsTo flatPhi1Phase W_img W := fun _ hw => hw.2
    have hP_W : f1ZIsAnalytic m W P :=
      h4b2c_f1ZIsAnalytic_mono_set hA hWo hWc (Set.inter_subset_left.trans hSub) hP
    have hFP_ana : f1ZIsAnalytic m W_img (flatPhi1Op P) :=
      ((hGlue.1 W W_img hWo hWc (Set.inter_subset_left.trans (h2s.trans fun _ h => h.1))
        hWio hWic Set.inter_subset_left hMaps_Wi).2.2.2.2.1 m P hP_W).1
    have hEq_outer : f1ZEqOn W (flatPhi1Op (flatPhi1Op P)) (flatPhi1Loc k (flatPhi1Op P)) :=
      hGlue.2 k W_img W m (flatPhi1Op P) hWio hWic (Set.inter_subset_left.trans fun _ h => h.1)
        hWo hWc (fun w hw => ⟨h2s hw.1, hw.2⟩) hMaps_W hFP_ana
    have hEq_inner : f1ZEqOn W_img (flatPhi1Op P) (flatPhi1Loc (-k) P) :=
      hGlue.2 (-k) W W_img m P hWo hWc (Set.inter_subset_left.trans (h2s.trans fun _ h => h.1))
        hWio hWic (fun w hw => ⟨hw.1, hWi_subD hw⟩) hMaps_Wi hP_W
    have hLoc_k := (flatPhi1Loc_spec hA hF4 hF6 k).1 W_img W hWio hWic
      (fun w hw => by simpa using hAg.2.2.2 (-k) (hWi_subD hw)) hWo hWc Set.inter_subset_right hMaps_W
    have hInv_k := hAg.2.1 k W hWo hWc Set.inter_subset_right m P hP_W
    exact (hEq_outer d q ⟨hq, hk⟩).trans
      ((hLoc_k.1 _ _ hEq_inner d q ⟨hq, hk⟩).trans (hInv_k d q ⟨hq, hk⟩))
  have hYimg : ∀ i : Fin 3, f1ZEqOn flatAnn1 (flatPhi1Op (f1ZCoordY i))
      (f1OfDrop 0 (f1DropQ0 fun q => (flatPhi1Phase q).1 i)) := fun i d q hq => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (flatAnn1_cover hq)
    have hEq := hGlue.2 k f1ConicSector (flatDLoc1 k) 0 (f1ZCoordY i)
      flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
      (hD_oc k).1 (hD_oc k).2 (fun w hw => ⟨hw.1, hw⟩)
      (fun w hw => (flatPhi1Phase_props.2.2.1 hw.1).1)
      (h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 i) d q hk
    exact hEq.trans ((flatPhi1Loc_spec hA hF4 hF6 k).2.1 i d q hk)
  refine ⟨hGlue.1, hYimg, ?_, ?_, ?_, hInvol, ?_⟩
  · intro d q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (flatAnn1_cover hq)
    have hEq := hGlue.2 k f1ConicSector (flatDLoc1 k) 1 g1OpP0
      flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
      (hD_oc k).1 (hD_oc k).2 (fun w hw => ⟨hw.1, hw⟩)
      (fun w hw => (flatPhi1Phase_props.2.2.1 hw.1).1) hP0_ana d q hk
    exact hEq.trans ((flatPhi1Loc_spec hA hF4 hF6 k).2.2.1 d q hk)
  · intro d q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (flatAnn1_cover hq)
    have hEq := hGlue.2 k f1ConicSector (flatDLoc1 k) 1 (g1OpDq 0)
      flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
      (hD_oc k).1 (hD_oc k).2 (fun w hw => ⟨hw.1, hw⟩)
      (fun w hw => (flatPhi1Phase_props.2.2.1 hw.1).1)
      (h4b2c_f1ZIsAnalytic_coordP hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 1) d q hk
    exact hEq.trans ((flatPhi1Loc_spec hA hF4 hF6 k).2.2.2.1 d q hk)
  · intro d q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (flatAnn1_cover hq)
    have hEq := hGlue.2 k f1ConicSector (flatDLoc1 k) 1 (g1OpDq 1)
      flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
      (hD_oc k).1 (hD_oc k).2 (fun w hw => ⟨hw.1, hw⟩)
      (fun w hw => (flatPhi1Phase_props.2.2.1 hw.1).1)
      (h4b2c_f1ZIsAnalytic_coordP hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 2) d q hk
    exact hEq.trans ((flatPhi1Loc_spec hA hF4 hF6 k).2.2.2.2 d q hk)
  · -- Conjugation invariance of flatPhi1Op
    intro V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
    set V_img : Set F1PhasePt := flatAnn1 ∩ flatPhi1Phase ⁻¹' V_tgt
    have hImgo : IsOpen V_img := flatPhi1Phase_props.1.isOpen_inter_preimage flatAnn1_open_conic.1 h2o
    have hImgc : f1IsConic V_img := fun q hq c hc =>
      ⟨flatAnn1_open_conic.2 q hq.1 c hc, by
        change flatPhi1Phase (q.1, c • q.2) ∈ V_tgt
        rw [flatPhi1Phase_props.2.1 q hq.1 c hc]; exact h2c _ hq.2 c hc⟩
    have hImg_sub_src : V_img ⊆ V_src := fun q hq => by
      have h1 := hMaps hq.2
      have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
      rwa [flatPhi1Phase_invol hy1] at h1
    have hMaps_t2i : Set.MapsTo flatPhi1Phase V_tgt V_img := fun q hq =>
      ⟨flatPhi1Phase_props.2.2.1 (h2s hq), by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (h2s hq).2.1; rw [h, norm_zero] at this; linarith
        change flatPhi1Phase (flatPhi1Phase q) ∈ V_tgt; rwa [flatPhi1Phase_invol hy1]⟩
    have hConj_conic : f1ConjPhaseSet f1ConicSector = f1ConicSector := by
      ext q; simp [f1ConjPhaseSet, f1ConicSector, conjVec]
    have hConj_ann1 : f1ConjPhaseSet flatAnn1 = flatAnn1 := by
      ext q; simp [f1ConjPhaseSet, flatAnn1, f1ConicSector, conjVec]
    have hShConj0 := h4b2c_sheafLocal_conj hA hGlue.1
    rw [hConj_conic, hConj_ann1] at hShConj0
    have hShConj : f1IsSheafLocalOpMap f1ConicSector flatAnn1
        (fun Q => f1ZConj (flatPhi1Op (f1ZConj Q))) flatPhi1Phase := by
      intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
      have hM' : Set.MapsTo (fun q => (conjVec (flatPhi1Phase (conjVec q.1, conjVec q.2)).1,
          conjVec (flatPhi1Phase (conjVec q.1, conjVec q.2)).2)) U2 U1 :=
        fun q hq => by dsimp only; rw [flatPhi1Phase_props.2.2.2.2 q]; exact hM hq
      have hL := hShConj0 U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM'
      refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
        fun q hq => by
          dsimp only [flatPhi1Op]
          simpa [flatPhi1Phase_props.2.2.2.2 q] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
    have hSh1 : f1IsSheafLocalOpMap V_img V_tgt (fun Q => f1ZConj (flatPhi1Op (f1ZConj Q))) flatPhi1Phase :=
      fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        hShConj U1 U2 hU1o hU1c (hU1s.trans (Set.inter_subset_left.trans fun _ h => h.1))
          hU2o hU2c (hU2s.trans h2s) hM
    have hSh2 : f1IsSheafLocalOpMap V_tgt V_img flatPhi1Op flatPhi1Phase :=
      fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        hGlue.1 U1 U2 hU1o hU1c (hU1s.trans (h2s.trans fun _ h => h.1))
          hU2o hU2c (hU2s.trans Set.inter_subset_left) hM
    have hComp := h4b2c_sheafLocal_comp hA h2o h2c
      (flatPhi1Phase_props.1.mono h2s) (fun q hq c hc => flatPhi1Phase_props.2.1 q (h2s hq) c hc)
      (fun _ hq => hq.2) hSh1 hSh2
    have hCompId : f1IsSheafLocalOpMap V_img V_img
        (fun Q => flatPhi1Op (f1ZConj (flatPhi1Op (f1ZConj Q)))) id := by
      intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
      have hM' : Set.MapsTo (fun q => flatPhi1Phase (flatPhi1Phase q)) U2 U1 := fun q hq => by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hU2s hq).1.2.1; rw [h, norm_zero] at this; linarith
        dsimp only; rw [flatPhi1Phase_invol hy1]; exact hM hq
      have hL := hComp U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM'
      refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
        fun q hq => by
          have hy1 : q.1 1 ≠ 0 := by intro h; have := (hU2s hq).1.2.1; rw [h, norm_zero] at this; linarith
          simpa [flatPhi1Phase_invol hy1] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
    have hStep : f1ZEqOn V_img (flatPhi1Op (f1ZConj (flatPhi1Op (f1ZConj P)))) P := by
      refine h4b2c_sheafLocal_id_of_fix_Y hA hImgo hImgc (Set.inter_subset_left.trans fun _ h => h.1)
        hCompId (fun i => ?_) (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)
      have hConjY : f1ZConj (f1ZCoordY i) = f1ZCoordY i := by
        funext d y p; simp only [f1ZConj, f1ZCoordY, f1OfDrop, f1DropQ0]
        split_ifs <;> simp [conjVec]
      have hEqMid : f1ZEqOn V_tgt (f1ZConj (flatPhi1Op (f1ZConj (f1ZCoordY i)))) (flatPhi1Op (f1ZCoordY i)) := by
        intro d q hq
        rw [hConjY]
        have hqC : (conjVec q.1, conjVec q.2) ∈ flatAnn1 :=
          ⟨by simpa [f1ConicSector, conjVec] using (h2s hq).1,
           by simpa [conjVec] using (h2s hq).2.1,
           by simpa [conjVec] using (h2s hq).2.2⟩
        have h1 : f1ZConj (flatPhi1Op (f1ZCoordY i)) d q.1 q.2 =
            star (flatPhi1Op (f1ZCoordY i) d (conjVec q.1) (conjVec q.2)) := rfl
        rw [h1, hYimg i d (conjVec q.1, conjVec q.2) hqC]
        refine Eq.trans ?_ (hYimg i d q (h2s hq)).symm
        simp only [f1OfDrop, f1DropQ0]
        split_ifs
        · fin_cases i <;> simp [flatPhi1Phase, conjVec]
        · simp
        · simp
      have hLoc2 := hSh2 V_tgt V_img h2o h2c Set.Subset.rfl hImgo hImgc Set.Subset.rfl (fun _ hq => hq.2)
      have hInvY := hInvol f1ConicSector V_img 0 (f1ZCoordY i)
        flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
        hImgo hImgc Set.inter_subset_left (Set.inter_subset_left.trans fun _ h => h.1)
        (h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 i)
      intro d q hq
      exact (hLoc2.1 _ _ hEqMid d q hq).trans (hInvY d q hq)
    have hConjP_ana : f1ZIsAnalytic m V_tgt (f1ZConj (flatPhi1Op (f1ZConj P))) :=
      ((hSh1 V_img V_tgt hImgo hImgc Set.Subset.rfl h2o h2c Set.Subset.rfl hMaps_t2i).2.2.2.2.1 m P
        (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)).1
    have hLocOut := hGlue.1 V_img V_tgt hImgo hImgc (Set.inter_subset_left.trans fun _ h => h.1)
      h2o h2c h2s hMaps_t2i
    have hInvOut := hInvol V_tgt V_tgt m (f1ZConj (flatPhi1Op (f1ZConj P)))
      h2o h2c (h2s.trans fun _ h => h.1) h2o h2c h2s Set.Subset.rfl hConjP_ana
    intro d q hq
    exact (hInvOut d q hq).symm.trans (hLocOut.1 _ _ hStep d q hq)

private lemma flatPhi2Op_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    f1IsSheafLocalOpMap f1ConicSector flatAnn2 flatPhi2Op flatPhi2Phase ∧
    (∀ i : Fin 3, f1ZEqOn flatAnn2 (flatPhi2Op (f1ZCoordY i))
      (f1OfDrop 0 (f1DropQ0 fun q => (flatPhi2Phase q).1 i))) ∧
    f1ZEqOn flatAnn2 (flatPhi2Op g1OpP0) g1OpP0 ∧
    f1ZEqOn flatAnn2 (flatPhi2Op (g1OpDq 0)) (g1OpDq 0) ∧
    f1ZEqOn flatAnn2 (flatPhi2Op (g1OpDq 1)) flatPhi2Dq1 ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatAnn2 → V_tgt ⊆ V_src →
      f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (flatPhi2Op (flatPhi2Op P)) P) ∧
    (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatAnn2 →
      Set.MapsTo flatPhi2Phase V_tgt V_src → f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (f1ZConj (flatPhi2Op (f1ZConj P))) (flatPhi2Op P)) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have hS := flatSwapM_props
  have hSwSh := (flatRot_sheafLocal hA 0).2.2
  have hSwInv : flatSwapM⁻¹ = flatSwapM := (flatRot_inv_mul 0).2.2
  have hSwT : flatSwapM.transpose = flatSwapM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [flatSwapM]
  have hSw_conic : ∀ q : F1PhasePt, h4LinearBasePhase flatSwapM q ∈ f1ConicSector ↔ q ∈ f1ConicSector := by
    intro q; dsimp only [f1ConicSector, h4LinearBasePhase]; rw [hSwInv, hSwT]
    simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  have hComp1 := h4b2c_sheafLocal_comp hA flatConicSector_open_conic.1 flatConicSector_open_conic.2
    hS.2.2.2.2.2.2.1.continuousOn (fun q _ c _ => hS.2.2.2.2.2.2.2 q c)
    (fun q hq => (h1.1 f1ConicSector flatAnn1 flatConicSector_open_conic.1 flatConicSector_open_conic.2
      Set.Subset.rfl flatAnn1_open_conic.1 flatAnn1_open_conic.2 Set.Subset.rfl
      (fun _ hw => (flatPhi1Phase_props.2.2.1 hw).1) |> fun _ => (flatPhi1Phase_props.2.2.1 hq).1))
    hSwSh h1.1
  have hSwSub : f1IsSheafLocalOpMap flatAnn1 flatAnn2
      (h4LinearBaseOp flatSwapM) (h4LinearBasePhase flatSwapM) :=
    fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
      hSwSh U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1) hU2o hU2c (hU2s.trans fun _ h => h.1) hM
  have hComp2 := h4b2c_sheafLocal_comp hA flatAnn1_open_conic.1 flatAnn1_open_conic.2
    (hS.2.2.2.2.2.2.1.continuousOn.comp flatPhi1Phase_props.1 (fun _ _ => Set.mem_univ _))
    (fun q hq c hc => by
      dsimp only [Function.comp_apply]
      rw [flatPhi1Phase_props.2.1 q hq c hc, hS.2.2.2.2.2.2.2])
    (fun q hq => (hS.2.2.1 q).mpr hq) hComp1 hSwSub
  have hSheaf : f1IsSheafLocalOpMap f1ConicSector flatAnn2 flatPhi2Op flatPhi2Phase := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (fun q => h4LinearBasePhase flatSwapM (flatPhi1Phase (h4LinearBasePhase flatSwapM q))) U2 U1 :=
      fun q hq => by dsimp only; rw [hS.2.2.2.2.1]; exact hM hq
    have hL := hComp2 U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by
        dsimp only [flatPhi2Op]
        simpa [hS.2.2.2.2.1] using (hL.2.2.2.2.1 m P hP).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hSwY : ∀ i : Fin 3, h4LinearBaseOp flatSwapM (f1ZCoordY i) =
      f1ZCoordY (match i with | 0 => 0 | 1 => 2 | 2 => 1) := fun i => by
    funext d y p; dsimp only [h4LinearBaseOp, f1ZCoordY, f1OfDrop, f1DropQ0]
    fin_cases i <;> (split_ifs <;> simp [flatSwapM, dotProduct, Fin.sum_univ_three])
  have hSwP0 : h4LinearBaseOp flatSwapM g1OpP0 = g1OpP0 := by
    funext d y p; dsimp only [h4LinearBaseOp]; rw [hSwInv, hSwT, h4b2_g1OpP0_eq_twoTerm]
    simp only [f1TwoTermSym, Fin.sum_univ_three]
    split_ifs <;> simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  have hSwD0 : h4LinearBaseOp flatSwapM (g1OpDq 0) = g1OpDq 1 := by
    funext d y p; dsimp only [h4LinearBaseOp]; rw [hSwInv, hSwT]
    simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
    split_ifs <;> simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  have hSwD1 : h4LinearBaseOp flatSwapM (g1OpDq 1) = g1OpDq 0 := by
    funext d y p; dsimp only [h4LinearBaseOp]; rw [hSwInv, hSwT]
    simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
    split_ifs <;> simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  refine ⟨hSheaf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i d q hq
    have hq1 : h4LinearBasePhase flatSwapM q ∈ flatAnn1 := (hS.2.2.1 q).mpr hq
    change flatPhi1Op (h4LinearBaseOp flatSwapM (f1ZCoordY i)) d
      (h4LinearBasePhase flatSwapM q).1 (h4LinearBasePhase flatSwapM q).2 = _
    rw [hSwY i, h1.2.1 _ d _ hq1]
    simp only [f1OfDrop, f1DropQ0]
    split_ifs
    · fin_cases i <;>
        (dsimp only [h4LinearBasePhase]; rw [hSwInv, hSwT];
         simp [flatSwapM, flatPhi1Phase, flatPhi2Phase, dotProduct, Fin.sum_univ_three])
    · rfl
    · rfl
  · intro d q hq
    have hq1 : h4LinearBasePhase flatSwapM q ∈ flatAnn1 := (hS.2.2.1 q).mpr hq
    change flatPhi1Op (h4LinearBaseOp flatSwapM g1OpP0) d
      (h4LinearBasePhase flatSwapM q).1 (h4LinearBasePhase flatSwapM q).2 = g1OpP0 d q.1 q.2
    rw [hSwP0, h1.2.2.1 d _ hq1]
    exact congrFun (congrFun (congrFun hSwP0 d) q.1) q.2
  · intro d q hq
    have hq1 : h4LinearBasePhase flatSwapM q ∈ flatAnn1 := (hS.2.2.1 q).mpr hq
    change flatPhi1Op (h4LinearBaseOp flatSwapM (g1OpDq 0)) d
      (h4LinearBasePhase flatSwapM q).1 (h4LinearBasePhase flatSwapM q).2 = g1OpDq 0 d q.1 q.2
    rw [hSwD0, h1.2.2.2.2.1 d _ hq1]
    exact congrFun (congrFun (congrFun hSwD1 d) q.1) q.2
  · intro d q hq
    have hq1 : h4LinearBasePhase flatSwapM q ∈ flatAnn1 := (hS.2.2.1 q).mpr hq
    change flatPhi1Op (h4LinearBaseOp flatSwapM (g1OpDq 1)) d
      (h4LinearBasePhase flatSwapM q).1 (h4LinearBasePhase flatSwapM q).2 = flatPhi2Dq1 d q.1 q.2
    rw [hSwD1, h1.2.2.2.1 d _ hq1]
    dsimp only [flatPhi1Dq0, flatPhi2Dq1, f1TwoTermSym, h4LinearBasePhase]
    rw [hSwInv, hSwT]
    split_ifs <;> simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  · intro V_src V_tgt m P h1o h1c h1s h2o h2c h2s hSub hP d q hq
    set Vs' := h4LinearBasePhase flatSwapM ⁻¹' V_src
    set Vt' := h4LinearBasePhase flatSwapM ⁻¹' V_tgt
    have hVs'o : IsOpen Vs' := h1o.preimage hS.2.2.2.2.2.2.1
    have hVs'c : f1IsConic Vs' := fun w hw c hc => by
      change h4LinearBasePhase flatSwapM (w.1, c • w.2) ∈ V_src
      rw [hS.2.2.2.2.2.2.2]; exact h1c _ hw c hc
    have hVt'o : IsOpen Vt' := h2o.preimage hS.2.2.2.2.2.2.1
    have hVt'c : f1IsConic Vt' := fun w hw c hc => by
      change h4LinearBasePhase flatSwapM (w.1, c • w.2) ∈ V_tgt
      rw [hS.2.2.2.2.2.2.2]; exact h2c _ hw c hc
    have hSwP_ana : f1ZIsAnalytic m Vs' (h4LinearBaseOp flatSwapM P) :=
      ((hSwSh V_src Vs' h1o h1c h1s hVs'o hVs'c (fun w hw => (hSw_conic w).mp (h1s hw))
        (fun _ hw => hw)).2.2.2.2.1 m P hP).1
    have hq' : h4LinearBasePhase flatSwapM q ∈ Vt' := by
      change h4LinearBasePhase flatSwapM (h4LinearBasePhase flatSwapM q) ∈ V_tgt
      rw [hS.1]; exact hq
    have hInv1 := h1.2.2.2.2.2.1 Vs' Vt' m (h4LinearBaseOp flatSwapM P) hVs'o hVs'c
      (fun w hw => (hSw_conic w).mp (h1s hw)) hVt'o hVt'c
      (fun w hw => by
        have := h2s hw; rw [← hS.2.2.1] at this; rwa [hS.1] at this)
      (fun _ hw => hSub hw) hSwP_ana d (h4LinearBasePhase flatSwapM q) hq'
    change flatPhi1Op (h4LinearBaseOp flatSwapM (h4LinearBaseOp flatSwapM
      (flatPhi1Op (h4LinearBaseOp flatSwapM P)))) d
      (h4LinearBasePhase flatSwapM q).1 (h4LinearBasePhase flatSwapM q).2 = P d q.1 q.2
    rw [hS.2.1, hInv1]
    exact congrFun (congrFun (congrFun (hS.2.1 P) d) q.1) q.2
  · intro V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP d q hq
    set Vs' := h4LinearBasePhase flatSwapM ⁻¹' V_src
    set Vt' := h4LinearBasePhase flatSwapM ⁻¹' V_tgt
    have hVs'o : IsOpen Vs' := h1o.preimage hS.2.2.2.2.2.2.1
    have hVs'c : f1IsConic Vs' := fun w hw c hc => by
      change h4LinearBasePhase flatSwapM (w.1, c • w.2) ∈ V_src
      rw [hS.2.2.2.2.2.2.2]; exact h1c _ hw c hc
    have hVt'o : IsOpen Vt' := h2o.preimage hS.2.2.2.2.2.2.1
    have hVt'c : f1IsConic Vt' := fun w hw c hc => by
      change h4LinearBasePhase flatSwapM (w.1, c • w.2) ∈ V_tgt
      rw [hS.2.2.2.2.2.2.2]; exact h2c _ hw c hc
    have hSwP_ana : f1ZIsAnalytic m Vs' (h4LinearBaseOp flatSwapM P) :=
      ((hSwSh V_src Vs' h1o h1c h1s hVs'o hVs'c (fun w hw => (hSw_conic w).mp (h1s hw))
        (fun _ hw => hw)).2.2.2.2.1 m P hP).1
    have hMaps' : Set.MapsTo flatPhi1Phase Vt' Vs' := fun w hw => by
      have h1 := hMaps hw
      rw [← hS.2.2.2.2.1 (h4LinearBasePhase flatSwapM w), hS.1 w] at h1
      exact h1
    have hq' : h4LinearBasePhase flatSwapM q ∈ Vt' := by
      change h4LinearBasePhase flatSwapM (h4LinearBasePhase flatSwapM q) ∈ V_tgt
      rw [hS.1]; exact hq
    have hC1 := h1.2.2.2.2.2.2 Vs' Vt' m (h4LinearBaseOp flatSwapM P) hVs'o hVs'c
      (fun w hw => (hSw_conic w).mp (h1s hw)) hVt'o hVt'c
      (fun w hw => by
        have := h2s hw; rw [← hS.2.2.1] at this; rwa [hS.1] at this)
      hMaps' hSwP_ana d (h4LinearBasePhase flatSwapM q) hq'
    dsimp only [flatPhi2Op]
    rw [hS.2.2.2.2.2.1 (flatPhi1Op (h4LinearBaseOp flatSwapM (f1ZConj P)))]
    rw [← hS.2.2.2.2.2.1 P]
    exact hC1

private lemma flatPhi1Op_flatPhi2Op_comm
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatAnn1 ∩ flatAnn2 →
      Set.MapsTo (fun q => flatPhi2Phase (flatPhi1Phase q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhi1Op (flatPhi2Op P)) (flatPhi2Op (flatPhi1Op P)) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have h2 := flatPhi2Op_spec hA hF1 hF4 hF6
  set A12 : Set F1PhasePt := flatAnn1 ∩ flatAnn2
  have hA12o : IsOpen A12 := flatAnn1_open_conic.1.inter flatAnn2_open_conic.1
  have hA12c : f1IsConic A12 := fun q hq c hc =>
    ⟨flatAnn1_open_conic.2 q hq.1 c hc, flatAnn2_open_conic.2 q hq.2 c hc⟩
  have hne1 : ∀ q ∈ A12, q.1 1 ≠ 0 := fun q hq h => by
    have := hq.1.2.1; rw [h, norm_zero] at this; linarith
  have hne2 : ∀ q ∈ A12, q.1 2 ≠ 0 := fun q hq h => by
    have := hq.2.2.1; rw [h, norm_zero] at this; linarith
  have h1MapsA12 : Set.MapsTo flatPhi1Phase A12 A12 := fun q hq =>
    ⟨flatPhi1Phase_props.2.2.1 hq.1, flatPhi1Phase_props.2.2.2.1 q hq.2 (hne1 q hq)⟩
  have h2MapsA12 : Set.MapsTo flatPhi2Phase A12 A12 := fun q hq =>
    ⟨flatPhi2Phase_props.2.2.2.1 q hq.1 (hne2 q hq), flatPhi2Phase_props.2.2.1 hq.2⟩
  have h12Cont : ContinuousOn (fun q => flatPhi2Phase (flatPhi1Phase q)) A12 :=
    flatPhi2Phase_props.1.comp (flatPhi1Phase_props.1.mono Set.inter_subset_left)
      (fun q hq => (h1MapsA12 hq).2)
  have h12Hom : ∀ q ∈ A12, ∀ c : ℂ, c ≠ 0 →
      flatPhi2Phase (flatPhi1Phase (q.1, c • q.2)) =
        ((flatPhi2Phase (flatPhi1Phase q)).1, c • (flatPhi2Phase (flatPhi1Phase q)).2) :=
    fun q hq c hc => by
      rw [flatPhi1Phase_props.2.1 q hq.1 c hc, flatPhi2Phase_props.2.1 _ (h1MapsA12 hq).2 c hc]
  have h12Invol : ∀ q ∈ A12, flatPhi2Phase (flatPhi1Phase (flatPhi2Phase (flatPhi1Phase q))) = q :=
    fun q hq => by
      have hy1 := hne1 q hq; have hy2 := hne2 q hq
      have hy1' : (flatPhi1Phase q).1 1 ≠ 0 := by simpa [flatPhi1Phase] using hy1
      have hy2' : (flatPhi1Phase q).1 2 ≠ 0 := by simpa [flatPhi1Phase] using hy2
      rw [flatPhi2Phase_props.2.2.2.2.2.1 hy1' hy2', flatPhi1Phase_invol hy1,
        flatPhi2Phase_props.2.2.2.2.1 hy2]
  -- Exact equality on f1ZCoordY i on A12
  have hCommY : ∀ i : Fin 3,
      f1ZEqOn A12 (flatPhi1Op (flatPhi2Op (f1ZCoordY i))) (flatPhi2Op (flatPhi1Op (f1ZCoordY i))) := by
    have hSh1A : f1IsSheafLocalOpMap A12 A12 flatPhi1Op flatPhi1Phase :=
      fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        h1.1 U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1.1) hU2o hU2c (hU2s.trans Set.inter_subset_left) hM
    have hSh2A : f1IsSheafLocalOpMap A12 A12 flatPhi2Op flatPhi2Phase :=
      fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        h2.1 U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1.1) hU2o hU2c (hU2s.trans Set.inter_subset_right) hM
    have hLoc1 := hSh1A A12 A12 hA12o hA12c Set.Subset.rfl hA12o hA12c Set.Subset.rfl h1MapsA12
    have hLoc2 := hSh2A A12 A12 hA12o hA12c Set.Subset.rfl hA12o hA12c Set.Subset.rfl h2MapsA12
    have h1_y2inv : f1ZEqOn A12 (flatPhi1Op (f1OfDrop 0 (f1DropQ0 fun q => (q.1 2)⁻¹)))
        (f1OfDrop 0 (f1DropQ0 fun q => (q.1 2)⁻¹)) :=
      h4b2c_sheafLocal_inv_coord hA hF1 (g := fun y => y 2) 2 hA12o hA12c hA12o hA12c h1MapsA12 hSh1A
        hne2 (fun q _ => (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).analyticAt q.1) hne2
        (fun d q hq => h1.2.1 2 d q hq.1)
    have h2_y1inv : f1ZEqOn A12 (flatPhi2Op (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)))
        (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)) :=
      h4b2c_sheafLocal_inv_coord hA hF1 (g := fun y => y 1) 1 hA12o hA12c hA12o hA12c h2MapsA12 hSh2A
        hne1 (fun q _ => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).analyticAt q.1) hne1
        (fun d q hq => h2.2.1 1 d q hq.2)
    intro i
    fin_cases i
    · have hY0_a := h4b2c_f1ZIsAnalytic_coordY hA hA12o hA12c 0
      have hY1i_a : f1ZIsAnalytic 0 A12 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹)) :=
        h4b2c_f1ZIsAnalytic_coord0 (g := fun y => (y 1)⁻¹) hA12o hA12c fun q hq =>
          ((f1Proj 1).analyticAt q.1).inv (hne1 q hq)
      have hY2i_a : f1ZIsAnalytic 0 A12 (f1OfDrop 0 (f1DropQ0 fun q => (q.1 2)⁻¹)) :=
        h4b2c_f1ZIsAnalytic_coord0 (g := fun y => (y 2)⁻¹) hA12o hA12c fun q hq =>
          ((f1Proj 2).analyticAt q.1).inv (hne2 q hq)
      have hProd2 : f1ZEqOn A12 (flatPhi2Op (f1ZCoordY 0))
          (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 2)⁻¹))) := by
        intro d q hq
        have hcc := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 0)
          hA12o (fun _ _ => trivial) (fun z _ => (f1Proj 0).analyticAt z) (g := fun y => (y 2)⁻¹) d q hq
        rw [h2.2.1 0 d q hq.2]
        refine Eq.trans ?_ hcc.symm
        simp only [f1OfDrop, f1DropQ0, flatPhi2Phase, Matrix.cons_val_zero, div_eq_mul_inv]
      have hProd1 : f1ZEqOn A12 (flatPhi1Op (f1ZCoordY 0))
          (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 1)⁻¹))) := by
        intro d q hq
        have hcc := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 0)
          hA12o (fun _ _ => trivial) (fun z _ => (f1Proj 0).analyticAt z) (g := fun y => (y 1)⁻¹) d q hq
        rw [h1.2.1 0 d q hq.1]
        refine Eq.trans ?_ hcc.symm
        simp only [f1OfDrop, f1DropQ0, flatPhi1Phase, Matrix.cons_val_zero, div_eq_mul_inv]
      have h1_y0 : f1ZEqOn A12 (flatPhi1Op (f1ZCoordY 0))
          (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 1)) := fun deg w hw => by
        rw [h1.2.1 0 deg w hw.1]; rfl
      have h2_y0 : f1ZEqOn A12 (flatPhi2Op (f1ZCoordY 0))
          (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 2)) := fun deg w hw => by
        rw [h2.2.1 0 deg w hw.2]; rfl
      intro d q hq
      have hL : flatPhi1Op (flatPhi2Op (f1ZCoordY 0)) d q.1 q.2 =
          f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 1))
            (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) d q.1 q.2 := by
        rw [hLoc1.1 _ _ hProd2 d q hq, hLoc1.2.2.2.2.2.1 0 0 _ _ hY0_a hY2i_a d q hq]
        exact h4b2c_f1ZProd_congr hA hA12o 0 0 h1_y0 h1_y2inv d q hq
      have hR : flatPhi2Op (flatPhi1Op (f1ZCoordY 0)) d q.1 q.2 =
          f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 2))
            (f1OfDrop 0 (f1DropQ0 fun w => (w.1 1)⁻¹)) d q.1 q.2 := by
        rw [hLoc2.1 _ _ hProd1 d q hq, hLoc2.2.2.2.2.2.1 0 0 _ _ hY0_a hY1i_a d q hq]
        exact h4b2c_f1ZProd_congr hA hA12o 0 0 h2_y0 h2_y1inv d q hq
      have hL2 := h4b2_f1ZProd_coord_coord hA12o (U_Y := {y | y 1 ≠ 0}) (f := fun y : F1Coord => y 0 / y 1)
        (fun w hw => hne1 w hw)
        (fun y hy => ((f1Proj 0).analyticAt y).div ((f1Proj 1).analyticAt y) hy) (g := fun y => (y 2)⁻¹) d q hq
      have hR2 := h4b2_f1ZProd_coord_coord hA12o (U_Y := {y | y 2 ≠ 0}) (f := fun y : F1Coord => y 0 / y 2)
        (fun w hw => hne2 w hw)
        (fun y hy => ((f1Proj 0).analyticAt y).div ((f1Proj 2).analyticAt y) hy) (g := fun y => (y 1)⁻¹) d q hq
      change flatPhi1Op (flatPhi2Op (f1ZCoordY 0)) d q.1 q.2 = flatPhi2Op (flatPhi1Op (f1ZCoordY 0)) d q.1 q.2
      rw [hL, hL2, hR, hR2]
      simp only [f1OfDrop, f1DropQ0]
      split_ifs <;> ring
    · have h2_y1 : f1ZEqOn A12 (flatPhi2Op (f1ZCoordY 1)) (f1ZCoordY 1) := fun deg w hw => by
        rw [h2.2.1 1 deg w hw.2]; rfl
      have h1_y1 : f1ZEqOn A12 (flatPhi1Op (f1ZCoordY 1)) (f1OfDrop 0 (f1DropQ0 fun w => (w.1 1)⁻¹)) :=
        fun deg w hw => by rw [h1.2.1 1 deg w hw.1]; rfl
      intro d q hq
      change flatPhi1Op (flatPhi2Op (f1ZCoordY 1)) d q.1 q.2 = flatPhi2Op (flatPhi1Op (f1ZCoordY 1)) d q.1 q.2
      rw [hLoc1.1 _ _ h2_y1 d q hq, h1_y1 d q hq, hLoc2.1 _ _ h1_y1 d q hq, h2_y1inv d q hq]
    · have h2_y2 : f1ZEqOn A12 (flatPhi2Op (f1ZCoordY 2)) (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) :=
        fun deg w hw => by rw [h2.2.1 2 deg w hw.2]; rfl
      have h1_y2 : f1ZEqOn A12 (flatPhi1Op (f1ZCoordY 2)) (f1ZCoordY 2) := fun deg w hw => by
        rw [h1.2.1 2 deg w hw.1]; rfl
      intro d q hq
      change flatPhi1Op (flatPhi2Op (f1ZCoordY 2)) d q.1 q.2 = flatPhi2Op (flatPhi1Op (f1ZCoordY 2)) d q.1 q.2
      rw [hLoc1.1 _ _ h2_y2 d q hq, h1_y2inv d q hq, hLoc2.1 _ _ h1_y2 d q hq, h2_y2 d q hq]
  -- Lift from f1ZCoordY i to arbitrary analytic P
  intro V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
  set V_img : Set F1PhasePt := A12 ∩ (fun q => flatPhi2Phase (flatPhi1Phase q)) ⁻¹' V_tgt
  have hImgo : IsOpen V_img := h12Cont.isOpen_inter_preimage hA12o h2o
  have hImgc : f1IsConic V_img := fun q hq c hc =>
    ⟨hA12c q hq.1 c hc, by
      change flatPhi2Phase (flatPhi1Phase (q.1, c • q.2)) ∈ V_tgt
      rw [h12Hom q hq.1 c hc]; exact h2c _ hq.2 c hc⟩
  have hImg_sub_src : V_img ⊆ V_src := fun q hq => by
    have h1 := hMaps hq.2; dsimp only at h1; rwa [h12Invol q hq.1] at h1
  have hMaps_t2i : Set.MapsTo (fun q => flatPhi2Phase (flatPhi1Phase q)) V_tgt V_img := fun q hq =>
    ⟨h2MapsA12 (h1MapsA12 (h2s hq)), by
      change flatPhi2Phase (flatPhi1Phase (flatPhi2Phase (flatPhi1Phase q))) ∈ V_tgt
      rw [h12Invol q (h2s hq)]; exact hq⟩
  have hSh12 : f1IsSheafLocalOpMap f1ConicSector A12 (fun Q => flatPhi1Op (flatPhi2Op Q))
      (fun q => flatPhi2Phase (flatPhi1Phase q)) :=
    h4b2c_sheafLocal_comp hA flatAnn2_open_conic.1 flatAnn2_open_conic.2
      flatPhi2Phase_props.1 flatPhi2Phase_props.2.1 (fun _ hq => (h1MapsA12 hq).2) h2.1
      (fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        h1.1 U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1) hU2o hU2c (hU2s.trans Set.inter_subset_left) hM)
  have hSh21 : f1IsSheafLocalOpMap f1ConicSector A12 (fun Q => flatPhi2Op (flatPhi1Op Q))
      (fun q => flatPhi1Phase (flatPhi2Phase q)) :=
    h4b2c_sheafLocal_comp hA flatAnn1_open_conic.1 flatAnn1_open_conic.2
      flatPhi1Phase_props.1 flatPhi1Phase_props.2.1 (fun _ hq => (h2MapsA12 hq).1) h1.1
      (fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        h2.1 U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1) hU2o hU2c (hU2s.trans Set.inter_subset_right) hM)
  have hSh21' : f1IsSheafLocalOpMap V_img V_tgt (fun Q => flatPhi2Op (flatPhi1Op Q))
      (fun q => flatPhi2Phase (flatPhi1Phase q)) := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (fun q => flatPhi1Phase (flatPhi2Phase q)) U2 U1 := fun q hq => by
      dsimp only; rw [flatPhi2Phase_props.2.2.2.2.2.1 (hne1 q (h2s (hU2s hq))) (hne2 q (h2s (hU2s hq)))]
      exact hM hq
    have hL := hSh21 U1 U2 hU1o hU1c (hU1s.trans (Set.inter_subset_left.trans fun _ h => h.1.1))
      hU2o hU2c (hU2s.trans h2s) hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by
        simpa [flatPhi2Phase_props.2.2.2.2.2.1 (hne1 q (h2s (hU2s hq))) (hne2 q (h2s (hU2s hq)))]
          using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hSh12_back : f1IsSheafLocalOpMap V_tgt V_img (fun Q => flatPhi1Op (flatPhi2Op Q))
      (fun q => flatPhi2Phase (flatPhi1Phase q)) :=
    fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
      hSh12 U1 U2 hU1o hU1c (hU1s.trans (h2s.trans fun _ h => h.1.1))
        hU2o hU2c (hU2s.trans Set.inter_subset_left) hM
  have hComp := h4b2c_sheafLocal_comp hA h2o h2c (h12Cont.mono h2s) (fun q hq c hc => h12Hom q (h2s hq) c hc)
    (fun _ hq => hq.2) hSh21' hSh12_back
  have hCompId : f1IsSheafLocalOpMap V_img V_img
      (fun Q => flatPhi1Op (flatPhi2Op (flatPhi2Op (flatPhi1Op Q)))) id := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (fun q => flatPhi2Phase (flatPhi1Phase (flatPhi2Phase (flatPhi1Phase q)))) U2 U1 :=
      fun q hq => by dsimp only; rw [h12Invol q (hU2s hq).1]; exact hM hq
    have hL := hComp U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by simpa [h12Invol q (hU2s hq).1] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  -- For any analytic Q on W ⊆ A12, flatPhi1Op (flatPhi2Op (flatPhi2Op (flatPhi1Op Q))) = Q
  have hCancel12 : ∀ (W : Set F1PhasePt) (m' : ℤ) (Q : F1ZSym),
      IsOpen W → f1IsConic W → W ⊆ A12 → f1ZIsAnalytic m' W Q →
      f1ZEqOn W (flatPhi1Op (flatPhi2Op (flatPhi2Op (flatPhi1Op Q)))) Q := by
    intro W m' Q hWo hWc hWs hQ
    set W1 : Set F1PhasePt := A12 ∩ flatPhi1Phase ⁻¹' W
    have hW1o : IsOpen W1 := (flatPhi1Phase_props.1.mono Set.inter_subset_left).isOpen_inter_preimage hA12o hWo
    have hW1c : f1IsConic W1 := fun q hq c hc =>
      ⟨hA12c q hq.1 c hc, by
        change flatPhi1Phase (q.1, c • q.2) ∈ W
        rw [flatPhi1Phase_props.2.1 q hq.1.1 c hc]; exact hWc _ hq.2 c hc⟩
    have hMapsW : Set.MapsTo flatPhi1Phase W W1 := fun q hq =>
      ⟨h1MapsA12 (hWs hq), by
        change flatPhi1Phase (flatPhi1Phase q) ∈ W; rw [flatPhi1Phase_invol (hne1 q (hWs hq))]; exact hq⟩
    have hF1Q_ana : f1ZIsAnalytic m' W1 (flatPhi1Op Q) :=
      ((h1.1 W W1 hWo hWc (hWs.trans fun _ h => h.1.1) hW1o hW1c (Set.inter_subset_left.trans Set.inter_subset_left)
        (fun _ hq => hq.2)).2.2.2.2.1 m' Q hQ).1
    have hInv2 : f1ZEqOn W1 (flatPhi2Op (flatPhi2Op (flatPhi1Op Q))) (flatPhi1Op Q) :=
      h2.2.2.2.2.2.1 W1 W1 m' (flatPhi1Op Q) hW1o hW1c (Set.inter_subset_left.trans fun _ h => h.1.1)
        hW1o hW1c (Set.inter_subset_left.trans Set.inter_subset_right) Set.Subset.rfl hF1Q_ana
    have hLoc1 := h1.1 W1 W hW1o hW1c (Set.inter_subset_left.trans fun _ h => h.1.1)
      hWo hWc (hWs.trans Set.inter_subset_left) hMapsW
    have hInv1 := h1.2.2.2.2.2.1 W W m' Q hWo hWc (hWs.trans fun _ h => h.1.1)
      hWo hWc (hWs.trans Set.inter_subset_left) Set.Subset.rfl hQ
    intro d q hq
    exact (hLoc1.1 _ _ hInv2 d q hq).trans (hInv1 d q hq)
  -- Symmetrically flatPhi2Op (flatPhi1Op (flatPhi1Op (flatPhi2Op Q))) = Q
  have hCancel21 : ∀ (W : Set F1PhasePt) (m' : ℤ) (Q : F1ZSym),
      IsOpen W → f1IsConic W → W ⊆ A12 → f1ZIsAnalytic m' W Q →
      f1ZEqOn W (flatPhi2Op (flatPhi1Op (flatPhi1Op (flatPhi2Op Q)))) Q := by
    intro W m' Q hWo hWc hWs hQ
    set W2 : Set F1PhasePt := A12 ∩ flatPhi2Phase ⁻¹' W
    have hW2o : IsOpen W2 := (flatPhi2Phase_props.1.mono Set.inter_subset_right).isOpen_inter_preimage hA12o hWo
    have hW2c : f1IsConic W2 := fun q hq c hc =>
      ⟨hA12c q hq.1 c hc, by
        change flatPhi2Phase (q.1, c • q.2) ∈ W
        rw [flatPhi2Phase_props.2.1 q hq.1.2 c hc]; exact hWc _ hq.2 c hc⟩
    have hMapsW : Set.MapsTo flatPhi2Phase W W2 := fun q hq =>
      ⟨h2MapsA12 (hWs hq), by
        change flatPhi2Phase (flatPhi2Phase q) ∈ W
        rw [flatPhi2Phase_props.2.2.2.2.1 (hne2 q (hWs hq))]; exact hq⟩
    have hF2Q_ana : f1ZIsAnalytic m' W2 (flatPhi2Op Q) :=
      ((h2.1 W W2 hWo hWc (hWs.trans fun _ h => h.1.1) hW2o hW2c (Set.inter_subset_left.trans Set.inter_subset_right)
        (fun _ hq => hq.2)).2.2.2.2.1 m' Q hQ).1
    have hInv1 : f1ZEqOn W2 (flatPhi1Op (flatPhi1Op (flatPhi2Op Q))) (flatPhi2Op Q) :=
      h1.2.2.2.2.2.1 W2 W2 m' (flatPhi2Op Q) hW2o hW2c (Set.inter_subset_left.trans fun _ h => h.1.1)
        hW2o hW2c (Set.inter_subset_left.trans Set.inter_subset_left) Set.Subset.rfl hF2Q_ana
    have hLoc2 := h2.1 W2 W hW2o hW2c (Set.inter_subset_left.trans fun _ h => h.1.1)
      hWo hWc (hWs.trans Set.inter_subset_right) hMapsW
    have hInv2 := h2.2.2.2.2.2.1 W W m' Q hWo hWc (hWs.trans fun _ h => h.1.1)
      hWo hWc (hWs.trans Set.inter_subset_right) Set.Subset.rfl hQ
    intro d q hq
    exact (hLoc2.1 _ _ hInv1 d q hq).trans (hInv2 d q hq)
  -- Check flatPhi1Op (flatPhi2Op (flatPhi2Op (flatPhi1Op P))) = P on V_img
  have hStep : f1ZEqOn V_img (flatPhi1Op (flatPhi2Op (flatPhi2Op (flatPhi1Op P)))) P :=
    hCancel12 V_img m P hImgo hImgc Set.inter_subset_left
      (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)
  -- Now actually prove flatPhi1Op ∘ flatPhi2Op ∘ flatPhi1Op ∘ flatPhi2Op = id on V_img!
  have hSh12_img : f1IsSheafLocalOpMap V_img V_tgt (fun Q => flatPhi1Op (flatPhi2Op Q))
      (fun q => flatPhi2Phase (flatPhi1Phase q)) :=
    fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
      hSh12 U1 U2 hU1o hU1c (hU1s.trans (Set.inter_subset_left.trans fun _ h => h.1.1))
        hU2o hU2c (hU2s.trans h2s) hM
  have hComp1212 := h4b2c_sheafLocal_comp hA h2o h2c (h12Cont.mono h2s)
    (fun q hq c hc => h12Hom q (h2s hq) c hc) (fun _ hq => hq.2) hSh12_img hSh12_back
  have hComp1212Id : f1IsSheafLocalOpMap V_img V_img
      (fun Q => flatPhi1Op (flatPhi2Op (flatPhi1Op (flatPhi2Op Q)))) id := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (fun q => flatPhi2Phase (flatPhi1Phase (flatPhi2Phase (flatPhi1Phase q)))) U2 U1 :=
      fun q hq => by dsimp only; rw [h12Invol q (hU2s hq).1]; exact hM hq
    have hL := hComp1212 U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by simpa [h12Invol q (hU2s hq).1] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hFix1212 : f1ZEqOn V_img (flatPhi1Op (flatPhi2Op (flatPhi1Op (flatPhi2Op P)))) P := by
    refine h4b2c_sheafLocal_id_of_fix_Y hA hImgo hImgc (Set.inter_subset_left.trans fun _ h => h.1.1)
      hComp1212Id (fun i => ?_) (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)
    have hLocBack := hSh12_back V_tgt V_img h2o h2c Set.Subset.rfl hImgo hImgc Set.Subset.rfl (fun _ hq => hq.2)
    have hC12 := hCancel12 V_img 0 (f1ZCoordY i) hImgo hImgc Set.inter_subset_left
      (h4b2c_f1ZIsAnalytic_coordY hA hImgo hImgc i)
    intro d q hq
    exact (hLocBack.1 _ _ (fun deg w hw => hCommY i deg w (h2s hw)) d q hq).trans (hC12 d q hq)
  -- Apply flatPhi2Op ∘ flatPhi1Op to hFix1212 using hCancel21!
  have h12P_ana : f1ZIsAnalytic m V_tgt (flatPhi1Op (flatPhi2Op P)) :=
    ((hSh12_img V_img V_tgt hImgo hImgc Set.Subset.rfl h2o h2c Set.Subset.rfl hMaps_t2i).2.2.2.2.1 m P
      (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)).1
  have hLoc21 := hSh21' V_img V_tgt hImgo hImgc Set.Subset.rfl h2o h2c Set.Subset.rfl hMaps_t2i
  have hC21 := hCancel21 V_tgt m (flatPhi1Op (flatPhi2Op P)) h2o h2c h2s h12P_ana
  intro d q hq
  exact (hC21 d q hq).symm.trans (hLoc21.1 _ _ hFix1212 d q hq)


/-! ### Section 5: Global `flatPhiOp` Laws and Proof of `T_h_4b2c1` -/

private def flatPhiY (σ τ : P1P1Chart) (y : P9Pt) : P9Pt :=
  (if σ.2 = τ.2 then id else flatPhi2) ((if σ.1 = τ.1 then id else flatPhi1) y)

private def flatCY (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)

private def flatPhiPhase (σ τ : P1P1Chart) : F1PhasePt → F1PhasePt :=
  f1ContactSymplect (flatPhiY σ τ) (flatCY σ τ)

private def flatPhaseDom (σ τ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector |
    (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
    (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}


private lemma flatPhiPhase_eq (σ τ : P1P1Chart) {q : F1PhasePt} (hq : q ∈ flatPhaseDom σ τ) :
    flatPhiPhase σ τ q =
      (if σ.2 = τ.2 then id else flatPhi2Phase) ((if σ.1 = τ.1 then id else flatPhi1Phase) q) := by
  have hp0 : q.2 0 ≠ 0 := hq.1
  by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2
  · ext i <;> fin_cases i <;>
      simp [flatPhiPhase, f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, flatPhiY, flatCY, h1, h2] <;>
      field_simp [hp0]
  · have hy2 : q.1 2 ≠ 0 := by
      rcases hq.2.2 with heq | hlt
      · exact (h2 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    have hPhi : flatPhiY σ τ = flatPhi2 := funext fun y => by simp [flatPhiY, h1, h2]
    have hC : flatCY σ τ = fun y => (y 4)⁻¹ := funext fun y => by simp [flatCY, h1, h2]
    dsimp only [flatPhiPhase]; rw [hPhi, hC]
    simpa [h1, h2] using flatPhi2Phase_eq_symplect hp0 hy2
  · have hy1 : q.1 1 ≠ 0 := by
      rcases hq.2.1 with heq | hlt
      · exact (h1 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    have hPhi : flatPhiY σ τ = flatPhi1 := funext fun y => by simp [flatPhiY, h1, h2]
    have hC : flatCY σ τ = fun y => (y 1)⁻¹ := funext fun y => by simp [flatCY, h1, h2]
    dsimp only [flatPhiPhase]; rw [hPhi, hC]
    simpa [h1, h2] using flatPhi1Phase_eq_symplect hp0 hy1
  · have hy1 : q.1 1 ≠ 0 := by
      rcases hq.2.1 with heq | hlt
      · exact (h1 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    have hy2 : q.1 2 ≠ 0 := by
      rcases hq.2.2 with heq | hlt
      · exact (h2 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    ext i <;> fin_cases i <;>
      simp [flatPhiPhase, f1ContactSymplect, f1ContactToPhase, f1PhaseToContact,
        flatPhiY, flatCY, flatPhi1, flatPhi2, flatPhi1Phase, flatPhi2Phase, h1, h2] <;>
      field_simp [hp0, hy1, hy2]

private lemma flatPhaseDom_open_conic (σ τ : P1P1Chart) :
    IsOpen (flatPhaseDom σ τ) ∧ f1IsConic (flatPhaseDom σ τ) := by
  have h1 : IsOpen {q : F1PhasePt | σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)} := by
    by_cases h : σ.1 = τ.1
    · simp [h]
    · simp only [h, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm continuous_const)
  have h2 : IsOpen {q : F1PhasePt | σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2)} := by
    by_cases h : σ.2 = τ.2
    · simp [h]
    · simp only [h, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm continuous_const)
  refine ⟨flatConicSector_open_conic.1.inter (h1.inter h2),
    fun q hq c hc => ⟨mul_ne_zero hc hq.1, hq.2⟩⟩

private lemma flatPhiOp_sheafLocal
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) (σ τ : P1P1Chart) :
    f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ) (flatPhiOp σ τ) (flatPhiPhase σ τ) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have h2 := flatPhi2Op_spec hA hF1 hF4 hF6
  have hCongr : ∀ {φ : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt},
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ) φ Φ1 →
      (∀ q ∈ flatPhaseDom σ τ, Φ1 q = Φ2 q) →
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ) φ Φ2 := by
    intro φ Φ1 Φ2 hφ hEq U1 U2 h1o h1c h1s h2o h2c h2s hM
    have hM' : Set.MapsTo Φ1 U2 U1 := fun q hq => by rw [hEq q (h2s hq)]; exact hM hq
    have hL := hφ U1 U2 h1o h1c h1s h2o h2c h2s hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by simpa [hEq q (h2s hq)] using (hL.2.2.2.2.1 m P hP).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2
  · refine hCongr (Φ1 := id) ?_ (fun q hq => by rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2])
    intro U1 U2 h1o h1c _ h2o h2c _ hM
    have hU21 : U2 ⊆ U1 := fun q hq => hM hq
    refine ⟨fun P Q hPQ d q hq => by simp [flatPhiOp, hs1, hs2, hPQ d q (hU21 hq)],
      fun d q _ => by simp [flatPhiOp, hs1, hs2],
      fun P Q d q _ => by simp [flatPhiOp, hs1, hs2],
      fun c P d q _ => by simp [flatPhiOp, hs1, hs2],
      fun m P hP => ⟨by simpa [flatPhiOp, hs1, hs2] using h4b2c_f1ZIsAnalytic_mono_set hA h2o h2c hU21 hP,
        fun q _ => by simp [flatPhiOp, hs1, hs2, f1Principal]⟩,
      fun m n P Q _ _ d q _ => by simp [flatPhiOp, hs1, hs2],
      fun m P _ d q _ => by simp [flatPhiOp, hs1, hs2]⟩
  · refine hCongr (Φ1 := flatPhi2Phase) ?_
      (fun q hq => by rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2])
    have hsub : flatPhaseDom σ τ ⊆ flatAnn2 := fun q hq => ⟨hq.1, hq.2.2.resolve_left hs2⟩
    have hOp : flatPhiOp σ τ = flatPhi2Op := funext fun P => by simp [flatPhiOp, hs1, hs2]
    rw [hOp]
    intro U1 U2 h1o h1c h1s h2o h2c h2s hM
    exact h2.1 U1 U2 h1o h1c h1s h2o h2c (h2s.trans hsub) hM
  · refine hCongr (Φ1 := flatPhi1Phase) ?_
      (fun q hq => by rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2])
    have hsub : flatPhaseDom σ τ ⊆ flatAnn1 := fun q hq => ⟨hq.1, hq.2.1.resolve_left hs1⟩
    have hOp : flatPhiOp σ τ = flatPhi1Op := funext fun P => by simp [flatPhiOp, hs1, hs2]
    rw [hOp]
    intro U1 U2 h1o h1c h1s h2o h2c h2s hM
    exact h1.1 U1 U2 h1o h1c h1s h2o h2c (h2s.trans hsub) hM
  · refine hCongr (Φ1 := fun q => flatPhi2Phase (flatPhi1Phase q)) ?_
      (fun q hq => by rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2])
    have hsub1 : flatPhaseDom σ τ ⊆ flatAnn1 := fun q hq => ⟨hq.1, hq.2.1.resolve_left hs1⟩
    have hsub2 : flatPhaseDom σ τ ⊆ flatAnn2 := fun q hq => ⟨hq.1, hq.2.2.resolve_left hs2⟩
    have hOp : flatPhiOp σ τ = fun P => flatPhi1Op (flatPhi2Op P) := funext fun P => by simp [flatPhiOp, hs1, hs2]
    rw [hOp]
    exact h4b2c_sheafLocal_comp hA flatAnn2_open_conic.1 flatAnn2_open_conic.2
      flatPhi2Phase_props.1 flatPhi2Phase_props.2.1
      (fun q hq => flatPhi1Phase_props.2.2.2.1 q (hsub2 hq) (by
        intro h; have := (hsub1 hq).2.1; rw [h, norm_zero] at this; linarith))
      h2.1
      (fun U1 U2 h1o h1c h1s h2o h2c h2s hM =>
        h1.1 U1 U2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans hsub1) hM)

private lemma flatPhiOp_cocycle_bool
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (a1 a2 b1 b2 : Bool)
    (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym)
    (h1o : IsOpen V_src) (h1c : f1IsConic V_src) (h1s : V_src ⊆ f1ConicSector)
    (h2o : IsOpen V_tgt) (h2c : f1IsConic V_tgt)
    (hV_a1 : V_tgt ⊆ if a1 then flatAnn1 else f1ConicSector)
    (hV_a2 : V_tgt ⊆ if a2 then flatAnn2 else f1ConicSector)
    (hMaps1 : ∀ q ∈ V_tgt,
      (if a2 then flatPhi2Phase else id) ((if a1 then flatPhi1Phase else id) q) ∈
        (if b1 then flatAnn1 else f1ConicSector) ∩ (if b2 then flatAnn2 else f1ConicSector))
    (hMaps2 : ∀ q ∈ V_tgt,
      (if xor a2 b2 then flatPhi2Phase else id) ((if xor a1 b1 then flatPhi1Phase else id) q) ∈ V_src)
    (hP : f1ZIsAnalytic m V_src P) :
    f1ZEqOn V_tgt
      ((if a1 then flatPhi1Op else id) ((if a2 then flatPhi2Op else id)
        ((if b1 then flatPhi1Op else id) ((if b2 then flatPhi2Op else id) P))))
      ((if xor a1 b1 then flatPhi1Op else id) ((if xor a2 b2 then flatPhi2Op else id) P)) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have h2 := flatPhi2Op_spec hA hF1 hF4 hF6
  have hComm12 := flatPhi1Op_flatPhi2Op_comm hA hF1 hF4 hF6
  let F1 : Bool → F1ZSym → F1ZSym := fun b => if b then flatPhi1Op else id
  let F2 : Bool → F1ZSym → F1ZSym := fun b => if b then flatPhi2Op else id
  let p1 : Bool → F1PhasePt → F1PhasePt := fun b => if b then flatPhi1Phase else id
  let p2 : Bool → F1PhasePt → F1PhasePt := fun b => if b then flatPhi2Phase else id
  let dom1 : Bool → Set F1PhasePt := fun b => if b then flatAnn1 else f1ConicSector
  let dom2 : Bool → Set F1PhasePt := fun b => if b then flatAnn2 else f1ConicSector
  have hdom1_oc : ∀ b, IsOpen (dom1 b) ∧ f1IsConic (dom1 b) := fun b => by
    cases b; exact flatConicSector_open_conic; exact flatAnn1_open_conic
  have hdom2_oc : ∀ b, IsOpen (dom2 b) ∧ f1IsConic (dom2 b) := fun b => by
    cases b; exact flatConicSector_open_conic; exact flatAnn2_open_conic
  have hdom1_sub : ∀ b, dom1 b ⊆ f1ConicSector := fun b q hq => by
    cases b; exact hq; exact hq.1
  have hdom2_sub : ∀ b, dom2 b ⊆ f1ConicSector := fun b q hq => by
    cases b; exact hq; exact hq.1
  have hF1_sh : ∀ b, f1IsSheafLocalOpMap f1ConicSector (dom1 b) (F1 b) (p1 b) := fun b => by
    cases b
    · intro U1 U2 hU1o hU1c _ hU2o hU2c _ hM
      exact ⟨fun P1 P2 hEq d q hq => hEq d q (hM hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun m' Q hQ => ⟨h4b2c_f1ZIsAnalytic_mono_set hA hU2o hU2c hM hQ, fun _ _ => rfl⟩,
        fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    · exact h1.1
  have hF2_sh : ∀ b, f1IsSheafLocalOpMap f1ConicSector (dom2 b) (F2 b) (p2 b) := fun b => by
    cases b
    · intro U1 U2 hU1o hU1c _ hU2o hU2c _ hM
      exact ⟨fun P1 P2 hEq d q hq => hEq d q (hM hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun m' Q hQ => ⟨h4b2c_f1ZIsAnalytic_mono_set hA hU2o hU2c hM hQ, fun _ _ => rfl⟩,
        fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    · exact h2.1
  have hp1_cont : ∀ b, ContinuousOn (p1 b) (dom1 b) := fun b => by
    cases b; exact continuousOn_id; exact flatPhi1Phase_props.1
  have hp1_hom : ∀ b, ∀ q ∈ dom1 b, ∀ c : ℂ, c ≠ 0 →
      p1 b (q.1, c • q.2) = ((p1 b q).1, c • (p1 b q).2) := fun b q hq c hc => by
    cases b; rfl; exact flatPhi1Phase_props.2.1 q hq c hc
  have hp1_maps : ∀ b, Set.MapsTo (p1 b) (dom1 b) (dom1 b) := fun b q hq => by
    cases b; exact hq; exact flatPhi1Phase_props.2.2.1 hq
  have hp1_inv : ∀ b q, q ∈ dom1 b → p1 b (p1 b q) = q := fun b q hq => by
    cases b; rfl
    exact flatPhi1Phase_invol (by intro h; have := hq.2.1; rw [h, norm_zero] at this; linarith)
  have hp2_cont : ∀ b, ContinuousOn (p2 b) (dom2 b) := fun b => by
    cases b; exact continuousOn_id; exact flatPhi2Phase_props.1
  have hp2_hom : ∀ b, ∀ q ∈ dom2 b, ∀ c : ℂ, c ≠ 0 →
      p2 b (q.1, c • q.2) = ((p2 b q).1, c • (p2 b q).2) := fun b q hq c hc => by
    cases b; rfl; exact flatPhi2Phase_props.2.1 q hq c hc
  have hp2_maps : ∀ b, Set.MapsTo (p2 b) (dom2 b) (dom2 b) := fun b q hq => by
    cases b; exact hq; exact flatPhi2Phase_props.2.2.1 hq
  have hp2_inv : ∀ b q, q ∈ dom2 b → p2 b (p2 b q) = q := fun b q hq => by
    cases b; rfl
    exact flatPhi2Phase_props.2.2.2.2.1 (by intro h; have := hq.2.1; rw [h, norm_zero] at this; linarith)
  have hp1_pres_dom2 : ∀ a b q, q ∈ dom1 a → p1 a q ∈ dom2 b → q ∈ dom2 b := fun a b q hq1 hq2 => by
    cases a
    · exact hq2
    · cases b
      · exact hq1.1
      · have hy1 : q.1 1 ≠ 0 := by intro h; have := hq1.2.1; rw [h, norm_zero] at this; linarith
        have := flatPhi1Phase_props.2.2.2.1 (flatPhi1Phase q) hq2 (by simp [flatPhi1Phase, hy1])
        rwa [flatPhi1Phase_invol hy1] at this
  have hp2_pres_dom1 : ∀ a b q, q ∈ dom2 a → p2 a q ∈ dom1 b → q ∈ dom1 b := fun a b q hq2 hq1 => by
    cases a
    · exact hq1
    · cases b
      · exact hq2.1
      · have hy2 : q.1 2 ≠ 0 := by intro h; have := hq2.2.1; rw [h, norm_zero] at this; linarith
        have := flatPhi2Phase_props.2.2.2.1 (flatPhi2Phase q) hq1 (by simp [flatPhi2Phase, hy2])
        rwa [flatPhi2Phase_props.2.2.2.2.1 hy2] at this
  have hp12_comm : ∀ a b q, q ∈ dom1 a → q ∈ dom2 b → p1 a (p2 b q) = p2 b (p1 a q) := fun a b q hq1 hq2 => by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · have hy1 : q.1 1 ≠ 0 := by intro h; have := hq1.2.1; rw [h, norm_zero] at this; linarith
      have hy2 : q.1 2 ≠ 0 := by intro h; have := hq2.2.1; rw [h, norm_zero] at this; linarith
      exact flatPhi2Phase_props.2.2.2.2.2.1 hy1 hy2
  -- Pull back V_tgt through the involutions p1 a1, p1 b1, p2 a2
  set W1 : Set F1PhasePt := dom1 a1 ∩ p1 a1 ⁻¹' V_tgt
  have hW1o : IsOpen W1 := (hp1_cont a1).isOpen_inter_preimage (hdom1_oc a1).1 h2o
  have hW1c : f1IsConic W1 := fun q hq c hc => ⟨(hdom1_oc a1).2 q hq.1 c hc, by
    change p1 a1 (q.1, c • q.2) ∈ V_tgt; rw [hp1_hom a1 q hq.1 c hc]; exact h2c _ hq.2 c hc⟩
  have hMaps_V_W1 : Set.MapsTo (p1 a1) V_tgt W1 := fun q hq =>
    ⟨hp1_maps a1 (hV_a1 hq), by change p1 a1 (p1 a1 q) ∈ V_tgt; rw [hp1_inv a1 q (hV_a1 hq)]; exact hq⟩
  have hW1_D2 : W1 ⊆ dom2 a2 := fun q hq => hp1_pres_dom2 a1 a2 q hq.1 (hV_a2 hq.2)
  have hW1_Db1 : W1 ⊆ dom1 b1 := fun q hq => by
    have htu := (hMaps1 (p1 a1 q) hq.2).1
    change p2 a2 (p1 a1 (p1 a1 q)) ∈ dom1 b1 at htu
    rw [hp1_inv a1 q hq.1] at htu
    exact hp2_pres_dom1 a2 b1 q (hW1_D2 hq) htu
  set W3 : Set F1PhasePt := dom1 b1 ∩ p1 b1 ⁻¹' W1
  have hW3o : IsOpen W3 := (hp1_cont b1).isOpen_inter_preimage (hdom1_oc b1).1 hW1o
  have hW3c : f1IsConic W3 := fun q hq c hc => ⟨(hdom1_oc b1).2 q hq.1 c hc, by
    change p1 b1 (q.1, c • q.2) ∈ W1; rw [hp1_hom b1 q hq.1 c hc]; exact hW1c _ hq.2 c hc⟩
  have hMaps_W1_W3 : Set.MapsTo (p1 b1) W1 W3 := fun q hq =>
    ⟨hp1_maps b1 (hW1_Db1 hq), by change p1 b1 (p1 b1 q) ∈ W1; rw [hp1_inv b1 q (hW1_Db1 hq)]; exact hq⟩
  have hW3_D2 : W3 ⊆ dom2 a2 := fun q hq => hp1_pres_dom2 b1 a2 q hq.1 (hW1_D2 hq.2)
  set W4 : Set F1PhasePt := dom2 a2 ∩ p2 a2 ⁻¹' W3
  have hW4o : IsOpen W4 := (hp2_cont a2).isOpen_inter_preimage (hdom2_oc a2).1 hW3o
  have hW4c : f1IsConic W4 := fun q hq c hc => ⟨(hdom2_oc a2).2 q hq.1 c hc, by
    change p2 a2 (q.1, c • q.2) ∈ W3; rw [hp2_hom a2 q hq.1 c hc]; exact hW3c _ hq.2 c hc⟩
  have hMaps_W3_W4 : Set.MapsTo (p2 a2) W3 W4 := fun q hq =>
    ⟨hp2_maps a2 (hW3_D2 hq), by change p2 a2 (p2 a2 q) ∈ W3; rw [hp2_inv a2 q (hW3_D2 hq)]; exact hq⟩
  have hW4_Db1 : W4 ⊆ dom1 b1 := fun q hq => hp2_pres_dom1 a2 b1 q hq.1 hq.2.1
  have hW4_Db2 : W4 ⊆ dom2 b2 := fun q hq => by
    have hqW1 : p1 b1 (p2 a2 q) ∈ W1 := hq.2.2
    have htu := (hMaps1 (p1 a1 (p1 b1 (p2 a2 q))) hqW1.2).2
    change p2 a2 (p1 a1 (p1 a1 (p1 b1 (p2 a2 q)))) ∈ dom2 b2 at htu
    rw [hp1_inv a1 _ hqW1.1, hp12_comm b1 a2 q (hW4_Db1 hq) hq.1] at htu
    have hq1_D2 : p1 b1 q ∈ dom2 a2 := by
      cases b1
      · exact hq.1
      · cases a2
        · exact (hp1_maps true (hW4_Db1 hq)).1
        · exact flatPhi1Phase_props.2.2.2.1 q hq.1 (by
            intro h; have := (hW4_Db1 hq).2.1; rw [h, norm_zero] at this; linarith)
    rw [hp2_inv a2 _ hq1_D2] at htu
    exact hp1_pres_dom2 b1 b2 q (hW4_Db1 hq) htu
  have hMaps_W4_src : Set.MapsTo (p2 b2) W4 V_src := fun q hq => by
    have hqW1 : p1 b1 (p2 a2 q) ∈ W1 := hq.2.2
    have hsu := hMaps2 (p1 a1 (p1 b1 (p2 a2 q))) hqW1.2
    have h1eq : p1 (xor a1 b1) (p1 a1 (p1 b1 (p2 a2 q))) = p2 a2 q := by
      have hba1 : p1 a1 (p1 a1 (p1 b1 (p2 a2 q))) = p1 b1 (p2 a2 q) := hp1_inv a1 _ hqW1.1
      have hbb1 : p1 b1 (p1 b1 (p2 a2 q)) = p2 a2 q := hp1_inv b1 _ hq.2.1
      cases a1 <;> cases b1 <;> simp only [p1, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, id_eq] at hba1 hbb1 ⊢
      · exact hbb1
      · exact hba1
      · exact hbb1
    have h2eq : p2 (xor a2 b2) (p2 a2 q) = p2 b2 q := by
      have hba2 : p2 a2 (p2 a2 q) = q := hp2_inv a2 q hq.1
      cases a2 <;> cases b2 <;> simp only [p2, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, id_eq] at hba2 ⊢
      exact hba2
    change p2 (xor a2 b2) (p1 (xor a1 b1) (p1 a1 (p1 b1 (p2 a2 q)))) ∈ V_src at hsu
    rwa [h1eq, h2eq] at hsu
  have hF2bP_ana : f1ZIsAnalytic m W4 (F2 b2 P) :=
    ((hF2_sh b2 V_src W4 h1o h1c h1s hW4o hW4c hW4_Db2 hMaps_W4_src).2.2.2.2.1 m P hP).1
  have hStepComm : f1ZEqOn W1 (F2 a2 (F1 b1 (F2 b2 P))) (F1 b1 (F2 a2 (F2 b2 P))) := by
    cases a2 <;> cases b1
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · refine fun d q hq => (hComm12 W4 W1 m (F2 b2 P) hW4o hW4c (hW4_Db2.trans (hdom2_sub b2))
        hW1o hW1c (fun w hw => ⟨hW1_Db1 hw, hW1_D2 hw⟩)
        (fun w hw => hMaps_W3_W4 (hMaps_W1_W3 hw)) hF2bP_ana d q hq).symm
  have hStepF2 : f1ZEqOn W3 (F2 a2 (F2 b2 P)) (F2 (xor a2 b2) P) := by
    cases a2 <;> cases b2
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · have hW3_sub_src : W3 ⊆ V_src := fun w hw => by
        have h0 := hMaps_W4_src (hMaps_W3_W4 hw)
        have hinv : p2 true (p2 true w) = w := hp2_inv true w (hW3_D2 hw)
        rwa [hinv] at h0
      exact h2.2.2.2.2.2.1 V_src W3 m P h1o h1c h1s hW3o hW3c hW3_D2 hW3_sub_src hP
  have hLoc_b1 := hF1_sh b1 W3 W1 hW3o hW3c (Set.inter_subset_left.trans (hdom1_sub b1))
    hW1o hW1c hW1_Db1 hMaps_W1_W3
  have hLoc_a1 := hF1_sh a1 W1 V_tgt hW1o hW1c (Set.inter_subset_left.trans (hdom1_sub a1))
    h2o h2c hV_a1 hMaps_V_W1
  have hF2x_ana : f1ZIsAnalytic m W3 (F2 (xor a2 b2) P) := by
    have hMaps_W3_src : Set.MapsTo (p2 (xor a2 b2)) W3 V_src := fun w hw => by
      have h0 := hMaps_W4_src (hMaps_W3_W4 hw)
      have h2eq : p2 (xor a2 b2) w = p2 b2 (p2 a2 w) := by
        cases a2 <;> cases b2 <;> simp only [p2, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, id_eq]
        exact (hp2_inv true w (hW3_D2 hw)).symm
      rwa [h2eq]
    have hW3_Dx : W3 ⊆ dom2 (xor a2 b2) := fun w hw => by
      cases a2 <;> cases b2
      · exact hdom1_sub b1 hw.1
      · exact hW4_Db2 (hMaps_W3_W4 hw)
      · exact hW3_D2 hw
      · exact hdom1_sub b1 hw.1
    exact ((hF2_sh (xor a2 b2) V_src W3 h1o h1c h1s hW3o hW3c hW3_Dx hMaps_W3_src).2.2.2.2.1 m P hP).1
  have hStepF1 : f1ZEqOn V_tgt (F1 a1 (F1 b1 (F2 (xor a2 b2) P))) (F1 (xor a1 b1) (F2 (xor a2 b2) P)) := by
    cases a1 <;> cases b1
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · have hV_sub_W3 : V_tgt ⊆ W3 := fun q hq => by
        have h0 := hMaps_W1_W3 (hMaps_V_W1 hq)
        have hinv : p1 true (p1 true q) = q := hp1_inv true q (hV_a1 hq)
        rwa [hinv] at h0
      exact h1.2.2.2.2.2.1 W3 V_tgt m (F2 (xor a2 b2) P) hW3o hW3c
        (Set.inter_subset_left.trans (hdom1_sub true)) h2o h2c hV_a1 hV_sub_W3 hF2x_ana
  intro d q hq
  exact (hLoc_a1.1 _ _ (fun deg w hw => (hStepComm deg w hw).trans (hLoc_b1.1 _ _ hStepF2 deg w hw)) d q hq).trans
    (hStepF1 d q hq)

private lemma flatPhiOp_cocycle
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    ∀ (σ τ υ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ ∩ flatPhaseDom σ υ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt (flatPhaseDom τ υ) →
      Set.MapsTo (flatPhiPhase σ υ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (flatPhiOp τ υ P)) (flatPhiOp σ υ P) := by
  intro σ τ υ V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps1 hMaps2 hP
  have hOpEq : ∀ (x y : P1P1Chart) (Q : F1ZSym),
      flatPhiOp x y Q = (if x.1 != y.1 then flatPhi1Op else id) ((if x.2 != y.2 then flatPhi2Op else id) Q) := by
    intro x y Q; dsimp only [flatPhiOp]
    by_cases h1' : x.1 = y.1 <;> by_cases h2' : x.2 = y.2 <;> simp [h1', h2']
  have hPhEq : ∀ (x y : P1P1Chart) (q : F1PhasePt), q ∈ flatPhaseDom x y →
      flatPhiPhase x y q =
        (if x.2 != y.2 then flatPhi2Phase else id) ((if x.1 != y.1 then flatPhi1Phase else id) q) := by
    intro x y q hq; rw [flatPhiPhase_eq x y hq]
    by_cases h1' : x.1 = y.1 <;> by_cases h2' : x.2 = y.2 <;> simp [h1', h2']
  have hDom : ∀ (x y : P1P1Chart) (q : F1PhasePt), q ∈ flatPhaseDom x y →
      q ∈ (if x.1 != y.1 then flatAnn1 else f1ConicSector) ∧
      q ∈ (if x.2 != y.2 then flatAnn2 else f1ConicSector) := by
    intro x y q hq
    constructor
    · by_cases h1' : x.1 = y.1
      · simp [h1', hq.1]
      · simp only [bne_iff_ne, ne_eq, h1', not_false_eq_true, ↓reduceIte]
        exact ⟨hq.1, hq.2.1.resolve_left h1'⟩
    · by_cases h2' : x.2 = y.2
      · simp [h2', hq.1]
      · simp only [bne_iff_ne, ne_eq, h2', not_false_eq_true, ↓reduceIte]
        exact ⟨hq.1, hq.2.2.resolve_left h2'⟩
  have hx1 : xor (σ.1 != τ.1) (τ.1 != υ.1) = (σ.1 != υ.1) := by
    cases σ.1 <;> cases τ.1 <;> cases υ.1 <;> rfl
  have hx2 : xor (σ.2 != τ.2) (τ.2 != υ.2) = (σ.2 != υ.2) := by
    cases σ.2 <;> cases τ.2 <;> cases υ.2 <;> rfl
  have hres := flatPhiOp_cocycle_bool hA hF1 hF4 hF6 (σ.1 != τ.1) (σ.2 != τ.2) (τ.1 != υ.1) (τ.2 != υ.2)
    V_src V_tgt m P h1o h1c h1s h2o h2c
    (fun q hq => (hDom σ τ q (h2s hq).1).1)
    (fun q hq => (hDom σ τ q (h2s hq).1).2)
    (fun q hq => by
      have h0 := hMaps1 hq; rw [hPhEq σ τ q (h2s hq).1] at h0; exact hDom τ υ _ h0)
    (fun q hq => by
      have h0 := hMaps2 hq; rw [hPhEq σ υ q (h2s hq).2, ← hx1, ← hx2] at h0; exact h0)
    hP
  intro d q hq
  rw [hOpEq σ τ, hOpEq τ υ, hOpEq σ υ, ← hx1, ← hx2]
  exact hres d q hq

private lemma flatPhiOp_swap
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    ∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (fun q => h4LinearBasePhase flatSwapM (flatPhiPhase σ τ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (h4LinearBaseOp flatSwapM P))
        (h4LinearBaseOp flatSwapM (flatPhiOp (σ.2, σ.1) (τ.2, τ.1) P)) := by
  have hComm12 := flatPhi1Op_flatPhi2Op_comm hA hF1 hF4 hF6
  have hS := flatSwapM_props
  have hSwSh := (flatRot_sheafLocal hA 0).2.2
  intro σ τ V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
  have hSw_conic : ∀ q : F1PhasePt, h4LinearBasePhase flatSwapM q ∈ f1ConicSector ↔ q ∈ f1ConicSector := by
    intro q; have hSwInv := (flatRot_inv_mul 0).2.2
    have hSwT : flatSwapM.transpose = flatSwapM := by ext i j; fin_cases i <;> fin_cases j <;> simp [flatSwapM]
    dsimp only [f1ConicSector, h4LinearBasePhase]; rw [hSwInv, hSwT]
    simp [flatSwapM, dotProduct, Fin.sum_univ_three]
  by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2
  · intro d q _; simp [flatPhiOp, hs1, hs2]
  · intro d q _; dsimp only [flatPhiOp]; simp [hs1, hs2, flatPhi2Op, hS.2.1]
  · intro d q _; dsimp only [flatPhiOp]; simp [hs1, hs2, flatPhi2Op, hS.2.1]
  · -- Both factors active: flatPhi1Op (flatPhi2Op (Sw P)) = Sw (flatPhi1Op (flatPhi2Op P))
    have hsub12 : V_tgt ⊆ flatAnn1 ∩ flatAnn2 := fun q hq =>
      ⟨⟨(h2s hq).1, (h2s hq).2.1.resolve_left hs1⟩, ⟨(h2s hq).1, (h2s hq).2.2.resolve_left hs2⟩⟩
    set Vs' : Set F1PhasePt := h4LinearBasePhase flatSwapM ⁻¹' V_src
    have hVs'o : IsOpen Vs' := h1o.preimage hS.2.2.2.2.2.2.1
    have hVs'c : f1IsConic Vs' := fun w hw c hc => by
      change h4LinearBasePhase flatSwapM (w.1, c • w.2) ∈ V_src
      rw [hS.2.2.2.2.2.2.2]; exact h1c _ hw c hc
    have hSwP_ana : f1ZIsAnalytic m Vs' (h4LinearBaseOp flatSwapM P) :=
      ((hSwSh V_src Vs' h1o h1c h1s hVs'o hVs'c (fun w hw => (hSw_conic w).mp (h1s hw))
        (fun _ hw => hw)).2.2.2.2.1 m P hP).1
    have hMaps' : Set.MapsTo (fun q => flatPhi2Phase (flatPhi1Phase q)) V_tgt Vs' := fun q hq => by
      have h0 := hMaps hq
      dsimp only at h0
      rw [flatPhiPhase_eq σ τ (h2s hq)] at h0
      change h4LinearBasePhase flatSwapM (flatPhi2Phase (flatPhi1Phase q)) ∈ V_src
      simpa [hs1, hs2] using h0
    have hC := hComm12 Vs' V_tgt m (h4LinearBaseOp flatSwapM P) hVs'o hVs'c
      (fun w hw => (hSw_conic w).mp (h1s hw)) h2o h2c hsub12 hMaps' hSwP_ana
    intro d q hq
    dsimp only [flatPhiOp]
    simp only [hs1, hs2, ↓reduceIte]
    exact hC d q hq

private lemma flatPhiOp_conj
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    ∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (f1ZConj (flatPhiOp σ τ (f1ZConj P))) (flatPhiOp σ τ P) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have h2 := flatPhi2Op_spec hA hF1 hF4 hF6
  intro σ τ V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
  by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2
  · intro d q _; simp only [flatPhiOp, hs1, hs2, ↓reduceIte, id_eq]
    dsimp only [f1ZConj]; have h1' : conjVec (conjVec q.1) = q.1 := by ext i; simp [conjVec]
    have h2' : conjVec (conjVec q.2) = q.2 := by ext i; simp [conjVec]
    rw [h1', h2', star_star]
  · have hsub2 : V_tgt ⊆ flatAnn2 := fun q hq => ⟨(h2s hq).1, (h2s hq).2.2.resolve_left hs2⟩
    have hM2 : Set.MapsTo flatPhi2Phase V_tgt V_src := fun q hq => by
      have := hMaps hq; rw [flatPhiPhase_eq σ τ (h2s hq)] at this; simpa [hs1, hs2] using this
    simpa [flatPhiOp, hs1, hs2] using h2.2.2.2.2.2.2 V_src V_tgt m P h1o h1c h1s h2o h2c hsub2 hM2 hP
  · have hsub1 : V_tgt ⊆ flatAnn1 := fun q hq => ⟨(h2s hq).1, (h2s hq).2.1.resolve_left hs1⟩
    have hM1 : Set.MapsTo flatPhi1Phase V_tgt V_src := fun q hq => by
      have := hMaps hq; rw [flatPhiPhase_eq σ τ (h2s hq)] at this; simpa [hs1, hs2] using this
    simpa [flatPhiOp, hs1, hs2] using h1.2.2.2.2.2.2 V_src V_tgt m P h1o h1c h1s h2o h2c hsub1 hM1 hP
  · have hsub1 : V_tgt ⊆ flatAnn1 := fun q hq => ⟨(h2s hq).1, (h2s hq).2.1.resolve_left hs1⟩
    have hsub2 : V_tgt ⊆ flatAnn2 := fun q hq => ⟨(h2s hq).1, (h2s hq).2.2.resolve_left hs2⟩
    set V_mid : Set F1PhasePt := flatAnn1 ∩ flatPhi1Phase ⁻¹' V_tgt
    have hMo : IsOpen V_mid := flatPhi1Phase_props.1.isOpen_inter_preimage flatAnn1_open_conic.1 h2o
    have hMc : f1IsConic V_mid := fun q hq c hc =>
      ⟨flatAnn1_open_conic.2 q hq.1 c hc, by
        change flatPhi1Phase (q.1, c • q.2) ∈ V_tgt
        rw [flatPhi1Phase_props.2.1 q hq.1 c hc]; exact h2c _ hq.2 c hc⟩
    have hM_sub2 : V_mid ⊆ flatAnn2 := fun q hq => by
      have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
      have := flatPhi1Phase_props.2.2.2.1 (flatPhi1Phase q) (hsub2 hq.2) (by simp [flatPhi1Phase, hy1])
      rwa [flatPhi1Phase_invol hy1] at this
    have hMaps_t2m : Set.MapsTo flatPhi1Phase V_tgt V_mid := fun q hq =>
      ⟨flatPhi1Phase_props.2.2.1 (hsub1 hq), by
        have hy1 : q.1 1 ≠ 0 := by intro h; have := (hsub1 hq).2.1; rw [h, norm_zero] at this; linarith
        change flatPhi1Phase (flatPhi1Phase q) ∈ V_tgt; rwa [flatPhi1Phase_invol hy1]⟩
    have hMaps_m2s : Set.MapsTo flatPhi2Phase V_mid V_src := fun q hq => by
      have h0 := hMaps hq.2; rw [flatPhiPhase_eq σ τ (h2s hq.2)] at h0
      have hy1 : q.1 1 ≠ 0 := by intro h; have := hq.1.2.1; rw [h, norm_zero] at this; linarith
      simpa [hs1, hs2, flatPhi1Phase_invol hy1] using h0
    have hC2 := h2.2.2.2.2.2.2 V_src V_mid m P h1o h1c h1s hMo hMc hM_sub2 hMaps_m2s hP
    have hF2P_ana : f1ZIsAnalytic m V_mid (flatPhi2Op P) :=
      ((h2.1 V_src V_mid h1o h1c h1s hMo hMc hM_sub2 hMaps_m2s).2.2.2.2.1 m P hP).1
    have hC1 := h1.2.2.2.2.2.2 V_mid V_tgt m (flatPhi2Op P) hMo hMc (Set.inter_subset_left.trans fun _ h => h.1)
      h2o h2c hsub1 hMaps_t2m hF2P_ana
    have hConjMid : f1ZEqOn (f1ConjPhaseSet V_mid) (flatPhi2Op (f1ZConj P)) (f1ZConj (flatPhi2Op P)) := by
      intro d q hq
      have h0 := congrArg star (hC2 d (conjVec q.1, conjVec q.2) hq)
      have h1' : conjVec (conjVec q.1) = q.1 := by ext i; simp [conjVec]
      have h2' : conjVec (conjVec q.2) = q.2 := by ext i; simp [conjVec]
      simpa [f1ZConj, h1', h2'] using h0
    have hConjCont : Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
      ((continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)).comp continuous_fst).prodMk
        ((continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)).comp continuous_snd)
    have hLoc1 := h1.1 (f1ConjPhaseSet V_mid) (f1ConjPhaseSet V_tgt)
      (hMo.preimage hConjCont)
      (fun q hq c hc => by
        have h0 := hMc (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
        have heq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) := by
          ext i <;> simp [conjVec]
        change (conjVec q.1, conjVec (c • q.2)) ∈ V_mid; rwa [heq])
      (fun q hq => by have := hq.1.1; simpa [f1ConicSector, conjVec] using this)
      (h2o.preimage hConjCont)
      (fun q hq c hc => by
        have h0 := h2c (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
        have heq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) := by
          ext i <;> simp [conjVec]
        change (conjVec q.1, conjVec (c • q.2)) ∈ V_tgt; rwa [heq])
      (fun q hq =>
        ⟨by simpa [f1ConicSector, conjVec] using (hsub1 hq).1,
         by simpa [conjVec] using (hsub1 hq).2.1,
         by simpa [conjVec] using (hsub1 hq).2.2⟩)
      (fun q hq => by
        have h0 := hMaps_t2m hq
        have heq : (conjVec (flatPhi1Phase q).1, conjVec (flatPhi1Phase q).2) =
            flatPhi1Phase (conjVec q.1, conjVec q.2) := by
          have h0 := flatPhi1Phase_props.2.2.2.2 q
          have h1' : conjVec (flatPhi1Phase q).1 = (flatPhi1Phase (conjVec q.1, conjVec q.2)).1 := by
            rw [← h0]; ext i; simp [conjVec]
          have h2' : conjVec (flatPhi1Phase q).2 = (flatPhi1Phase (conjVec q.1, conjVec q.2)).2 := by
            rw [← h0]; ext i; simp [conjVec]
          exact Prod.ext h1' h2'
        change (conjVec (flatPhi1Phase q).1, conjVec (flatPhi1Phase q).2) ∈ V_mid
        rwa [heq])
    intro d q hq
    dsimp only [flatPhiOp]; simp only [hs1, hs2, ↓reduceIte]
    have hqC : (conjVec q.1, conjVec q.2) ∈ f1ConjPhaseSet V_tgt := by
      have h1' : conjVec (conjVec q.1) = q.1 := by ext i; simp [conjVec]
      have h2' : conjVec (conjVec q.2) = q.2 := by ext i; simp [conjVec]
      change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ V_tgt; rwa [h1', h2']
    have hA1 : f1ZConj (flatPhi1Op (flatPhi2Op (f1ZConj P))) d q.1 q.2 =
        f1ZConj (flatPhi1Op (f1ZConj (flatPhi2Op P))) d q.1 q.2 :=
      congrArg star (hLoc1.1 _ _ hConjMid d (conjVec q.1, conjVec q.2) hqC)
    exact hA1.trans (hC1 d q hq)

private lemma flatPhiOp_gens
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    ∀ σ τ : P1P1Chart,
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ g1OpP0) g1OpP0 ∧
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 0))
        (if σ.1 = τ.1 then g1OpDq 0 else
          (fun d y p => if d = 1 then -y 0 * y 1 * p 0 + (-(y 1) ^ 2 * p 1)
            else if d = 0 then -(3 / 2 : ℂ) * y 1 else 0)) ∧
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 1))
        (if σ.2 = τ.2 then g1OpDq 1 else
          (fun d y p => if d = 1 then -y 0 * y 2 * p 0 + (-(y 2) ^ 2 * p 2)
            else if d = 0 then -(3 / 2 : ℂ) * y 2 else 0)) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have h2 := flatPhi2Op_spec hA hF1 hF4 hF6
  have hComm12 := flatPhi1Op_flatPhi2Op_comm hA hF1 hF4 hF6
  intro σ τ
  have hDq0_def : flatPhi1Dq0 =
      (fun d y p => if d = 1 then -y 0 * y 1 * p 0 + (-(y 1) ^ 2 * p 1)
        else if d = 0 then -(3 / 2 : ℂ) * y 1 else 0) := by
    funext d y p; simp [flatPhi1Dq0, f1TwoTermSym, Fin.sum_univ_three]
  have hDq1_def : flatPhi2Dq1 =
      (fun d y p => if d = 1 then -y 0 * y 2 * p 0 + (-(y 2) ^ 2 * p 2)
        else if d = 0 then -(3 / 2 : ℂ) * y 2 else 0) := by
    funext d y p; simp [flatPhi2Dq1, f1TwoTermSym, Fin.sum_univ_three]
  rw [← hDq0_def, ← hDq1_def]
  by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2
  · exact ⟨fun _ _ _ => by simp [flatPhiOp, hs1, hs2],
      fun _ _ _ => by simp [flatPhiOp, hs1, hs2],
      fun _ _ _ => by simp [flatPhiOp, hs1, hs2]⟩
  · have hsub2 : flatPhaseDom σ τ ⊆ flatAnn2 := fun q hq => ⟨hq.1, hq.2.2.resolve_left hs2⟩
    exact ⟨fun d q hq => by simpa [flatPhiOp, hs1, hs2] using h2.2.2.1 d q (hsub2 hq),
      fun d q hq => by simpa [flatPhiOp, hs1, hs2] using h2.2.2.2.1 d q (hsub2 hq),
      fun d q hq => by simpa [flatPhiOp, hs1, hs2] using h2.2.2.2.2.1 d q (hsub2 hq)⟩
  · have hsub1 : flatPhaseDom σ τ ⊆ flatAnn1 := fun q hq => ⟨hq.1, hq.2.1.resolve_left hs1⟩
    exact ⟨fun d q hq => by simpa [flatPhiOp, hs1, hs2] using h1.2.2.1 d q (hsub1 hq),
      fun d q hq => by simpa [flatPhiOp, hs1, hs2] using h1.2.2.2.1 d q (hsub1 hq),
      fun d q hq => by simpa [flatPhiOp, hs1, hs2] using h1.2.2.2.2.1 d q (hsub1 hq)⟩
  · have hsub1 : flatPhaseDom σ τ ⊆ flatAnn1 := fun q hq => ⟨hq.1, hq.2.1.resolve_left hs1⟩
    have hsub2 : flatPhaseDom σ τ ⊆ flatAnn2 := fun q hq => ⟨hq.1, hq.2.2.resolve_left hs2⟩
    have hsub12 : flatPhaseDom σ τ ⊆ flatAnn1 ∩ flatAnn2 := fun q hq => ⟨hsub1 hq, hsub2 hq⟩
    have hLoc1 := h1.1 flatAnn2 (flatPhaseDom σ τ) flatAnn2_open_conic.1 flatAnn2_open_conic.2
      (fun _ h => h.1) (flatPhaseDom_open_conic σ τ).1 (flatPhaseDom_open_conic σ τ).2 hsub1
      (fun q hq => flatPhi1Phase_props.2.2.2.1 q (hsub2 hq)
        (by intro h; have := (hsub1 hq).2.1; rw [h, norm_zero] at this; linarith))
    have hLoc2 := h2.1 flatAnn1 (flatPhaseDom σ τ) flatAnn1_open_conic.1 flatAnn1_open_conic.2
      (fun _ h => h.1) (flatPhaseDom_open_conic σ τ).1 (flatPhaseDom_open_conic σ τ).2 hsub2
      (fun q hq => flatPhi2Phase_props.2.2.2.1 q (hsub1 hq)
        (by intro h; have := (hsub2 hq).2.1; rw [h, norm_zero] at this; linarith))
    refine ⟨fun d q hq => ?_, fun d q hq => ?_, fun d q hq => ?_⟩
    · dsimp only [flatPhiOp]; simp only [hs1, hs2, ↓reduceIte]
      exact (hLoc1.1 _ _ h2.2.2.1 d q hq).trans (h1.2.2.1 d q (hsub1 hq))
    · dsimp only [flatPhiOp]; simp only [hs1, hs2, ↓reduceIte]
      exact (hLoc1.1 _ _ h2.2.2.2.1 d q hq).trans (h1.2.2.2.1 d q (hsub1 hq))
    · dsimp only [flatPhiOp]; simp only [hs1, hs2, ↓reduceIte]
      have hC := hComm12 f1ConicSector (flatPhaseDom σ τ) 1 (g1OpDq 1)
        flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
        (flatPhaseDom_open_conic σ τ).1 (flatPhaseDom_open_conic σ τ).2 hsub12
        (fun q hq => (flatPhi2Phase_props.2.2.1 (flatPhi1Phase_props.2.2.2.1 q (hsub2 hq)
          (by intro h; have := (hsub1 hq).2.1; rw [h, norm_zero] at this; linarith))).1)
        (h4b2c_f1ZIsAnalytic_coordP hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 2) d q hq
      exact hC.trans ((hLoc2.1 _ _ h1.2.2.2.2.1 d q hq).trans (h2.2.2.2.2.1 d q (hsub2 hq)))


private lemma flatPhiOp_coordY
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    ∀ (σ τ : P1P1Chart) (i : Fin 3),
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 i)) := by
  have h1 := flatPhi1Op_spec hA hF1 hF4 hF6
  have h2 := flatPhi2Op_spec hA hF1 hF4 hF6
  intro σ τ i d q hq
  by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2
  · simp only [flatPhiOp, hs1, hs2, ↓reduceIte, id_eq, f1ZCoordY, f1OfDrop, f1DropQ0]
    rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2]
  · have hsub2 : flatPhaseDom σ τ ⊆ flatAnn2 := fun w hw => ⟨hw.1, hw.2.2.resolve_left hs2⟩
    have h0 := h2.2.1 i d q (hsub2 hq)
    simp only [flatPhiOp, hs1, hs2, ↓reduceIte]
    refine h0.trans ?_
    simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2]
  · have hsub1 : flatPhaseDom σ τ ⊆ flatAnn1 := fun w hw => ⟨hw.1, hw.2.1.resolve_left hs1⟩
    have h0 := h1.2.1 i d q (hsub1 hq)
    simp only [flatPhiOp, hs1, hs2, ↓reduceIte]
    refine h0.trans ?_
    simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]; simp [hs1, hs2]
  · have hsub1 : flatPhaseDom σ τ ⊆ flatAnn1 := fun w hw => ⟨hw.1, hw.2.1.resolve_left hs1⟩
    have hsub2 : flatPhaseDom σ τ ⊆ flatAnn2 := fun w hw => ⟨hw.1, hw.2.2.resolve_left hs2⟩
    have hsub12 : flatPhaseDom σ τ ⊆ flatAnn1 ∩ flatAnn2 := fun w hw => ⟨hsub1 hw, hsub2 hw⟩
    have hA12o := flatAnn1_open_conic.1.inter flatAnn2_open_conic.1
    have hA12c : f1IsConic (flatAnn1 ∩ flatAnn2) := fun w hw c hc =>
      ⟨flatAnn1_open_conic.2 w hw.1 c hc, flatAnn2_open_conic.2 w hw.2 c hc⟩
    have hne1 : ∀ w ∈ flatAnn1 ∩ flatAnn2, w.1 1 ≠ 0 := fun w hw h => by
      have := hw.1.2.1; rw [h, norm_zero] at this; linarith
    have hne2 : ∀ w ∈ flatAnn1 ∩ flatAnn2, w.1 2 ≠ 0 := fun w hw h => by
      have := hw.2.2.1; rw [h, norm_zero] at this; linarith
    have h1M : Set.MapsTo flatPhi1Phase (flatAnn1 ∩ flatAnn2) (flatAnn1 ∩ flatAnn2) := fun w hw =>
      ⟨flatPhi1Phase_props.2.2.1 hw.1, flatPhi1Phase_props.2.2.2.1 w hw.2 (hne1 w hw)⟩
    have hSh1A : f1IsSheafLocalOpMap (flatAnn1 ∩ flatAnn2) (flatAnn1 ∩ flatAnn2) flatPhi1Op flatPhi1Phase :=
      fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        h1.1 U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1.1) hU2o hU2c (hU2s.trans Set.inter_subset_left) hM
    have hLoc1 := hSh1A _ _ hA12o hA12c Set.Subset.rfl hA12o hA12c Set.Subset.rfl h1M
    have h1_y2inv : f1ZEqOn (flatAnn1 ∩ flatAnn2) (flatPhi1Op (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)))
        (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) :=
      h4b2c_sheafLocal_inv_coord hA hF1 (g := fun y => y 2) 2 hA12o hA12c hA12o hA12c h1M hSh1A
        hne2 (fun w _ => (f1Proj 2).analyticAt w.1) hne2 (fun deg w hw => h1.2.1 2 deg w hw.1)
    dsimp only [flatPhiOp]; simp only [hs1, hs2, ↓reduceIte]
    fin_cases i
    · have hY0a := h4b2c_f1ZIsAnalytic_coordY hA hA12o hA12c 0
      have hY2ia : f1ZIsAnalytic 0 (flatAnn1 ∩ flatAnn2) (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) :=
        h4b2c_f1ZIsAnalytic_coord0 (g := fun y => (y 2)⁻¹) hA12o hA12c fun w hw =>
          ((f1Proj 2).analyticAt w.1).inv (hne2 w hw)
      have hP2 : f1ZEqOn (flatAnn1 ∩ flatAnn2) (flatPhi2Op (f1ZCoordY 0))
          (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹))) := by
        intro deg w hw
        have hcc := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 0)
          hA12o (fun _ _ => trivial) (fun z _ => (f1Proj 0).analyticAt z) (g := fun y => (y 2)⁻¹) deg w hw
        rw [h2.2.1 0 deg w hw.2]
        refine Eq.trans ?_ hcc.symm
        simp only [f1OfDrop, f1DropQ0, flatPhi2Phase, Matrix.cons_val_zero, div_eq_mul_inv]
      have h1_y0 : f1ZEqOn (flatAnn1 ∩ flatAnn2) (flatPhi1Op (f1ZCoordY 0))
          (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 1)) := fun deg w hw => by
        rw [h1.2.1 0 deg w hw.1]; rfl
      have hL : flatPhi1Op (flatPhi2Op (f1ZCoordY 0)) d q.1 q.2 =
          f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => w.1 0 / w.1 1))
            (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) d q.1 q.2 := by
        rw [hLoc1.1 _ _ hP2 d q (hsub12 hq), hLoc1.2.2.2.2.2.1 0 0 _ _ hY0a hY2ia d q (hsub12 hq)]
        exact h4b2c_f1ZProd_congr hA hA12o 0 0 h1_y0 h1_y2inv d q (hsub12 hq)
      have hL2 := h4b2_f1ZProd_coord_coord hA12o (U_Y := {y | y 1 ≠ 0}) (f := fun y : F1Coord => y 0 / y 1)
        (fun w hw => hne1 w hw)
        (fun y hy => ((f1Proj 0).analyticAt y).div ((f1Proj 1).analyticAt y) hy)
        (g := fun y => (y 2)⁻¹) d q (hsub12 hq)
      change flatPhi1Op (flatPhi2Op (f1ZCoordY 0)) d q.1 q.2 =
        f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 0) d q.1 q.2
      rw [hL, hL2]
      simp only [f1OfDrop, f1DropQ0]
      rw [flatPhiPhase_eq σ τ hq]
      simp only [hs1, hs2, ↓reduceIte, flatPhi1Phase, flatPhi2Phase, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      split_ifs <;> ring
    · have h2_y1 : f1ZEqOn (flatAnn1 ∩ flatAnn2) (flatPhi2Op (f1ZCoordY 1)) (f1ZCoordY 1) :=
        fun deg w hw => by rw [h2.2.1 1 deg w hw.2]; rfl
      change flatPhi1Op (flatPhi2Op (f1ZCoordY 1)) d q.1 q.2 =
        f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 1) d q.1 q.2
      rw [hLoc1.1 _ _ h2_y1 d q (hsub12 hq), h1.2.1 1 d q (hsub1 hq)]
      simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]
      simp [hs1, hs2, flatPhi2Phase]
    · have h2_y2 : f1ZEqOn (flatAnn1 ∩ flatAnn2) (flatPhi2Op (f1ZCoordY 2))
          (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) :=
        fun deg w hw => by rw [h2.2.1 2 deg w hw.2]; rfl
      change flatPhi1Op (flatPhi2Op (f1ZCoordY 2)) d q.1 q.2 =
        f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 2) d q.1 q.2
      rw [hLoc1.1 _ _ h2_y2 d q (hsub12 hq), h1_y2inv d q (hsub12 hq)]
      simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]
      simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase]

/-- Proof of Appendix H.4 Block B2c1 (`T_h_4b2c1_flat_phi_ops_v1`). -/
theorem S_h_4b2c1_flat_phi_ops_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    T_h_4b2c1_flat_phi_ops_v1 :=
  ⟨flatPhiOp,
   flatPhiOp_sheafLocal hA hF1 hF4 hF6,
   fun _ => by funext P; simp [flatPhiOp],
   flatPhiOp_cocycle hA hF1 hF4 hF6,
   flatPhiOp_swap hA hF1 hF4 hF6,
   flatPhiOp_conj hA hF1 hF4 hF6,
   flatPhiOp_gens hA hF1 hF4 hF6,
   flatPhiOp_coordY hA hF1 hF4 hF6⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
